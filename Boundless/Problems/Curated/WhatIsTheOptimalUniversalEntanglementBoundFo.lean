/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B157ai-AS1294):
the optimal universal entanglement upper bound for gapped fully connected spin
Hamiltonians with `O(n^{-κ})` interactions, in the regime `1/2 < κ < 1`.

Donghoon Kim and Tomotaka Kuwahara, Tunable Ground-State Entanglement in Fully Connected
Quantum Systems (arXiv:2611.26430v1, 19 Nov 2026, quant-ph), Section VI (Discussion). For
nondegenerate, uniformly gapped, fully connected `n`-qubit Hamiltonians with bounded
on-site terms and pairwise interactions of strength `O(n^{-κ})`, the authors construct
models realising entanglement entropy `Θ(n^{2-2κ} log n)` for a specific Fourier-paired
family, but the best general upper bound they can prove is the weaker `O(n^{3-3κ} log n)`.
Section VI states that the OPTIMAL universal upper bound remains unknown for `1/2 < κ < 1`.

`Goal` states that `O(n^{2-2κ} log n)` is a universal upper bound on the entanglement
entropy of every bipartition, over all such gapped Hamiltonians, for `1/2 < κ < 1`.

Modelling choices:
* `FullyConnectedHamiltonian` carries 1-local on-site terms `‖h_i‖ ≤ c₁` and 2-local
  pairwise terms `‖h_{ij}‖ ≤ c₂ · n^{-κ}`; locality is encoded by vanishing of off-support
  matrix entries and operator norms by quadratic-form bounds.
* `IsGappedGroundState` fixes a normalised ground state with spectral gap `≥ Δ > 0` above
  it (nondegeneracy + uniform gap).
* Entanglement is the von Neumann entropy of the reduced density matrix, obtained by
  tracing out the complement, via the eigenvalues of the Hermitian reduced matrix
  (`0 log 0 = 0`).
* The bound is sub-volume (`2 - 2κ < 1` for `κ > 1/2`), so the Goal is nontrivial.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped Classical BigOperators

namespace Boundless.Problems.Curated.FullyConnectedEntanglementScaling

/-- Hilbert-space basis index for an `n`-qubit spin system: bitstrings `Fin n → Bool`. -/
abbrev SpinConfig (n : ℕ) := Fin n → Bool

/-- A complex `2^n × 2^n` operator on `n` qubits. -/
abbrev SpinOp (n : ℕ) := Matrix (SpinConfig n) (SpinConfig n) ℂ

/-- Operator-norm bound `‖M‖_op ≤ B`, expressed via quadratic forms
    `‖M v‖₂² ≤ B² ‖v‖₂²` for all state vectors `v`. -/
def OpNormLe {n : ℕ} (M : SpinOp n) (B : ℝ) : Prop :=
  B ≥ 0 ∧
  ∀ v : SpinConfig n → ℂ,
    (∑ x : SpinConfig n,
      ((∑ y : SpinConfig n, M x y * v y).re ^ 2 +
       (∑ y : SpinConfig n, M x y * v y).im ^ 2)) ≤
    B ^ 2 * (∑ x : SpinConfig n, ((v x).re ^ 2 + (v x).im ^ 2))

/-- A 1-local operator on site `i`: acts as identity on every site `j ≠ i`. -/
def IsOneLocalAt {n : ℕ} (i : Fin n) (h : SpinOp n) : Prop :=
  h.IsHermitian ∧
  ∀ x y : SpinConfig n, (∃ j ≠ i, x j ≠ y j) → h x y = 0

/-- A 2-local operator on the unordered pair `{i, j}` (`i ≠ j`): acts as identity on every
    site `m ∉ {i, j}`. -/
def IsTwoLocalAt {n : ℕ} (i j : Fin n) (h : SpinOp n) : Prop :=
  h.IsHermitian ∧
  ∀ x y : SpinConfig n, (∃ m, m ≠ i ∧ m ≠ j ∧ x m ≠ y m) → h x y = 0

/-- A fully connected 2-local `n`-qubit Hamiltonian with `‖h_i‖ ≤ c₁` and
    `‖h_{ij}‖ ≤ c₂ · n^{-κ}`. -/
structure FullyConnectedHamiltonian (n : ℕ) (kappa c1 c2 : ℝ) where
  onsite : Fin n → SpinOp n
  pair : Fin n → Fin n → SpinOp n
  onsite_local : ∀ i, IsOneLocalAt i (onsite i)
  onsite_norm : ∀ i, OpNormLe (onsite i) c1
  pair_local : ∀ i j, i < j → IsTwoLocalAt i j (pair i j)
  pair_norm : ∀ i j, i < j → OpNormLe (pair i j) (c2 * ((n : ℝ) ^ (-kappa)))

/-- Total Hamiltonian `H = ∑_i h_i + ∑_{i<j} h_{ij}`. -/
def FullyConnectedHamiltonian.total {n : ℕ} {kappa c1 c2 : ℝ}
    (H : FullyConnectedHamiltonian n kappa c1 c2) : SpinOp n :=
  (∑ i : Fin n, H.onsite i) +
    ∑ i : Fin n, ∑ j : Fin n, if i < j then H.pair i j else 0

/-- Normalised pure state `ψ` on `n` qubits (`‖ψ‖₂² = 1`). -/
def IsUnitState {n : ℕ} (psi : SpinConfig n → ℂ) : Prop :=
  (∑ x : SpinConfig n, ((psi x).re ^ 2 + (psi x).im ^ 2)) = 1

/-- Real expectation value `⟨ψ, H ψ⟩`. -/
def energyExp {n : ℕ} (H : SpinOp n) (psi : SpinConfig n → ℂ) : ℝ :=
  (∑ x : SpinConfig n, ∑ y : SpinConfig n, star (psi x) * H x y * psi y).re

/-- Nondegenerate ground state `ψ₀` with spectral gap at least `Δ > 0` above `E₀`. -/
def IsGappedGroundState {n : ℕ} (H : SpinOp n) (Delta : ℝ) (psi0 : SpinConfig n → ℂ) : Prop :=
  Delta > 0 ∧ IsUnitState psi0 ∧
  ∀ phi : SpinConfig n → ℂ, IsUnitState phi →
    (∑ x : SpinConfig n, star (psi0 x) * phi x) = 0 →
    energyExp H phi ≥ energyExp H psi0 + Delta

/-- Reduced density matrix `ρ_A` of a pure state `ψ` on subsystem `A ⊆ Fin n`, obtained by
    tracing out the complement `Aᶜ`. -/
def reducedDensity {n : ℕ} (A : Finset (Fin n)) (psi : SpinConfig n → ℂ) :
    Matrix (A → Bool) (A → Bool) ℂ :=
  fun xA yA =>
    ∑ z : SpinConfig n,
      if (∀ i : A, z i.1 = xA i) then
        psi z * star (psi (fun j => if h : j ∈ A then yA ⟨j, h⟩ else z j))
      else 0

/-- Von Neumann entanglement entropy `S(ρ_A) = -∑_j μ_j log μ_j` via the eigenvalues of the
    Hermitian reduced density matrix (`0 log 0 = 0`). -/
def entanglementEntropy {n : ℕ} (A : Finset (Fin n)) (psi : SpinConfig n → ℂ) : ℝ :=
  let rho := reducedDensity A psi
  if hH : rho.IsHermitian then
    ∑ j : (A → Bool),
      let ev := hH.eigenvalues j
      if ev > 0 then -(ev * Real.log ev) else 0
  else 0

/-- **Optimal Universal Entanglement Scaling for gapped `O(n^{-κ})` fully connected spin
    Hamiltonians, `1/2 < κ < 1`** (Kim & Kuwahara, arXiv:2611.26430v1, Section VI). Is
    `O(n^{2-2κ} log n)` the universal entanglement upper bound across all bipartitions for
    every nondegenerate uniformly gapped fully connected Hamiltonian with `1/2 < κ < 1`? -/
def Goal : Prop :=
  ∀ (kappa c1 c2 Delta : ℝ),
    (1 : ℝ) / 2 < kappa → kappa < 1 → c1 > 0 → c2 > 0 → Delta > 0 →
    ∃ C > 0,
      ∀ (n : ℕ), n ≥ 2 →
      ∀ (H : FullyConnectedHamiltonian n kappa c1 c2)
        (psi0 : SpinConfig n → ℂ) (A : Finset (Fin n)),
        IsGappedGroundState H.total Delta psi0 →
        entanglementEntropy A psi0 ≤
          C * ((n : ℝ) ^ (2 - 2 * kappa)) * Real.log (n : ℝ)

end Boundless.Problems.Curated.FullyConnectedEntanglementScaling
