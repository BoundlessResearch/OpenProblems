import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# AS1575: Constant-Depth QAC0 Preparation of Superpolylogarithmic-Weight Dicke States

## Primary Source
Daniel Grier, Jackson Morris, and Francisca Vasconcelos,
*How OpenAI Proved Parity $\notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity*,
arXiv:2612.13040v1 (December 8, 2026), Section 7.3 (Proposition 7.4) and Section 8.1 (Open Problem 8.2).
URL: https://arxiv.org/html/2612.13040v1

## Verbatim Open Problem Quote
"Can QAC^0 circuits prepare |D_k^n⟩ for weights k that are superpolylogarithmic but subpolynomial
in n, for example k = 2^{√(log n)}?"

## Mathematical Context & Open-Gap Analysis
The $n$-qubit weight-$k$ Dicke state is the uniform superposition over all computational basis
strings of Hamming weight $k$:
$$|D_k^n\rangle = \binom{n}{k}^{-1/2} \sum_{|x| = k} |x\rangle.$$
Following the 2026 resolution of Moore's conjecture ($\mathsf{Parity} \notin \mathsf{QAC}^0$):
- **Lower bound (polynomial weights)**: Gretta, Gupta, and Joshi (2026), combined with
  $\mathsf{Parity} \notin \mathsf{QAC}^0$, prove unconditionally that $\mathsf{QAC}^0$ circuits
  (constant depth, polynomial ancillae, arbitrary single-qubit gates and unbounded-width
  generalized Toffoli / controlled-$Z$ gates) cannot prepare $|D_k^n\rangle$ whenever
  $k \in [n^\alpha, n - n^\alpha]$ for any fixed $\alpha \in (0, 1)$.
- **Upper bound (polylogarithmic weights)**: Gretta, Gupta, Joshi, and collaborators ([25])
  showed that $|D_k^n\rangle$ can be prepared *exactly* in $\mathsf{QAC}^0$ for all
  polylogarithmic weights $k = \mathrm{polylog}(n)$.
- **Open regime**: For weights $k(n)$ that are superpolylogarithmic yet subpolynomial—canonically
  $k(n) = \lfloor 2^{\sqrt{\log_2 n}} \rfloor$—neither the polynomial-weight reduction from Parity
  nor the polylogarithmic-weight exact construction applies. Because preparing $|D_k^n\rangle$
  for $k \le n/2$ is $\mathsf{QAC}^0$-equivalent to $k$-qubit quantum Fanout (and hence Parity),
  resolving this gap is tightly linked to sharpening quantitative $\mathsf{QAC}^0$ Fourier
  concentration bounds.

## Formalization & Degenerate-Case Audit
- Computational basis on $m$ qubits: `Basis m := Fin m → Bool`; Hamming weight `hammingWeight x`.
- `QACGate m` constructively captures arbitrary single-qubit unitaries (`U * Uᴴ = 1`) and
  unbounded-width generalized controlled-$Z$ gates `CZ S` (equivalent to generalized Toffoli up
  to Hadamard conjugation, Section 2.2 Figure 3).
- `QACCircuit (n + a) d` enforces pairwise disjoint supports per layer (`QACLayerValid`).
- `dickeFidelity C k` implements the exact ancilla-traced fidelity formula from Section 7.3
  Proposition 7.4: $\|(\langle D_k^n| \otimes I_a) U |0^{n+a}\rangle\|_2^2$.
- For the concrete benchmark $k(n) = \lfloor 2^{\sqrt{\log_2 n}} \rfloor$, we guard $n \ge 2$
  so that $\log_2 n = \log n / \log 2 \ge 1 > 0$ and $\sqrt{\log_2 n} \ge 1$, avoiding any
  `Real.log` or `Real.sqrt` degenerate values.
- Sanity theorems `applyQACGate_CZ_involutive`, `dickeFidelity_nonneg`, and
  `empty_circuit_prepares_dicke_zero` verify nontriviality and exact state-preparation semantics.
-/

namespace AI4S_AS1575

/-- Computational basis bitstrings on `m` qubits (`false` = |0⟩, `true` = |1⟩). -/
abbrev Basis (m : ℕ) := Fin m → Bool

/-- Hamming weight of an `m`-qubit basis string `x`. -/
def hammingWeight {m : ℕ} (x : Basis m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => x i = true)).card

/-- A `2 × 2` complex matrix indexed by `Bool` is unitary iff `U * Uᴴ = 1`. -/
def IsUnitary2 (U : Matrix Bool Bool ℂ) : Prop :=
  U * U.conjTranspose = 1

/-- Elementary gates in `QAC^0`: arbitrary single-qubit unitaries and unbounded-width
generalized controlled-Z gates (equivalent to generalized Toffoli up to Hadamard conjugation). -/
inductive QACGate (m : ℕ) : Type
  | SingleQubit (q : Fin m) (U : Matrix Bool Bool ℂ) (hU : IsUnitary2 U)
  | CZ (S : Finset (Fin m))

/-- The set of qubits on which a `QAC^0` gate acts nontrivially. -/
def qacGateSupport {m : ℕ} : QACGate m → Finset (Fin m)
  | .SingleQubit q _ _ => {q}
  | .CZ S => S

/-- Exact constructive unitary action of a `QAC^0` gate on an `m`-qubit state vector. -/
def applyQACGate {m : ℕ} (g : QACGate m) (ψ : Basis m → ℂ) : Basis m → ℂ :=
  match g with
  | .SingleQubit q U _ =>
      fun x =>
        U (x q) false * ψ (Function.update x q false) +
        U (x q) true * ψ (Function.update x q true)
  | .CZ S =>
      fun x => if ∀ i ∈ S, x i = true then -ψ x else ψ x

/-- A parallel layer is valid iff its gates act on pairwise disjoint qubit supports. -/
def QACLayerValid {m : ℕ} (L : List (QACGate m)) : Prop :=
  L.Pairwise (fun g₁ g₂ => Disjoint (qacGateSupport g₁) (qacGateSupport g₂))

/-- Action of a single parallel layer of `QAC^0` gates. -/
def applyQACLayer {m : ℕ} (L : List (QACGate m)) (ψ : Basis m → ℂ) : Basis m → ℂ :=
  L.foldl (fun acc g => applyQACGate g acc) ψ

/-- A depth-`d` `QAC` circuit on `m` qubits. -/
structure QACCircuit (m d : ℕ) where
  layers : Fin d → List (QACGate m)
  valid : ∀ i : Fin d, QACLayerValid (layers i)

/-- Exact unitary action of a depth-`d` `QAC` circuit on `m` qubits. -/
def applyQACCircuit {m d : ℕ} (C : QACCircuit m d) (ψ : Basis m → ℂ) : Basis m → ℂ :=
  (List.ofFn C.layers).foldl (fun acc L => applyQACLayer L acc) ψ

/-- The all-zero computational basis state `|0^m⟩`. -/
def allZeroState (m : ℕ) : Basis m → ℂ :=
  fun x => if ∀ i : Fin m, x i = false then 1 else 0

/-- The `n`-qubit weight-`k` Dicke state `|D_k^n⟩ = (n choose k)^(-1/2) ∑_{|x|=k} |x⟩`. -/
noncomputable def dickeState (n k : ℕ) : Basis n → ℂ :=
  fun x =>
    if hammingWeight x = k then
      (1 : ℂ) / ((Real.sqrt (Nat.choose n k : ℝ)) : ℂ)
    else 0

/-- Split a `(n + a)`-qubit basis string from `n` system qubits `x` and `a` ancilla qubits `y`. -/
def concatBasis {n a : ℕ} (x : Basis n) (y : Basis a) : Basis (n + a) :=
  Fin.addCases x y

/-- Fidelity `‖(⟨D_k^n| ⊗ I_a) U |0^{n+a}⟩‖_2^2` between the `n`-qubit reduced output state of a
`QAC` circuit `C` on `n + a` qubits (with `a` ancillae traced out) and the Dicke state `|D_k^n⟩`. -/
noncomputable def dickeFidelity {n a d : ℕ} (C : QACCircuit (n + a) d) (k : ℕ) : ℝ :=
  ∑ y : Basis a,
    ‖∑ x : Basis n,
      starRingEnd ℂ (dickeState n k x) *
        applyQACCircuit C (allZeroState (n + a)) (concatBasis x y)‖ ^ 2

/-- Superpolylogarithmic yet subpolynomial benchmark weight `k(n) = ⌊2^{√(log_2 n)}⌋`. -/
noncomputable def superPolylogWeight (n : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.log (n : ℝ) / Real.log 2))

/-- Open Problem 8.2 (Grier–Morris–Vasconcelos, arXiv:2612.13040v1):
There exist a constant depth `d : ℕ` and polynomial ancilla exponent `c : ℕ` (`1 ≤ c`) such that
for every `n ≥ 2`, some depth-`d` `QAC` circuit on `n + a` qubits with `a ≤ c * n ^ c` ancillae
prepares the superpolylogarithmic-weight Dicke state `|D_{k(n)}^n⟩` (`k(n) = ⌊2^{√(log_2 n)}⌋`)
with inverse-polynomial infidelity `1 - 1 / n` (i.e., fidelity at least `1 - 1 / n`). -/
def QAC0PreparesSuperPolylogDickeStates : Prop :=
  ∃ (d c : ℕ), 1 ≤ c ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∃ (a : ℕ) (C : QACCircuit (n + a) d),
        a ≤ c * n ^ c ∧
        (1 : ℝ) - (1 : ℝ) / (n : ℝ) ≤ dickeFidelity C (superPolylogWeight n)

/-! ### Sanity Theorems -/

theorem dickeFidelity_nonneg {n a d : ℕ} (C : QACCircuit (n + a) d) (k : ℕ) :
    0 ≤ dickeFidelity C k := by
  unfold dickeFidelity
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem applyQACGate_CZ_involutive {m : ℕ} (S : Finset (Fin m)) (ψ : Basis m → ℂ) :
    applyQACGate (QACGate.CZ S) (applyQACGate (QACGate.CZ S) ψ) = ψ := by
  funext x
  simp only [applyQACGate]
  split_ifs <;> simp

theorem empty_circuit_prepares_dicke_zero (n : ℕ) :
    dickeFidelity
      ({ layers := fun i => Fin.elim0 i, valid := fun i => Fin.elim0 i } : QACCircuit (n + 0) 0)
      0 = 1 := by
  unfold dickeFidelity
  have huniq : (Finset.univ : Finset (Basis 0)) = {Fin.elim0} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  have hcb : ∀ (x : Basis n) (i : Fin n), concatBasis x Fin.elim0 i = x i := by
    intro x i
    simp [concatBasis, Fin.addCases, i.isLt]; rfl
  have hzero : ∀ x : Basis n,
      starRingEnd ℂ (dickeState n 0 x) *
        applyQACCircuit
          ({ layers := fun i => Fin.elim0 i, valid := fun i => Fin.elim0 i } : QACCircuit (n + 0) 0)
          (allZeroState (n + 0)) (concatBasis x Fin.elim0) =
      if x = (fun _ => false) then (1 : ℂ) else 0 := by
    intro x
    simp only [applyQACCircuit, List.ofFn_zero, List.foldl_nil, allZeroState, dickeState,
      Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, div_one, hcb]
    by_cases hx : x = (fun _ => false)
    · subst hx
      have hw : hammingWeight (fun _ : Fin n => false) = 0 := by
        simp [hammingWeight]
      simp [hw]
    · have hnotall : ¬ (∀ i : Fin n, x i = false) := by
        intro hall
        apply hx
        funext i
        exact hall i
      simp [hx, hnotall]
  simp_rw [hzero]
  simp

end AI4S_AS1575
