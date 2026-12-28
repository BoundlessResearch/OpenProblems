import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# AS1574: Polylogarithmic-Ancilla Constant-Depth Single-Qubit Unitary Synthesis over Clifford+T+Fanout

## Primary Source
Daniel Grier, Jackson Morris, and Francisca Vasconcelos,
*How OpenAI Proved Parity $\notin \mathsf{QAC}^0$ and the State of Quantum Circuit Complexity*,
arXiv:2612.13040v1 (December 8, 2026), Section 8.2, Open Problem 8.6.
URL: https://arxiv.org/html/2612.13040v1

## Verbatim Open Problem Quote
"Can an arbitrary single-qubit unitary be approximated to error ε by a constant-depth circuit
over {H, T, CNOT, Fanout} using only polylog(1/ε) ancillae, without pre-supplied resource
states or intermediate measurements?"

## Mathematical Context & Open-Gap Analysis
With unbounded quantum Fanout and arbitrary single-qubit rotations, the constant-depth quantum
circuit hierarchy collapses: $\mathsf{QNC}_f^0 = \mathsf{QAC}_f^0 = \mathsf{QTC}_f^0$
(Høyer–Špalek 2005; Takahashi–Tani 2016). To test gate-set robustness over a fixed universal
gate set $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$:
- Kim (2024) achieved constant-depth single-qubit synthesis using Clifford+$T$ and Fanout with
  pre-supplied catalytic resource states.
- Vasconcelos (2026) achieved clean, unitary constant-depth synthesis in $\mathsf{QAC}_f^0$
  (using generalized Toffoli gates) with $O(\log^{1+\delta}(1/\varepsilon))$ clean ancillae.
- Folkertsma and Speelman (2026) proved qualitative gate-set robustness for $\mathsf{QNC}_f^0$
  over $\{H, T, \mathrm{CNOT}, \mathrm{Fanout}\}$, but combining their depth-compression
  procedure with bounded-width synthesis incurs $2^{O((\log\log(1/\varepsilon))^2)}$ ancillae.

Closing the space gap from quasipolylogarithmic $2^{O((\log\log(1/\varepsilon))^2)}$ down to
$\mathrm{polylog}(1/\varepsilon)$ clean ancillae—without generalized Toffoli gates, catalytic
resource states, or intermediate measurements—remains open.

## Formalization & Degenerate-Case Audit
- Computational basis on $n$ qubits: `Basis n := Fin n → Bool`.
- Every gate in `{H, T, CNOT, Fanout}` is represented constructively in `QNCfGate n` with its
  explicit qubit support (`gateSupport`) and exact unitary state-vector action (`applyGate`).
- A parallel layer (`LayerValid`) enforces pairwise disjoint gate supports; a depth-`d` circuit
  (`QNCfCircuit (a + 1) d`) applies `d` valid layers sequentially on 1 target qubit (`wire 0`)
  plus `a` clean ancillae initialized in $|0^a\rangle$ (`embedClean`).
- Target accuracy is restricted to $0 < \varepsilon \le 1/2$ so that $\log(1/\varepsilon) \ge \log 2 > 0$,
  preventing `Real.log` junk values at $\varepsilon \ge 1$ or $\varepsilon \le 0$.
- Global phase $e^{i\theta}$ is explicitly allowed in `ApproximatesClean`, matching standard
  single-qubit unitary synthesis over $U(2)$.
- Sanity theorems `applyGate_H_involutive`, `applyGate_CNOT_involutive`,
  `applyGate_Fanout_involutive`, `l2NormSq_nonneg`, and `empty_circuit_approximates_id`
  confirm nontriviality and exact gate semantics.
-/

namespace AI4S_AS1574

/-- Computational basis bitstrings on `n` qubits (`false` = |0⟩, `true` = |1⟩). -/
abbrev Basis (n : ℕ) := Fin n → Bool

/-- Elementary gates in the fixed universal constant-depth gate set `{H, T, CNOT, Fanout}`
acting on `n` qubits. -/
inductive QNCfGate (n : ℕ) : Type
  | H (q : Fin n)
  | T (q : Fin n)
  | CNOT (c t : Fin n) (hne : c ≠ t)
  | Fanout (c : Fin n) (targets : Finset (Fin n)) (hnc : c ∉ targets)

/-- The set of qubits on which a gate acts nontrivially. -/
def gateSupport {n : ℕ} : QNCfGate n → Finset (Fin n)
  | .H q => {q}
  | .T q => {q}
  | .CNOT c t _ => {c, t}
  | .Fanout c targets _ => insert c targets

/-- Exact constructive unitary action of a single gate in `{H, T, CNOT, Fanout}` on an
`n`-qubit state vector `ψ : Basis n → ℂ`. -/
noncomputable def applyGate {n : ℕ} (g : QNCfGate n) (ψ : Basis n → ℂ) : Basis n → ℂ :=
  match g with
  | .H q =>
      fun x =>
        (1 / (Real.sqrt 2 : ℂ)) *
          (ψ (Function.update x q false) +
            (if x q then (-1 : ℂ) else 1) * ψ (Function.update x q true))
  | .T q =>
      fun x =>
        (if x q then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) * ψ x
  | .CNOT c t _ =>
      fun x => ψ (Function.update x t (xor (x t) (x c)))
  | .Fanout c targets _ =>
      fun x => ψ (fun i => if i ∈ targets then xor (x i) (x c) else x i)

/-- A layer is valid if all gates in the layer act on pairwise disjoint qubit supports. -/
def LayerValid {n : ℕ} (L : List (QNCfGate n)) : Prop :=
  L.Pairwise (fun g₁ g₂ => Disjoint (gateSupport g₁) (gateSupport g₂))

/-- Sequential evaluation of the commuting gates in a single parallel layer. -/
noncomputable def applyLayer {n : ℕ} (L : List (QNCfGate n)) (ψ : Basis n → ℂ) : Basis n → ℂ :=
  L.foldl (fun acc g => applyGate g acc) ψ

/-- A depth-`d` quantum circuit over `{H, T, CNOT, Fanout}` on `n` qubits without intermediate
measurements. -/
structure QNCfCircuit (n d : ℕ) where
  layers : Fin d → List (QNCfGate n)
  valid : ∀ i : Fin d, LayerValid (layers i)

/-- Exact unitary state-vector action of a depth-`d` `{H, T, CNOT, Fanout}` circuit. -/
noncomputable def applyCircuit {n d : ℕ} (C : QNCfCircuit n d) (ψ : Basis n → ℂ) : Basis n → ℂ :=
  (List.ofFn C.layers).foldl (fun acc L => applyLayer L acc) ψ

/-- A `2 × 2` complex matrix indexed by `Bool` is unitary iff `U * Uᴴ = 1`. -/
def IsUnitary2 (U : Matrix Bool Bool ℂ) : Prop :=
  U * U.conjTranspose = 1

/-- Action of a single-qubit operator `U` on a single-qubit state `ψ : Bool → ℂ`. -/
def applySingleQubit (U : Matrix Bool Bool ℂ) (ψ : Bool → ℂ) : Bool → ℂ :=
  fun b => U b false * ψ false + U b true * ψ true

/-- Unit-norm condition for a single-qubit state `ψ : Bool → ℂ`. -/
def IsUnitQubitState (ψ : Bool → ℂ) : Prop :=
  ‖ψ false‖ ^ 2 + ‖ψ true‖ ^ 2 = 1

/-- Clean ancilla embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0^a⟩` on `a + 1` qubits (wire `0` is the target qubit,
wires `1, ..., a` are initialized to `|0⟩`). -/
def embedClean (a : ℕ) (ψ : Bool → ℂ) : Basis (a + 1) → ℂ :=
  fun x => if ∀ i : Fin a, x i.succ = false then ψ (x 0) else 0

/-- Squared Euclidean ($\ell_2$) norm of an `n`-qubit state vector. -/
noncomputable def l2NormSq {n : ℕ} (φ : Basis n → ℂ) : ℝ :=
  ∑ x : Basis n, ‖φ x‖ ^ 2

/-- Clean unitary approximation of a single-qubit unitary `U` to Euclidean operator-norm error `ε`
(up to a global phase $e^{i\theta}$) using `a` clean ancillae initialized and returned to $|0^a\rangle$. -/
def ApproximatesClean {a d : ℕ} (C : QNCfCircuit (a + 1) d)
    (U : Matrix Bool Bool ℂ) (ε : ℝ) : Prop :=
  ∃ θ : ℝ, ∀ ψ : Bool → ℂ, IsUnitQubitState ψ →
    l2NormSq (fun x =>
      applyCircuit C (embedClean a ψ) x -
      Complex.exp (Complex.I * (θ : ℂ)) * embedClean a (applySingleQubit U ψ) x) ≤ ε ^ 2

/-- Open Problem 8.6 (Grier–Morris–Vasconcelos, arXiv:2612.13040v1):
There exist universal constants `d, k : ℕ` and `c > 0` such that for every target error
`0 < ε ≤ 1/2` and every single-qubit unitary `U ∈ U(2)`, some depth-`d` circuit over
`{H, T, CNOT, Fanout}` using at most `c * (log (1 / ε))^k + c` clean ancillae cleanly
approximates `U` to error `ε`. -/
def QNCf0PolylogAncillaSingleQubitSynthesis : Prop :=
  ∃ (d k : ℕ) (c : ℝ), 0 < c ∧
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (U : Matrix Bool Bool ℂ), IsUnitary2 U →
        ∃ (a : ℕ) (C : QNCfCircuit (a + 1) d),
          (a : ℝ) ≤ c * (Real.log (1 / ε)) ^ k + c ∧
          ApproximatesClean C U ε

/-! ### Sanity Theorems -/

theorem l2NormSq_nonneg {n : ℕ} (φ : Basis n → ℂ) : 0 ≤ l2NormSq φ := by
  unfold l2NormSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem applyGate_CNOT_involutive {n : ℕ} (c t : Fin n) (hne : c ≠ t)
    (ψ : Basis n → ℂ) :
    applyGate (QNCfGate.CNOT c t hne) (applyGate (QNCfGate.CNOT c t hne) ψ) = ψ := by
  funext x
  simp only [applyGate]
  congr 1
  funext i
  by_cases hi : i = t
  · subst hi
    simp only [Function.update_self, Function.update_of_ne hne]
    cases x i <;> cases x c <;> rfl
  · simp [Function.update_of_ne hi]

theorem applyGate_Fanout_involutive {n : ℕ} (c : Fin n) (targets : Finset (Fin n))
    (hnc : c ∉ targets) (ψ : Basis n → ℂ) :
    applyGate (QNCfGate.Fanout c targets hnc) (applyGate (QNCfGate.Fanout c targets hnc) ψ) = ψ := by
  funext x
  simp only [applyGate]
  congr 1
  funext i
  by_cases hi : i ∈ targets
  · simp only [hi, ↓reduceIte, hnc]
    cases x i <;> cases x c <;> rfl
  · simp [hi]

theorem applyGate_H_involutive {n : ℕ} (q : Fin n) (ψ : Basis n → ℂ) :
    applyGate (QNCfGate.H q) (applyGate (QNCfGate.H q) ψ) = ψ := by
  funext x
  simp only [applyGate, Function.update_idem, Function.update_self]
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg (· ^ 2) h
    rw [h2] at this
    norm_num at this
  cases hx : x q
  · have hupd : Function.update x q false = x := by
      funext i
      by_cases hi : i = q
      · subst hi; simp [hx]
      · simp [Function.update_of_ne hi]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hupd]
    field_simp [hne]
    rw [h2]
    ring
  · have hupd : Function.update x q true = x := by
      funext i
      by_cases hi : i = q
      · subst hi; simp [hx]
      · simp [Function.update_of_ne hi]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hupd]
    field_simp [hne]
    rw [h2]
    ring

theorem empty_circuit_approximates_id :
    ApproximatesClean
      ({ layers := fun i => Fin.elim0 i, valid := fun i => Fin.elim0 i } : QNCfCircuit (0 + 1) 0)
      (1 : Matrix Bool Bool ℂ) 0 := by
  refine ⟨0, fun ψ _ => ?_⟩
  have hId : applySingleQubit (1 : Matrix Bool Bool ℂ) ψ = ψ := by
    funext b
    cases b <;> simp [applySingleQubit]
  rw [hId]
  simp [applyCircuit, l2NormSq]

end AI4S_AS1574
