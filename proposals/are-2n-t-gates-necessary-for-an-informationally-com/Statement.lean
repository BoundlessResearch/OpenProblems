/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B152fm-ID501): is `2n` the minimum
number of `T` gates for an informationally complete single-setting measurement of `n` qubits?

Source: G. Lo Monaco, S. Lorenzo, A. Ferraro, M. Paternostro, G. M. Palma and L. Innocenti, "The
non-stabilizerness cost of quantum state estimation", arXiv:2510.00157v2 (2025), Conjecture 2: "There
are IC t-doped POVMs iff t ≥ 2n." The paper proves that `t ≥ 2n / log₂ 3 ≈ 1.26 n` T gates are necessary
(Theorem 4) and that circuits with `t = 2n` achieving informational completeness exist (Theorem 5), and
verified by exhaustive search that no IC t-doped POVM with `t < 2n` exists for `n = 1, 2, 3`. Only the
necessity half (`t < 2n` impossible) is open.

Setting (paper, Sections I-II and V): an `n`-qubit state `ρ` is padded with `m` ancilla qubits in a
stabilizer state, a unitary `U` containing `t` T gates (and otherwise Clifford gates) acts on the `n + m`
qubits, and the computational basis is measured. The effective POVM has elements
`μ_b = (I ⊗ ⟨ψ|) U† |b⟩⟨b| U (I ⊗ |ψ⟩)`, `b ∈ {0,1}^{n+m}`; it is informationally complete (IC) iff the
`μ_b` span all operators on the `n`-qubit space (`s_μ = 4^n`).

What `Goal` states: for every `n ≥ 1`, every number `m` of ancillas and every Clifford+T circuit on
`n + m` qubits with fewer than `2n` T gates, the effective POVM with ancillas in `|0⟩^m` is not IC.

Modelling choices:
* Circuits are finite lists of the generators `H`, `S`, `T` and `CNOT` (Clifford group = `⟨H, S, CNOT⟩`
  up to global phase), acting as explicit complex `2^(n+m) × 2^(n+m)` matrices; the T count is the number
  of `T` entries (`T†= T S†` costs one `T`, so counting `T†` as a `T` changes nothing).
* Stabilizer ancillas and a stabilizer measurement basis are WLOG `|0⟩^m` and the computational basis,
  because the extra Clifford gates are absorbed into `U` (the paper makes the same reduction, Section II).
  The `m` ancilla qubits are the last `m` of the `n + m` wires.
* IC is `Submodule.span ℂ {μ_b} = ⊤` in the complex `2^n × 2^n` matrices (equivalent to the real span of
  the Hermitian `μ_b` being all Hermitian operators, `dim = 4^n`).
* Numerical sanity check (scratch script, not part of this file): random circuits for `(n, m) = (1, 1),
  (1, 2), (2, 2)` give `s_μ = 2^n (3/2)^t` at small `t` (e.g. `n=2`: ranks 4, 6, 9 for `t = 0, 1, 2`), as
  in the paper's Theorem 6, and `s_μ = 4 = 4^n` is reached for `n = 1` at `t = 2`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.TDopedInformationalCompletenessTCount

open Matrix

/-- Generators of Clifford+T circuits on `N` qubits (`H`, `S`, `T` on one wire, `CNOT` control/target). -/
inductive Gate (N : ℕ)
  | H (i : Fin N)
  | S (i : Fin N)
  | T (i : Fin N)
  | CNOT (c t : Fin N)

/-- Basis states of `N` qubits. -/
abbrev Basis (N : ℕ) := Fin N → Bool

/-- The matrix of a single gate in the computational basis (`x` is the row, `y` the column). -/
noncomputable def gateMatrix {N : ℕ} : Gate N → Matrix (Basis N) (Basis N) ℂ
  | .H i => fun x y =>
      if (∀ j, j ≠ i → x j = y j) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x i = true ∧ y i = true then -1 else 1)
      else 0
  | .S i => fun x y => if x = y then (if x i = true then Complex.I else 1) else 0
  | .T i => fun x y =>
      if x = y then (if x i = true then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) else 0
  | .CNOT c t => fun x y => if x = Function.update y t (xor (y t) (y c)) then 1 else 0

/-- Number of `T` gates of a circuit. -/
def tCount {N : ℕ} (L : List (Gate N)) : ℕ :=
  (L.filter fun g => match g with | .T _ => true | _ => false).length

/-- A circuit is well formed if every `CNOT` has distinct control and target. -/
def WellFormed {N : ℕ} (L : List (Gate N)) : Prop :=
  ∀ c t, Gate.CNOT c t ∈ L → c ≠ t

/-- The unitary of a circuit: the gates are applied in list order, the head first. -/
noncomputable def circuitMatrix {N : ℕ} (L : List (Gate N)) : Matrix (Basis N) (Basis N) ℂ :=
  L.foldl (fun M g => gateMatrix g * M) 1

/-- The effective POVM element of outcome `b` on the `n` data qubits, when the last `m` wires start in
`|0⟩^m`: `μ_b(s, s') = conj(⟨b|U|s,0⟩) · ⟨b|U|s',0⟩`. -/
noncomputable def povmElement (n m : ℕ) (L : List (Gate (n + m))) (b : Basis (n + m)) :
    Matrix (Basis n) (Basis n) ℂ :=
  fun s s' =>
    let ket : Basis n → Basis (n + m) := fun s k =>
      if h : k.val < n then s ⟨k.val, h⟩ else false
    star (circuitMatrix L b (ket s)) * circuitMatrix L b (ket s')

/-- The effective POVM of the circuit is informationally complete: its elements span all operators. -/
def IsInformationallyComplete (n m : ℕ) (L : List (Gate (n + m))) : Prop :=
  Submodule.span ℂ (Set.range (povmElement n m L)) = ⊤

/-- Lo Monaco et al., Conjecture 2 (necessity half): no `t`-doped POVM with `t < 2n` T gates is
informationally complete. -/
def Goal : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∀ L : List (Gate (n + m)),
    WellFormed L → tCount L < 2 * n → ¬ IsInformationallyComplete n m L

end Boundless.Problems.Curated.TDopedInformationalCompletenessTCount
