/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170db-TC938): can every
box-constrained linear program be solved to accuracy `ε` using `O(√n · log(mU/ε))` linear-system
solves?

Source: Song, "Faster Linear Programming via a Robust Interior Point Method" (arXiv:2609.30853,
September 2026). The paper improves the number of linear-system solves for box-constrained LP from
Lee–Sidford's `log^{13}` dependence to `log^4`, and in the abstract states: "We conjecture that
`O(√n log(mU/ε))` such linear-system solves suffice." Whether this near-optimal bound is achievable
is open.

What `Goal` states: there is a universal constant `C ≥ 1` such that every nondegenerate bounded
box-constrained LP `min { cᵀx : Aᵀx = b, l ≤ x ≤ u }` with certified magnitude bound `U` can be
solved to additive accuracy `ε = 1/ε⁻¹` using at most
`C · (⌊√n⌋ + 1) · (⌊log₂(m·U·ε⁻¹ + 2)⌋ + 1)` exact linear-system solves of the form `(AᵀDA) y = v`.

Formalisation choices and the caveat carried from the checker: the algorithm is modelled as a
`LinearSystemSolverTree` of bounded query budget — at each node it either returns a candidate vector
or submits a strictly positive diagonal weight `D` and right-hand side `v`, and branches on the
exact solution `y` of the normal equations `(AᵀDA) y = v` (solver-tree model with exact responses).
Success means that for every exact response at every node the returned vector is feasible and within
`ε` of the optimum. All arithmetic is over exact rationals; `n ≤ m`, full column rank, strict
feasibility and the magnitude bound `U` are part of a valid instance.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.SqrtRankLinearSystemSolvesLp

/-- Exact rational inner product of two length-`m` vectors. -/
def ratDot {m : Nat} (u v : Fin m → Rat) : Rat :=
  (List.finRange m).foldl (fun acc i => acc + u i * v i) 0

/-- Exact rational matrix-transpose-vector product `(Aᵀ x)_j = ∑_i A_{i,j} x_i`. -/
def ratMatTVec {m n : Nat} (A : Fin m → Fin n → Rat) (x : Fin m → Rat) : Fin n → Rat :=
  fun j => (List.finRange m).foldl (fun acc i => acc + A i j * x i) 0

/-- Exact rational normal-equation matrix `(Aᵀ D A)_{j,k} = ∑_i D_i A_{i,j} A_{i,k}`. -/
def ratNormalMat {m n : Nat} (A : Fin m → Fin n → Rat) (D : Fin m → Rat) :
    Fin n → Fin n → Rat :=
  fun j k => (List.finRange m).foldl (fun acc i => acc + D i * A i j * A i k) 0

/-- A nondegenerate, bounded, box-constrained LP instance `min { cᵀx : Aᵀx = b, l ≤ x ≤ u }` with a
strictly feasible interior point `x₀` and certified magnitude bound `U ≥ 4`. -/
structure BoxLPInstance (m n : Nat) where
  m_pos : m ≥ 1
  n_pos : n ≥ 1
  n_le_m : n ≤ m
  A : Fin m → Fin n → Rat
  b : Fin n → Rat
  c : Fin m → Rat
  l : Fin m → Rat
  u : Fin m → Rat
  x₀ : Fin m → Rat
  U : Nat
  U_ge_4 : U ≥ 4
  full_col_rank : ∀ y : Fin n → Rat, (∀ i, (List.finRange n).foldl (fun acc j => acc + A i j * y j) 0 = 0) → ∀ j, y j = 0
  no_zero_row : ∀ i : Fin m, ∃ j : Fin n, A i j ≠ 0
  box_valid : ∀ i : Fin m, l i < u i
  x₀_eq : ∀ j : Fin n, ratMatTVec A x₀ j = b j
  x₀_strict_box : ∀ i : Fin m, l i < x₀ i ∧ x₀ i < u i
  U_bounds_c : ∀ i : Fin m, -(U : Rat) ≤ 4 * c i ∧ 4 * c i ≤ (U : Rat)
  U_bounds_box : ∀ i : Fin m, 4 * (u i - l i) ≤ (U : Rat)
  U_bounds_slack : ∀ i : Fin m,
    4 ≤ (U : Rat) * (x₀ i - l i) ∧ 4 ≤ (U : Rat) * (u i - x₀ i)

/-- Feasibility of `x` for a `BoxLPInstance`. -/
def IsLPFeasible {m n : Nat} (inst : BoxLPInstance m n) (x : Fin m → Rat) : Prop :=
  (∀ j, ratMatTVec inst.A x j = inst.b j) ∧
  (∀ i, inst.l i ≤ x i ∧ x i ≤ inst.u i)

/-- An interactive linear-system-solve algorithm of query budget `T`: at each step it either
returns a candidate vector `x` or submits a strictly positive diagonal weight `D` and right-hand
side `v` to an exact `(Aᵀ D A) y = v` solver and branches on the solution `y`. -/
inductive LinearSystemSolverTree (m n : Nat) : Nat → Type where
  | done : (Fin m → Rat) → LinearSystemSolverTree m n 0
  | query {t : Nat}
      (D : Fin m → Rat)
      (D_pos : ∀ i, 0 < D i)
      (v : Fin n → Rat)
      (cont : (Fin n → Rat) → LinearSystemSolverTree m n t) :
      LinearSystemSolverTree m n (t + 1)

/-- Semantic correctness of a `LinearSystemSolverTree` of budget `T` on instance `inst` with
accuracy tolerance `ε = 1 / epsDenom`: for every exact response `y` satisfying `(Aᵀ D A) y = v`, the
final returned vector `x` is feasible and within `ε` of optimal. -/
def SolverTreeSucceeds {m n : Nat} (inst : BoxLPInstance m n) (epsDenom : Nat) :
    {t : Nat} → LinearSystemSolverTree m n t → Prop
  | 0, .done x =>
      IsLPFeasible inst x ∧
      ∀ xOpt : Fin m → Rat, IsLPFeasible inst xOpt →
        ratDot inst.c x ≤ ratDot inst.c xOpt + (1 : Rat) / (epsDenom : Rat)
  | _ + 1, .query D _ v cont =>
      ∀ y : Fin n → Rat,
        (∀ j, ratDot (ratNormalMat inst.A D j) y = v j) →
        SolverTreeSucceeds inst epsDenom (cont y)

/-- **Open problem (Song, arXiv:2609.30853).** Is there a universal constant `C ≥ 1` such that every
nondegenerate bounded box-constrained LP with certified bound `U` can be solved to additive accuracy
`ε = 1/epsDenom` using at most `C · (⌊√n⌋ + 1) · (⌊log₂(m·U·epsDenom + 2)⌋ + 1)` linear-system
solves of the form `(Aᵀ D A) y = v`? -/
def Goal : Prop :=
  ∃ C : Nat, C ≥ 1 ∧
    ∀ (m n epsDenom : Nat) (inst : BoxLPInstance m n),
      epsDenom ≥ 1 →
      let budget := C * (Nat.sqrt n + 1) * (Nat.log2 (m * inst.U * epsDenom + 2) + 1)
      ∃ tree : LinearSystemSolverTree m n budget,
        SolverTreeSucceeds inst epsDenom tree

end Boundless.Problems.Curated.SqrtRankLinearSystemSolvesLp
