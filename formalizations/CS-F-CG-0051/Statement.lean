import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic

/-!
# Open Problem CS-F-CG-0051: Hopcroft's Problem

## Problem Statement
Given `n` points and `n` lines in the Euclidean plane `ℝ²`, Hopcroft's problem asks to
decide whether some point lies on some line. Chan and Zheng (SODA 2022, arXiv:2111.03744;
ACM Trans. Algorithms 20(3):24, 2024) gave an `O(n^{4/3})`-time algorithm, matching the
conjectured lower bound, whereas an `Ω(n^{4/3})` lower bound is known only in restricted
partitioning models.

In the standard deterministic, non-uniform bounded-degree algebraic decision tree model
(each internal node evaluates a multivariate polynomial of total degree at most a fixed
constant `d` in the `5n` real coordinates of the `n` points `(x_i, y_i)` and `n` lines
`a_j x + b_j y + c_j = 0`, and branches on its sign `< 0`, `= 0`, or `> 0`), can Hopcroft's
problem be solved in `o(n^{4/3})` time?

## References
- Timothy M. Chan and Da Wei Zheng,
  *Hopcroft's Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees*,
  SODA 2022, pp. 190-210 (arXiv:2111.03744); journal version:
  ACM Transactions on Algorithms 20(3), Article 24 (2024), doi:10.1145/3591357.
- Jeff Erickson,
  *New Lower Bounds for Hopcroft's Problem*,
  Discrete & Computational Geometry 16(4) (1996), 389-418.
-/

namespace Boundless.Curated.CS_F_CG_0051

/-! ### Bounded-Degree Algebraic Decision Trees -/

/-- A `d`-bounded-degree ternary algebraic decision tree over `m` real variables:
each internal node queries the sign (`< 0`, `= 0`, `> 0`) of a multivariate polynomial
`p ∈ ℝ[X_0, ..., X_{m-1}]` with `MvPolynomial.totalDegree p ≤ d`. -/
inductive AlgDecTree (m d : ℕ) : Type where
  | leaf : Bool → AlgDecTree m d
  | branch :
      (p : MvPolynomial (Fin m) ℝ) →
      MvPolynomial.totalDegree p ≤ d →
      AlgDecTree m d → AlgDecTree m d → AlgDecTree m d →
      AlgDecTree m d

/-- Evaluation of an algebraic decision tree on an input vector `x : Fin m → ℝ`. -/
noncomputable def AlgDecTree.eval {m d : ℕ} : AlgDecTree m d → (Fin m → ℝ) → Bool
  | .leaf b, _ => b
  | .branch p _ lt eq gt, x =>
    let v := MvPolynomial.eval x p
    if v < 0 then lt.eval x
    else if v = 0 then eq.eval x
    else gt.eval x

/-- Worst-case depth (number of polynomial sign tests) of an algebraic decision tree. -/
def AlgDecTree.depth {m d : ℕ} : AlgDecTree m d → ℕ
  | .leaf _ => 0
  | .branch _ _ lt eq gt => 1 + max lt.depth (max eq.depth gt.depth)

/-! ### Hopcroft's Point-Line Incidence Problem -/

/-- Bijectively pack `n` planar points `(x_i, y_i)` and `n` lines `(a_j, b_j, c_j)` into
`Fin (5 * n) → ℝ`. -/
def packInstance {n : ℕ}
    (pts : Fin n → ℝ × ℝ) (lines : Fin n → ℝ × ℝ × ℝ) (idx : Fin (5 * n)) : ℝ :=
  if h1 : idx.val < 2 * n then
    let i : Fin n := ⟨idx.val / 2, by omega⟩
    if idx.val % 2 = 0 then (pts i).1 else (pts i).2
  else
    let off := idx.val - 2 * n
    let j : Fin n := ⟨off / 3, by omega⟩
    if off % 3 = 0 then (lines j).1
    else if off % 3 = 1 then (lines j).2.1
    else (lines j).2.2

/-- A valid line `(a, b, c)` in the plane has `(a, b) ≠ (0, 0)`. -/
def isValidLine (l : ℝ × ℝ × ℝ) : Prop :=
  l.1 ≠ 0 ∨ l.2.1 ≠ 0

/-- Exact incidence predicate: some point `(x_i, y_i)` lies on some line `a_j x + b_j y + c_j = 0`. -/
def hasIncidence {n : ℕ}
    (pts : Fin n → ℝ × ℝ) (lines : Fin n → ℝ × ℝ × ℝ) : Prop :=
  ∃ i j : Fin n, (lines j).1 * (pts i).1 + (lines j).2.1 * (pts i).2 + (lines j).2.2 = 0

/-- Decision tree `T` correctly solves Hopcroft's problem for size `n`. -/
def solvesHopcroft {n d : ℕ} (T : AlgDecTree (5 * n) d) : Prop :=
  ∀ (pts : Fin n → ℝ × ℝ) (lines : Fin n → ℝ × ℝ × ℝ),
    (∀ j : Fin n, isValidLine (lines j)) →
    (T.eval (packInstance pts lines) = true ↔ hasIncidence pts lines)

/-! ### Open Problem Statement -/

/-- **Hopcroft's Problem in `o(n^{4/3})` Algebraic Decision Tree Time**:
There exist a fixed constant degree bound `d ≥ 1` and a family of `d`-bounded-degree
algebraic decision trees `T n` solving Hopcroft's point-line incidence problem for every
`n ≥ 1`, whose depth satisfies `depth(T n) = o(n^{4/3})` (equivalently, for every `k ≥ 1`,
there exists `N` such that for all `n ≥ N`, `(k * depth(T n))^3 ≤ n^4`). -/
def OpenProblem : Prop :=
  ∃ (d : ℕ), 1 ≤ d ∧
    ∃ (T : ∀ n : ℕ, AlgDecTree (5 * n) d),
      (∀ n : ℕ, 1 ≤ n → solvesHopcroft (T n)) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k * (T n).depth) ^ 3 ≤ n ^ 4)

end Boundless.Curated.CS_F_CG_0051
