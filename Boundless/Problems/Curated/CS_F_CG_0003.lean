import Mathlib.Basic.Real.Basic

/-!
# Open Problem CS-F-CG-0003: Combinatorial Changes of Kinetic Delaunay Triangulations

## Problem Statement
Let `n` points move in the Euclidean plane `ℝ²`, each along a straight line at its own
constant velocity: `p_i(t) = a_i + t * v_i`. What is the maximum number of discrete
(combinatorial) changes of their Delaunay triangulation over all time `t ∈ ℝ`?
In particular, is the maximum number of combinatorial changes subcubic, i.e., `o(n³)`?

## References
- Natan Rubin,
  *On topological changes in the Delaunay triangulation of moving points*,
  arXiv:1304.3671 (2013).
- Natan Rubin,
  *On Kinetic Delaunay Triangulations: A Near Quadratic Bound for Unit Speed Motions*,
  arXiv:1312.2194 (2013).
- Erik D. Demaine, Joseph S. B. Mitchell, and Joseph O'Rourke (eds.),
  *The Open Problems Project*, Problem 2: Voronoi Diagram of Moving Points.
-/

namespace Boundless.Curated.CS_F_CG_0003

/-! ### Planar Euclidean Geometry and General Position -/

/-- Squared Euclidean distance between two points in `ℝ²`. -/
def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Three points `p, q, r ∈ ℝ²` are collinear. -/
def collinear (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- A configuration `P : Fin n → ℝ²` is in general position for Delaunay triangulations:
1. all points are pairwise distinct;
2. no three distinct points are collinear;
3. no four distinct points lie on a common circle. -/
def inGeneralPosition {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  (∀ i j : Fin n, P i = P j → i = j) ∧
  (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → ¬ collinear (P i) (P j) (P k)) ∧
  (∀ i j k l : Fin n,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ (c : ℝ × ℝ) (r2 : ℝ),
      ¬ (distSq (P i) c = r2 ∧ distSq (P j) c = r2 ∧
         distSq (P k) c = r2 ∧ distSq (P l) c = r2))

/-! ### Delaunay Triangulation and Linear Trajectories -/

/-- The canonical ordered triple `(i, j, k)` with `i < j < k` forms a triangle of the
Delaunay triangulation of `P` if `P i, P j, P k` are non-collinear and their open
circumcircle contains no other point of `P`. In general position, this predicate uniquely
determines the Delaunay triangulation of `P`. -/
def isDelaunayTriangle {n : ℕ} (P : Fin n → ℝ × ℝ) (i j k : Fin n) : Prop :=
  i < j ∧ j < k ∧ ¬ collinear (P i) (P j) (P k) ∧
  ∃ (c : ℝ × ℝ) (r2 : ℝ),
    0 < r2 ∧
    distSq (P i) c = r2 ∧
    distSq (P j) c = r2 ∧
    distSq (P k) c = r2 ∧
    ∀ l : Fin n, l ≠ i → l ≠ j → l ≠ k → r2 < distSq (P l) c

/-- Position of linearly moving points at time `t ∈ ℝ`: `p_i(t) = a_i + t * v_i`. -/
def posAt {n : ℕ} (a v : Fin n → ℝ × ℝ) (t : ℝ) (i : Fin n) : ℝ × ℝ :=
  ((a i).1 + t * (v i).1, (a i).2 + t * (v i).2)

/-! ### Open Problem Statement -/

/-- **Subcubic Bound for Kinetic Delaunay Triangulations of Linearly Moving Points**:
For every `ε > 0`, there exists `N : ℕ` such that for all `n ≥ N`, all linear motions
`p_i(t) = a_i + t * v_i` of `n` points in `ℝ²`, and every strictly increasing sequence of
general-position instants `ts 0 < ts 1 < ... < ts m` along which consecutive Delaunay
triangulations differ, the number of combinatorial changes satisfies `m ≤ ε * n³`. -/
def OpenProblem : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (a v : Fin n → ℝ × ℝ) (m : ℕ) (ts : Fin (m + 1) → ℝ),
        (∀ r s : Fin (m + 1), r < s → ts r < ts s) →
        (∀ r : Fin (m + 1), inGeneralPosition (posAt a v (ts r))) →
        (∀ r : Fin m,
          isDelaunayTriangle (posAt a v (ts r.castSucc)) ≠
          isDelaunayTriangle (posAt a v (ts r.succ))) →
        (m : ℝ) ≤ ε * (n : ℝ) ^ 3

end Boundless.Curated.CS_F_CG_0003
