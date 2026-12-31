/-
Boundless Curated: the planar discrete Brunn–Minkowski conjecture for triangulation counts
(Böröczky, Matolcsi, Ruzsa, Santos and Serra).

Source: K. J. Böröczky, M. Matolcsi, I. Z. Ruzsa, F. Santos, O. Serra, "Triangulations and a
discrete Brunn–Minkowski inequality in the plane", Discrete Comput. Geom. 64 (2020) 396–426,
arXiv:1812.04117, Conjecture 1: if finite `A, B ⊂ ℝ²` are not collinear, then
`tr(A + B)^(1/2) ≥ tr(A)^(1/2) + tr(B)^(1/2)`, where `tr(A)` is the number of triangles in any
triangulation of `A`, namely `tr(A) = b + 2i - 2` with `b` and `i` the numbers of points of `A`
on the boundary and in the interior of the convex hull `[A]`.

Known: proved when `[A] = [B]`, when `B = A ∪ {b}`, when `|B| = 3`, and when neither set has
interior points; open in general.

`Goal` states the conjecture for all non-collinear finite `A, B ⊂ ℝ × ℝ`.

Formalisation choices:
* `tr` is computed from the point set itself: `b` counts the points of `A` in the frontier of
  `convexHull ℝ A`, `i` the points in its interior (no free count fields).
* `A + B` is the Minkowski sum of finsets (pointwise addition, classical decidability).
* `tr` is a real number (`b + 2 i - 2` cast to `ℝ`; for non-collinear `A`, `b ≥ 3`, so no
  truncation occurs); square roots are `Real.sqrt`.
* Non-collinearity of both `A` and `B` is the paper's hypothesis (it makes `tr` meaningful);
  `A + B` is then non-collinear as well.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.MatolcsiRuzsaTriangulationBrunnMinkowski

open scoped Pointwise
open Classical

/-- Number of points of `A` on the boundary of its convex hull. -/
noncomputable def boundaryCount (A : Finset (ℝ × ℝ)) : ℕ :=
  (A.filter (fun p => p ∈ frontier (convexHull ℝ (A : Set (ℝ × ℝ))))).card

/-- Number of points of `A` in the interior of its convex hull. -/
noncomputable def interiorCount (A : Finset (ℝ × ℝ)) : ℕ :=
  (A.filter (fun p => p ∈ interior (convexHull ℝ (A : Set (ℝ × ℝ))))).card

/-- The number of triangles in any triangulation of a non-collinear planar point set:
`tr(A) = b + 2 i - 2`. -/
noncomputable def tr (A : Finset (ℝ × ℝ)) : ℝ :=
  (boundaryCount A : ℝ) + 2 * (interiorCount A : ℝ) - 2

/-- Conjecture 1 of Böröczky–Matolcsi–Ruzsa–Santos–Serra. -/
def Goal : Prop :=
  ∀ A B : Finset (ℝ × ℝ),
    ¬ Collinear ℝ (A : Set (ℝ × ℝ)) → ¬ Collinear ℝ (B : Set (ℝ × ℝ)) →
      Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (A + B))

end Boundless.Problems.Curated.MatolcsiRuzsaTriangulationBrunnMinkowski
