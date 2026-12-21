/-
Boundless Curated (literature): the smallest `(n-1)`-gon enclosing a unit-area convex `n`-gon
(Elliot Hong, Dan Ismailescu, Alex Kwak, Grace Yeeun Park, "On the smallest area `(n-1)`-gon
containing a convex `n`-gon", arXiv:2108.00326; Periodica Mathematica Hungarica, 2023).

Verbatim conjecture (abstract): "We conjecture that for every `n ≥ 6`, every unit area convex
`n`-gon is contained in a `(n-1)`-gon of area no greater than `1 + tan(2π/n) sec(π/n)/n`."

Known. The paper proves the two smallest cases, both tight (worst case = regular polygon): every
unit-area convex pentagon lies in a convex quadrilateral of area at most `3/√5`, and every
unit-area convex hexagon lies in a convex pentagon of area at most `7/6`. The general closed-form
bound above is open for `n ≥ 7`.

`Goal` states the conjecture: for every `n ≥ 6`, every unit-area convex `n`-gon is contained in a
convex `(n-1)`-gon whose area is at most `enclosingBound n = 1 + tan(2π/n)/(n·cos(π/n))`
(`sec = 1/cos`).

Modelling choices.
* The plane is `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure `volume`; the area of a polygon is
  the `volume` of its convex hull.
* A convex `n`-gon is given by its `n` vertices `P : Fin n → Plane` in strictly convex position
  (`InConvexPosition`: no vertex lies in the convex hull of the others), so the hull really has
  `n` vertices; the polygon itself is `convexHull ℝ (Set.range P)`. Convex position forces the
  vertices to be distinct.
* "Unit area" is `volume (convexHull ℝ (Set.range P)) = 1`.
* An enclosing `(n-1)`-gon is the convex hull of `n-1` points `Q : Fin (n-1) → Plane` (possibly
  collinear/coincident, so a polygon with at most `n-1` sides), required to contain the `n`-gon
  with its area at most the bound. This replaces the defective original, whose `minEnclosingArea`
  was a free real field (only `≥ 1`): here the enclosing area is the genuine `volume` of an actual
  enclosing hull, so the inequality is a real geometric statement.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Boundless.Problems.Curated.SmallestEnclosingNMinusOneGon

open MeasureTheory

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vertices `P` are in strictly convex position: no vertex lies in the convex hull of the
others. This makes `convexHull ℝ (Set.range P)` a genuine `n`-gon and forces the `P i` distinct. -/
def InConvexPosition {n : ℕ} (P : Fin n → Plane) : Prop :=
  ∀ i : Fin n, P i ∉ convexHull ℝ {x | ∃ j : Fin n, j ≠ i ∧ x = P j}

/-- The conjectured area upper bound `1 + tan(2π/n)·sec(π/n)/n = 1 + tan(2π/n)/(n·cos(π/n))`. -/
noncomputable def enclosingBound (n : ℕ) : ℝ :=
  1 + Real.tan (2 * Real.pi / (n : ℝ)) / ((n : ℝ) * Real.cos (Real.pi / (n : ℝ)))

/-- **Hong–Ismailescu–Kwak–Park conjecture (arXiv:2108.00326).** For every `n ≥ 6`, every
unit-area convex `n`-gon (vertices `P` in convex position, hull area `1`) is contained in a convex
`(n-1)`-gon (the hull of `n-1` points `Q`) of area at most `enclosingBound n`. -/
def Goal : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ P : Fin n → Plane, InConvexPosition P →
    volume (convexHull ℝ (Set.range P)) = 1 →
      ∃ Q : Fin (n - 1) → Plane,
        convexHull ℝ (Set.range P) ⊆ convexHull ℝ (Set.range Q) ∧
        volume (convexHull ℝ (Set.range Q)) ≤ ENNReal.ofReal (enclosingBound n)

end Boundless.Problems.Curated.SmallestEnclosingNMinusOneGon
