/-
Boundless Curated MATH-AN-AN-0097: Falconer's problem for dot product sets. Does every compact set
`E ⊂ ℝ^d` (`d ≥ 2`) with Hausdorff dimension `dim_H E > d/2` have a dot product set
`Π(E) = {x · y : x, y ∈ E}` of positive Lebesgue measure?

Source: W. Burstein, A. Iosevich and A. Yavicoli, "Falconer's conjecture through descent and
chaining", arXiv:2611.14867v1 (Nov 2026), Section 1.8: for compact `E ⊂ ℝ^d` with
`Π(E) = {x·y : x, y ∈ E}`, whether `dim_H E > d/2` forces `Π(E)` to have positive length "remains
open". The threshold `(d+1)/2` is sufficient (from the general results of Iosevich, Taylor and
Uriarte-Tuero); thickened lattices show that `d/2` cannot be lowered.

What `Goal` states: for every `d ≥ 2` and every compact `E ⊆ EuclideanSpace ℝ (Fin d)` with
`d/2 < dimH E`, the set `Π(E)` has positive one-dimensional Lebesgue measure
(`0 < volume Π(E)`). This is the positive answer at the lattice threshold `d/2`; `¬ Goal`
(a compact `E` with `dim_H E > d/2` and `|Π(E)| = 0`) answers it negatively.

Modelling choices:
* Mathlib's `dimH` (Hausdorff dimension, valued in `ℝ≥0∞`) and `MeasureTheory.volume` on `ℝ` are
  used directly. The supplied statement instead used a Frostman `s`-measure (`s > d/2`) and finite
  interval covers of `Π(E) ∩ [a, b]`; for compact `E` both are equivalent to the form here
  (Frostman's lemma; `Π(E)` is compact, so its outer content equals its Lebesgue measure), so the
  direct form is preferred.
* `E` is compact, as in the source. `Π(E)` is then the continuous image of `E × E`, hence compact
  and measurable, so `volume` is not an outer-measure junk value.
* The dot product is the Euclidean inner product of `EuclideanSpace ℝ (Fin d)`, whose metric is
  the Euclidean one used by `dimH`. Pairs with `x = y` are included, as in the source.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Boundless.Problems.Curated.FalconerDotProductSets

open MeasureTheory
open scoped ENNReal

/-- Euclidean `d`-space. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The dot product set `Π(E) = {x · y : x, y ∈ E}`. -/
def dotProductSet {d : ℕ} (E : Set (Rd d)) : Set ℝ :=
  {t : ℝ | ∃ x ∈ E, ∃ y ∈ E, inner ℝ x y = t}

/-- Falconer's problem for dot products at threshold `d/2`: every compact `E ⊂ ℝ^d`, `d ≥ 2`,
with `dim_H E > d/2` has a dot product set of positive Lebesgue measure. -/
def Goal : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ E : Set (Rd d), IsCompact E →
    (d : ℝ≥0∞) / 2 < dimH E → 0 < volume (dotProductSet E)

end Boundless.Problems.Curated.FalconerDotProductSets
