import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Open Problem DB984: Isoperimetric Maximality of the Disc for Minimum Slicing Cost

Primary source: Alberto Bressan, Maria Teresa Chiri, and Elsa M. Marchini,
"On the Value Function for a Class of Set Motion Problems",
`arXiv:2609.36133v1` [math.OC], Definition 1.3 and Conjecture 5.1 (equation (5.1)),
September 2026.

For a bounded open set `G ⊂ ℝ²` with finite perimeter and unit area (`volume G = 1`),
a slicing of `G` is a nested family `t ↦ Ω t ⊆ G` (`t ∈ [0, 1]`) with `volume (Ω t) = t`.
Its slicing energy is `∫_{0}^{1} ℋ¹(G ∩ ∂(Ω t)) dt`, and the slicing cost `V(G)` is
the infimum of this energy over all slicings of `G`.

Conjecture 5.1 (Slicing Conjecture) asserts that among all unit-area bounded open sets
`G ⊂ ℝ²` with finite perimeter, `V(G) ≤ (2 / (3 √π)) (1 + log 4) = V(D)`, with
equality if and only if `G` is a unit-area disc (framed up to `ℒ²`-null sets, since
removing a slit of zero Lebesgue measure preserves unit area while potentially changing
the slicing cost).
-/

namespace DriveCurated.Batch231.DB984

open scoped MeasureTheory ENNReal
open MeasureTheory

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Explicit slicing cost `V(D) = (2 / (3 √π)) (1 + log 4)` of a unit-area disc
    (`arXiv:2609.36133v1`, equation (5.1) and Appendix). -/
noncomputable def discSlicingCost : ℝ≥0∞ :=
  ENNReal.ofReal ((2 / (3 * Real.sqrt Real.pi)) * (1 + Real.log 4))

/-- A slicing of a unit-area set `G ⊂ ℝ²` (`arXiv:2609.36133v1`, Definition 1.3):
    a family `Ω : ℝ → Set Plane` for `t ∈ [0, 1]` satisfying `Ω t ⊆ G`, monotonicity in `t`
    (which together with the area condition forces strict inclusion `Ω t₁ ⊂ Ω t₂` for
    `t₁ < t₂`), `volume (Ω t) = t`, and Lebesgue measurability of the relative boundary length
    profile `t ↦ μH[1] (G ∩ frontier (Ω t))`. -/
def IsSlicing (G : Set Plane) (Ω : ℝ → Set Plane) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, Ω t ⊆ G) ∧
  (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 → Ω t₁ ⊆ Ω t₂) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, volume (Ω t) = ENNReal.ofReal t) ∧
  Measurable (fun t : ℝ => μH[1] (G ∩ frontier (Ω t)))

/-- Slicing energy `J(Ω) = ∫_{0}^{1} ℋ¹(G ∩ ∂(Ω t)) dt` (`arXiv:2609.36133v1`, (OSP)). -/
noncomputable def slicingEnergy (G : Set Plane) (Ω : ℝ → Set Plane) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc (0 : ℝ) 1, μH[1] (G ∩ frontier (Ω t))

/-- Infimum slicing cost `V(G)` over all slicings of `G`. -/
noncomputable def slicingCost (G : Set Plane) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ Ω, IsSlicing G Ω ∧ c = slicingEnergy G Ω}

/-- **Open Problem DB984** (Bressan, Chiri, and Marchini `arXiv:2609.36133v1`, Conjecture 5.1):
    For every bounded open set `G ⊂ ℝ²` of unit area (`volume G = 1`) and finite perimeter
    (`μH[1] (frontier G) < ⊤`), its minimum slicing cost satisfies
    `V(G) ≤ (2 / (3 √π)) (1 + log 4)`, and equality holds only if `G` agrees up to a
    Lebesgue-null set with an open disc of radius `1 / √π`. -/
def SlicingDiscMaximalityConjecture : Prop :=
  ∀ G : Set Plane,
    IsOpen G → Bornology.IsBounded G → volume G = 1 → μH[1] (frontier G) < ⊤ →
    slicingCost G ≤ discSlicingCost ∧
    (slicingCost G = discSlicingCost →
      ∃ c : Plane, volume (symmDiff G (Metric.ball c (1 / Real.sqrt Real.pi))) = 0)

/-- Sanity check: the conjectured disc constant `discSlicingCost` is strictly positive and
    finite (`0 < V(D) < ∞`). -/
theorem sanity_discSlicingCost_pos_lt_top :
    0 < discSlicingCost ∧ discSlicingCost < ⊤ := by
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  refine ENNReal.ofReal_pos.mpr ?_
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden : 0 < 3 * Real.sqrt Real.pi := mul_pos (by norm_num) hpi
  have hfac : 0 < 2 / (3 * Real.sqrt Real.pi) := div_pos (by norm_num) hden
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact mul_pos hfac (add_pos (by norm_num) hlog)

end DriveCurated.Batch231.DB984
