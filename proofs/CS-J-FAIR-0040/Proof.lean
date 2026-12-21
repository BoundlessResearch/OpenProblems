import Boundless.Problems.Fair.BoundedGroupLoss
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Boundless.Problems.Fair.BoundedGroupLoss

open MeasureTheory
open scoped ENNReal

section Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Any function on `X × ℝ` measurable w.r.t. `comap Prod.fst` depends only on the first
coordinate: `g (x, y) = g (x, 0)`. -/
private lemma eq_fst_zero_of_measurable_comap {g : X × ℝ → ℝ}
    (hg : Measurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] g) (p : X × ℝ) :
    g p = g (p.1, 0) := by
  have hmeas : MeasurableSet[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›]
      (g ⁻¹' {g (p.1, 0)}) := hg (MeasurableSet.singleton _)
  rcases hmeas with ⟨s, _, hs⟩
  have h0 : (p.1, (0 : ℝ)) ∈ Prod.fst ⁻¹' s := by
    rw [hs]; exact Set.mem_singleton _
  have hp : p ∈ Prod.fst ⁻¹' s := h0
  rw [hs] at hp
  exact hp

/-- The slice `x ↦ g (x, 0)` of a `comap Prod.fst`-measurable function is measurable on `X`. -/
private lemma measurable_slice_of_measurable_comap {g : X × ℝ → ℝ}
    (hg : Measurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] g) :
    Measurable (fun x : X => g (x, 0)) := by
  have hsec : @Measurable X (X × ℝ) ‹MeasurableSpace X›
      (MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›) (fun x => (x, (0 : ℝ))) := by
    intro t ht
    rcases ht with ⟨s, hs, rfl⟩
    exact hs
  exact hg.comp hsec

/-- The canonical Bayes-optimal regressor `f* a x = E[Y | X](x, 0)`. -/
private noncomputable def optReg (P : Population X) : Bool → X → ℝ :=
  fun a x => (P.μ a)[fun q : X × ℝ => q.2 | MeasurableSpace.comap Prod.fst ‹_›] (x, 0)

private lemma optReg_mem (P : Population X) : optReg P ∈ (Regressors : Set (Bool → X → ℝ)) := by
  intro a
  exact measurable_slice_of_measurable_comap stronglyMeasurable_condExp.measurable

private lemma optReg_eq_condExp (P : Population X) (a : Bool) (p : X × ℝ) :
    optReg P a p.1 =
    (P.μ a)[fun q : X × ℝ => q.2 | MeasurableSpace.comap Prod.fst ‹_›] p :=
  (eq_fst_zero_of_measurable_comap stronglyMeasurable_condExp.measurable p).symm

private lemma groupRisk_optReg (P : Population X) (a : Bool) :
    groupRisk P (optReg P) a = residualVar P a := by
  unfold groupRisk residualVar
  congr 1
  ext p
  rw [optReg_eq_condExp]

/-- `L^2` orthogonality of conditional expectation: every measurable regressor has group risk at
least the residual variance `residualVar P a`. -/
private lemma residualVar_le_groupRisk (P : Population X) {f : Bool → X → ℝ}
    (hf : f ∈ (Regressors : Set (Bool → X → ℝ))) (a : Bool) :
    residualVar P a ≤ groupRisk P f a := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  by_cases htop : groupRisk P f a = ⊤
  · rw [htop]; exact le_top
  · have hmX : MeasurableSpace.comap (Prod.fst : X × ℝ → X) ‹MeasurableSpace X› ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
    let Y : X × ℝ → ℝ := fun p => p.2
    let m : X × ℝ → ℝ := (P.μ a)[Y | MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›]
    let g : X × ℝ → ℝ := fun p => f a p.1
    have hg_meas_mX : Measurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] g := by
      intro s hs
      exact ⟨f a ⁻¹' s, hf a hs, rfl⟩
    have hg_smeas_mX : StronglyMeasurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] g := hg_meas_mX.stronglyMeasurable
    have hg_meas : Measurable g := (hf a).comp measurable_fst
    have hY_lp : MemLp Y 2 (P.μ a) := P.sq a
    have hYm_lp : MemLp m 2 (P.μ a) := hY_lp.condExp one_le_two
    have hdiff_lp : MemLp (fun p => Y p - g p) 2 (P.μ a) := by
      refine (memLp_two_iff_integrable_sq (measurable_snd.sub hg_meas).aestronglyMeasurable).mpr ?_
      refine ⟨((measurable_snd.sub hg_meas).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
      exact lt_top_iff_ne_top.mpr htop
    have hg_lp : MemLp g 2 (P.μ a) := by
      have heq : g = fun p => Y p - (Y p - g p) := by ext p; ring
      rw [heq]
      exact hY_lp.sub hdiff_lp
    have hu_lp : MemLp (fun p => Y p - m p) 2 (P.μ a) := hY_lp.sub hYm_lp
    have hv_lp : MemLp (fun p => m p - g p) 2 (P.μ a) := hYm_lp.sub hg_lp
    have hv_smeas_mX : StronglyMeasurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] (fun p => m p - g p) :=
      stronglyMeasurable_condExp.sub hg_smeas_mX
    have hu_sq_int : Integrable (fun p => (Y p - m p) ^ 2) (P.μ a) := hu_lp.integrable_sq
    have hv_sq_int : Integrable (fun p => (m p - g p) ^ 2) (P.μ a) := hv_lp.integrable_sq
    have huv_int : Integrable (fun p => (Y p - m p) * (m p - g p)) (P.μ a) :=
      hu_lp.integrable_mul hv_lp
    have hdiff_sq_int : Integrable (fun p => (Y p - g p) ^ 2) (P.μ a) := hdiff_lp.integrable_sq
    have horth : ∫ p, (Y p - m p) * (m p - g p) ∂(P.μ a) = 0 := by
      have hvy_int : Integrable (fun p => (m p - g p) * Y p) (P.μ a) := hv_lp.integrable_mul hY_lp
      have hvm_int : Integrable (fun p => (m p - g p) * m p) (P.μ a) := hv_lp.integrable_mul hYm_lp
      have h1 : ∫ p, (m p - g p) * m p ∂(P.μ a) = ∫ p, (m p - g p) * Y p ∂(P.μ a) := by
        have hce := condExp_mul_of_stronglyMeasurable_left hv_smeas_mX hvy_int (hY_lp.integrable one_le_two)
        calc ∫ p, (m p - g p) * m p ∂(P.μ a)
            = ∫ p, (P.μ a)[fun q => (m q - g q) * Y q | MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›] p ∂(P.μ a) :=
              (integral_congr_ae hce).symm
          _ = ∫ p, (m p - g p) * Y p ∂(P.μ a) := integral_condExp hmX
      have hsub : ∫ p, (Y p - m p) * (m p - g p) ∂(P.μ a) =
          (∫ p, (m p - g p) * Y p ∂(P.μ a)) - ∫ p, (m p - g p) * m p ∂(P.μ a) := by
        rw [← integral_sub hvy_int hvm_int]
        apply integral_congr_ae
        filter_upwards with p
        ring
      rw [hsub, h1, sub_self]
    have hdecomp : ∫ p, (Y p - g p) ^ 2 ∂(P.μ a) =
        (∫ p, (Y p - m p) ^ 2 ∂(P.μ a)) + ∫ p, (m p - g p) ^ 2 ∂(P.μ a) := by
      have hpt : (fun p => (Y p - g p) ^ 2) =
          fun p => ((Y p - m p) ^ 2 + (m p - g p) ^ 2) + 2 * ((Y p - m p) * (m p - g p)) := by
        ext p; ring
      have hadd_int : Integrable (fun p => (Y p - m p) ^ 2 + (m p - g p) ^ 2) (P.μ a) :=
        hu_sq_int.add hv_sq_int
      rw [hpt, integral_add hadd_int (huv_int.const_mul 2),
        integral_add hu_sq_int hv_sq_int, integral_const_mul, horth, mul_zero, add_zero]
    have hv_nonneg : 0 ≤ ∫ p, (m p - g p) ^ 2 ∂(P.μ a) :=
      integral_nonneg fun p => sq_nonneg _
    have hint_le : ∫ p, (Y p - m p) ^ 2 ∂(P.μ a) ≤ ∫ p, (Y p - g p) ^ 2 ∂(P.μ a) := by
      linarith
    have hres_eq : residualVar P a = ENNReal.ofReal (∫ p, (Y p - m p) ^ 2 ∂(P.μ a)) := by
      unfold residualVar
      exact (ofReal_integral_eq_lintegral_ofReal hu_sq_int (Filter.Eventually.of_forall fun p => sq_nonneg _)).symm
    have hgrp_eq : groupRisk P f a = ENNReal.ofReal (∫ p, (Y p - g p) ^ 2 ∂(P.μ a)) := by
      unfold groupRisk
      exact (ofReal_integral_eq_lintegral_ofReal hdiff_sq_int (Filter.Eventually.of_forall fun p => sq_nonneg _)).symm
    rw [hres_eq, hgrp_eq]
    exact ENNReal.ofReal_le_ofReal hint_le

private lemma totalRisk_optReg_le (P : Population X) {f : Bool → X → ℝ}
    (hf : f ∈ (Regressors : Set (Bool → X → ℝ))) :
    totalRisk P (optReg P) ≤ totalRisk P f := by
  unfold totalRisk
  apply Finset.sum_le_sum
  intro a _
  rw [groupRisk_optReg]
  gcongr; exact residualVar_le_groupRisk P hf a

/-- Complete proof of `Goal`: bounded group loss under squared loss is feasible iff
`∀ a, residualVar P a ≤ β a`, and in that case the constrained and unconstrained infima coincide
(both attained by the group-wise conditional mean `optReg P`). -/
theorem goal_true : Goal := by
  intro X _ P β
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨f, hf, hβ⟩ a
      exact le_trans (residualVar_le_groupRisk P hf a) (hβ a)
    · intro hβ
      refine ⟨optReg P, optReg_mem P, fun a => ?_⟩
      rw [groupRisk_optReg]
      exact hβ a
  · intro hβ
    have hopt_feas : optReg P ∈ {f | f ∈ (Regressors : Set (Bool → X → ℝ)) ∧ ∀ a, groupRisk P f a ≤ β a} :=
      ⟨optReg_mem P, fun a => by rw [groupRisk_optReg]; exact hβ a⟩
    apply le_antisymm
    · refine le_iInf₂ fun f hf => ?_
      exact le_trans (iInf₂_le (optReg P) hopt_feas) (totalRisk_optReg_le P hf)
    · refine le_iInf₂ fun f hf => ?_
      exact iInf₂_le f hf.1

end Proofs

end Boundless.Problems.Fair.BoundedGroupLoss

theorem BR.solution : Boundless.Problems.Fair.BoundedGroupLoss.Goal :=
  Boundless.Problems.Fair.BoundedGroupLoss.goal_true
