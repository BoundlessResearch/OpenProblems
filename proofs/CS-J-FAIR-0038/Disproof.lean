import Boundless.Problems.Fair.CalibrationBeyondClassification

namespace Boundless.Problems.Fair.CalibrationBeyondClassification

open MeasureTheory
open scoped ENNReal

/-! Counterexample Disproof of `Goal` (`¬ Goal`) -/

private noncomputable def ceMu : Bool → Measure (Unit × ℝ)
  | false => Measure.dirac ((), (0 : ℝ))
  | true => (1 / 2 : ℝ≥0∞) • Measure.dirac ((), (0 : ℝ)) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac ((), (1 : ℝ))

private lemma ceMu_prob : ∀ a : Bool, IsProbabilityMeasure (ceMu a) := by
  intro a
  cases a with
  | false =>
    unfold ceMu
    infer_instance
  | true =>
    constructor
    simp only [ceMu, add_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1

private lemma ceMu_bdd : ∀ a : Bool, ∀ᵐ q ∂(ceMu a), q.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro a
  cases a with
  | false =>
    simp [ceMu]
  | true =>
    rw [ceMu, ae_add_measure_iff]
    constructor
    · rw [ae_iff, smul_apply, smul_eq_mul]
      have h0 : Measure.dirac ((), (0 : ℝ)) {q : Unit × ℝ | ¬ q.2 ∈ Set.Icc (0 : ℝ) 1} = 0 := by
        rw [← ae_iff]; simp
      rw [h0, mul_zero]
    · rw [ae_iff, smul_apply, smul_eq_mul]
      have h1 : Measure.dirac ((), (1 : ℝ)) {q : Unit × ℝ | ¬ q.2 ∈ Set.Icc (0 : ℝ) 1} = 0 := by
        rw [← ae_iff]; simp
      rw [h1, mul_zero]

private noncomputable def cePop : Population Unit where
  μ := ceMu
  prob := ceMu_prob
  bdd := ceMu_bdd
  π := fun _ => (1 / 2 : ℝ≥0∞)
  π_sum := ENNReal.add_halves 1

private lemma ce_calibrated_false_zero {g : Bool → Unit → ℝ}
    (hg : g ∈ (Regressors : Set (Bool → Unit → ℝ))) (hcal : Calibrated cePop g) :
    g false () = 0 := by
  have : IsProbabilityMeasure (cePop.μ false) := cePop.prob false
  have hm : MeasurableSpace.comap (fun q : Unit × ℝ => g false q.1) inferInstance ≤
      (inferInstance : MeasurableSpace (Unit × ℝ)) :=
    ((hg false).1.comp measurable_fst).comap_le
  have hint : ∫ q, (cePop.μ false)[fun r : Unit × ℝ => r.2 |
        MeasurableSpace.comap (fun r : Unit × ℝ => g false r.1) inferInstance] q ∂(cePop.μ false) =
      ∫ q, g false q.1 ∂(cePop.μ false) :=
    integral_congr_ae (hcal false)
  rw [integral_condExp hm] at hint
  simp only [cePop, ceMu, integral_dirac] at hint
  exact hint.symm

private lemma ce_groupErr_false_zero {g : Bool → Unit → ℝ} (h0 : g false () = 0) :
    groupErr cePop g false = 0 := by
  unfold groupErr
  simp [cePop, ceMu, h0]

private lemma ce_groupErr_true_ne_zero (g : Bool → Unit → ℝ) :
    groupErr cePop g true ≠ 0 := by
  unfold groupErr
  simp only [cePop, ceMu, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]
  intro h0
  have h1 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((0 - g true ()) ^ 2) = 0 := (add_eq_zero.mp h0).1
  have h2 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - g true ()) ^ 2) = 0 := (add_eq_zero.mp h0).2
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hsq0 : (0 - g true ()) ^ 2 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hhalf)
  have hsq1 : (1 - g true ()) ^ 2 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hhalf)
  nlinarith

private lemma ce_residualVar_lt_top (a : Bool) : residualVar cePop a < ⊤ := by
  unfold residualVar
  cases a with
  | false =>
    simp only [cePop, ceMu, lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  | true =>
    simp only [cePop, ceMu, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    have hhalf : (1 / 2 : ℝ≥0∞) < ⊤ := by norm_num
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hhalf ENNReal.ofReal_lt_top,
       ENNReal.mul_lt_top hhalf ENNReal.ofReal_lt_top⟩

private lemma ce_unconstrained_lt_top :
    (⨅ g ∈ (Regressors : Set (Bool → Unit → ℝ)), totalRisk cePop g) < ⊤ := by
  let g0 : Bool → Unit → ℝ := fun _ _ => 0
  have hg0 : g0 ∈ (Regressors : Set (Bool → Unit → ℝ)) := by
    intro a
    exact ⟨measurable_const, fun _ => by norm_num⟩
  refine lt_of_le_of_lt (biInf_le (fun g => totalRisk cePop g) hg0) ?_
  unfold totalRisk groupErr
  rw [Fintype.sum_bool]
  simp only [cePop, ceMu, g0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, lintegral_dirac, mul_zero, add_zero, lintegral_add_measure,
    lintegral_smul_measure, smul_eq_mul, one_pow, ENNReal.ofReal_one, mul_one, zero_add]
  have hhalf : (1 / 2 : ℝ≥0∞) < ⊤ := by norm_num
  exact ENNReal.mul_lt_top hhalf hhalf

theorem goal_false : ¬ Goal := by
  intro hGoal
  have hpart2 := (hGoal Unit cePop).2
  have hemp : {g | g ∈ (Regressors : Set (Bool → Unit → ℝ)) ∧ Calibrated cePop g ∧
      AccParity cePop g} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hg hcal hpar
    have h0 := ce_groupErr_false_zero (ce_calibrated_false_zero hg hcal)
    exact ce_groupErr_true_ne_zero g (hpar.symm.trans h0)
  rw [hemp, iInf_emptyset] at hpart2
  have hlhs : (⊤ : ℝ≥0∞) - (⨅ g ∈ (Regressors : Set (Bool → Unit → ℝ)), totalRisk cePop g) = ⊤ :=
    ENNReal.top_sub ce_unconstrained_lt_top.ne
  rw [hlhs] at hpart2
  have hmax_lt : max (residualVar cePop false) (residualVar cePop true) < ⊤ :=
    max_lt (ce_residualVar_lt_top false) (ce_residualVar_lt_top true)
  have hrhs_lt : max (residualVar cePop false) (residualVar cePop true) -
      ∑ a : Bool, cePop.π a * residualVar cePop a < ⊤ :=
    lt_of_le_of_lt tsub_le_self hmax_lt
  rw [← hpart2] at hrhs_lt
  exact lt_irrefl ⊤ hrhs_lt

end Boundless.Problems.Fair.CalibrationBeyondClassification

theorem BR.solution : ¬ (Boundless.Problems.Fair.CalibrationBeyondClassification.Goal) :=
  Boundless.Problems.Fair.CalibrationBeyondClassification.goal_false
