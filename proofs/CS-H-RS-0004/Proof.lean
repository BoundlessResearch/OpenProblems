import Boundless.Problems.RS.EpsilonFloor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Boundless.Problems.RS.EpsilonFloor

section Proofs

open Set

private lemma gaussianReal_singleton_zero (μ x : ℝ) :
    gaussianReal μ 1 {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ (measurableSet_singleton x)]
  simp

private lemma gaussianReal_zero_Iic_eq_ofReal_Phi (x : ℝ) :
    gaussianReal 0 1 (Iic x) = ENNReal.ofReal (Φ x) := by
  unfold Φ
  rw [cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma gaussianReal_shift_Iic (Δ : ℝ) :
    gaussianReal Δ 1 (Iic (Δ / 2)) = gaussianReal 0 1 (Iic (-Δ / 2)) := by
  have hmap : (gaussianReal 0 1).map (Δ + ·) = gaussianReal Δ 1 := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [← hmap, Measure.map_apply (measurable_const_add Δ) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

private lemma gaussianReal_zero_Iic_neg (x : ℝ) :
    gaussianReal 0 1 (Iic (-x)) = gaussianReal 0 1 (Ici x) := by
  have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hset : Neg.neg ⁻¹' Iic (-x) = Ici x := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro h <;> linarith
  conv_lhs => rw [← hmap]
  rw [Measure.map_apply measurable_neg measurableSet_Iic, hset]

private lemma gaussianReal_zero_Ici_eq (x : ℝ) :
    gaussianReal 0 1 (Ici x) = 1 - gaussianReal 0 1 (Iic x) := by
  have hdisj : Disjoint (Ioi x) {x} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hunion : Ici x = Ioi x ∪ {x} := by
    ext y
    simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hcompl : Ioi x = (Iic x)ᶜ := by
    ext y; simp
  rw [hunion, measure_union hdisj (measurableSet_singleton x), gaussianReal_singleton_zero,
    add_zero, hcompl, prob_compl_eq_one_sub measurableSet_Iic]

private lemma gaussianReal_shift_Iic_real (Δ : ℝ) :
    (gaussianReal Δ 1).real (Iic (Δ / 2)) = 1 - Φ (Δ / 2) := by
  rw [Measure.real, gaussianReal_shift_Iic, show -Δ / 2 = -(Δ / 2) by ring,
    gaussianReal_zero_Iic_neg, gaussianReal_zero_Ici_eq]
  rw [ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  unfold Φ
  rw [cdf_eq_real, Measure.real]

private lemma gaussianReal_setIntegral_pdf (μ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, gaussianPDFReal μ 1 x = (gaussianReal μ 1).real s := by
  have hnonneg : ∀ x, 0 ≤ gaussianPDFReal μ 1 x := fun x => gaussianPDFReal_nonneg μ 1 x
  have hint : IntegrableOn (gaussianPDFReal μ 1) s volume :=
    (integrable_gaussianPDFReal μ 1).integrableOn
  rw [Measure.real, gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ hs]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)
  have h2 : (∫⁻ x in s, gaussianPDF μ 1 x) = ENNReal.ofReal (∫ x in s, gaussianPDFReal μ 1 x) := by
    simpa [gaussianPDF] using h1.symm
  rw [h2, ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ => hnonneg x)]

private lemma pdf_le_on_Iic {Δ x : ℝ} (hΔ : 0 ≤ Δ) (hx : x ≤ Δ / 2) :
    gaussianPDFReal Δ 1 x ≤ gaussianPDFReal 0 1 x := by
  unfold gaussianPDFReal
  have hcoeff : 0 ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  apply Real.exp_le_exp.mpr
  have hsq : x ^ 2 ≤ (x - Δ) ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 2 * ((1 : ℝ≥0) : ℝ) := by norm_num
  simp only [sub_zero]
  linarith [div_le_div_of_nonneg_right (neg_le_neg hsq) (le_of_lt h2)]

private lemma pdf_le_on_Ici {Δ x : ℝ} (hΔ : 0 ≤ Δ) (hx : Δ / 2 ≤ x) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal Δ 1 x := by
  unfold gaussianPDFReal
  have hcoeff : 0 ≤ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  apply Real.exp_le_exp.mpr
  have hsq : (x - Δ) ^ 2 ≤ x ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 2 * ((1 : ℝ≥0) : ℝ) := by norm_num
  simp only [sub_zero]
  linarith [div_le_div_of_nonneg_right (neg_le_neg hsq) (le_of_lt h2)]

private lemma integral_posPart_sub_pdf {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ x, max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0 = 2 * Φ (Δ / 2) - 1 := by
  have hint0 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hint1 : Integrable (gaussianPDFReal Δ 1) volume := integrable_gaussianPDFReal Δ 1
  have hdiff : Integrable (fun x => gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) volume :=
    hint0.sub hint1
  have hpos : Integrable (fun x => max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0) volume :=
    hdiff.sup (integrable_zero _ _ _)
  rw [← integral_add_compl measurableSet_Iic hpos]
  have h1 : ∫ x in Iic (Δ / 2), max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0 =
      ∫ x in Iic (Δ / 2), (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) := by
    refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
    exact max_eq_left (sub_nonneg.mpr (pdf_le_on_Iic hΔ hx))
  have h2 : ∫ x in (Iic (Δ / 2))ᶜ, max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [mem_compl_iff, mem_Iic, not_le] at hx
    exact max_eq_right (sub_nonpos.mpr (pdf_le_on_Ici hΔ (le_of_lt hx)))
  rw [h1, h2, add_zero, integral_sub hint0.integrableOn hint1.integrableOn]
  rw [gaussianReal_setIntegral_pdf 0 measurableSet_Iic,
    gaussianReal_setIntegral_pdf Δ measurableSet_Iic,
    gaussianReal_shift_Iic_real Δ]
  unfold Φ
  rw [cdf_eq_real]
  ring

private lemma integral_posPart_sub_pdf_symm {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∫ x, max (gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) 0 = 2 * Φ (Δ / 2) - 1 := by
  have hint0 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hint1 : Integrable (gaussianPDFReal Δ 1) volume := integrable_gaussianPDFReal Δ 1
  have hpos01 : Integrable (fun x => max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0) volume :=
    (hint0.sub hint1).sup (integrable_zero _ _ _)
  have hpt : (fun x => max (gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) 0) =
      fun x => max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0 +
        (gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) := by
    funext x
    rcases le_total (gaussianPDFReal 0 1 x) (gaussianPDFReal Δ 1 x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hdiff : Integrable (fun x => gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) volume := hint1.sub hint0
  rw [hpt, integral_add hpos01 hdiff, integral_sub hint1 hint0,
    integral_gaussianPDFReal_eq_one Δ one_ne_zero,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, sub_self, add_zero]
  exact integral_posPart_sub_pdf hΔ

private lemma huber_eq_withDensity {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ : ℝ) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) :
    huber ε (gaussianReal μ 1) (volume.withDensity fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => ENNReal.ofReal ((1 - ε) * gaussianPDFReal μ 1 x + ε * g x)) := by
  unfold huber
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero]
  have hsmul1 : ENNReal.ofReal (1 - ε) • volume.withDensity (gaussianPDF μ 1) =
      volume.withDensity (fun x => ENNReal.ofReal (1 - ε) * gaussianPDF μ 1 x) := by
    rw [← withDensity_smul _ (measurable_gaussianPDF μ 1)]; rfl
  have hsmul2 : ENNReal.ofReal ε • volume.withDensity (fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => ENNReal.ofReal ε * ENNReal.ofReal (g x)) := by
    rw [← withDensity_smul _ hg_meas.ennreal_ofReal]; rfl
  rw [hsmul1, hsmul2, ← withDensity_add_left ((measurable_gaussianPDF μ 1).const_mul _)]
  congr 1
  funext x
  simp only [Pi.add_apply, gaussianPDF]
  have hf : 0 ≤ gaussianPDFReal μ 1 x := gaussianPDFReal_nonneg μ 1 x
  have hg : 0 ≤ g x := hg_nonneg x
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hε0,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) hf) (mul_nonneg hε0 hg)]

private lemma huber_isProbabilityMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (huber ε P Q) := by
  refine ⟨?_⟩
  unfold huber
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hε0]
  norm_num

/-- Complete proof of `Goal` for `CS-H-RS-0004`. -/
theorem goal_true : Goal := by
  intro ε hε0 hε1 Δ hΔ
  constructor
  · rintro ⟨Q₀, Q₁, hQ₀, hQ₁, hmix⟩
    have hA := congrArg (fun M : Measure ℝ => M (Iic (Δ / 2))) hmix
    simp only [huber, add_apply, smul_apply, smul_eq_mul] at hA
    have hQ₁_le : Q₁ (Iic (Δ / 2)) ≤ 1 := prob_le_one
    have hineq : ENNReal.ofReal (1 - ε) * gaussianReal 0 1 (Iic (Δ / 2)) ≤
        ENNReal.ofReal (1 - ε) * gaussianReal Δ 1 (Iic (Δ / 2)) + ENNReal.ofReal ε := by
      calc
        ENNReal.ofReal (1 - ε) * gaussianReal 0 1 (Iic (Δ / 2))
            ≤ ENNReal.ofReal (1 - ε) * gaussianReal 0 1 (Iic (Δ / 2)) +
              ENNReal.ofReal ε * Q₀ (Iic (Δ / 2)) := le_self_add
        _ = ENNReal.ofReal (1 - ε) * gaussianReal Δ 1 (Iic (Δ / 2)) +
              ENNReal.ofReal ε * Q₁ (Iic (Δ / 2)) := hA
        _ ≤ ENNReal.ofReal (1 - ε) * gaussianReal Δ 1 (Iic (Δ / 2)) +
              ENNReal.ofReal ε * 1 := add_le_add le_rfl (mul_le_mul_right hQ₁_le _)
        _ = ENNReal.ofReal (1 - ε) * gaussianReal Δ 1 (Iic (Δ / 2)) + ENNReal.ofReal ε := by
              rw [mul_one]
    have hfin : ENNReal.ofReal (1 - ε) * gaussianReal Δ 1 (Iic (Δ / 2)) + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hfin hineq
    rw [ENNReal.toReal_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (le_of_lt hε0)]
      at hreal
    have hP0 : (gaussianReal 0 1 (Iic (Δ / 2))).toReal = Φ (Δ / 2) := by
      unfold Φ; rw [cdf_eq_real, Measure.real]
    have hP1 : (gaussianReal Δ 1 (Iic (Δ / 2))).toReal = 1 - Φ (Δ / 2) := by
      simpa [Measure.real] using gaussianReal_shift_Iic_real Δ
    rw [hP0, hP1] at hreal
    have hpos : 0 < 2 * (1 - ε) := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith
  · intro hΦ
    set tv : ℝ := 2 * Φ (Δ / 2) - 1
    set t : ℝ := (1 - ε) / ε
    set r : ℝ := 1 - t * tv
    have htv_nonneg : 0 ≤ tv := by
      dsimp only [tv]
      rw [← integral_posPart_sub_pdf hΔ]
      exact integral_nonneg fun x => le_max_right _ _
    have ht_pos : 0 < t := div_pos (by linarith) hε0
    have hr_nonneg : 0 ≤ r := by
      have hpos : 0 < 2 * (1 - ε) := by linarith
      have h1 : Φ (Δ / 2) * (2 * (1 - ε)) ≤ 1 := (le_div_iff₀ hpos).mp hΦ
      have h2 : (1 - ε) * tv ≤ ε := by
        dsimp [tv]; nlinarith
      have h3 : t * tv ≤ 1 := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_le_one hε0]
        exact h2
      dsimp [r]; linarith
    let g₀ : ℝ → ℝ := fun x =>
      t * max (gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) 0 + r * gaussianPDFReal 0 1 x
    let g₁ : ℝ → ℝ := fun x =>
      t * max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0 + r * gaussianPDFReal 0 1 x
    have hg₀_meas : Measurable g₀ :=
      (measurable_const.mul
        (((measurable_gaussianPDFReal Δ 1).sub (measurable_gaussianPDFReal 0 1)).max
          measurable_const)).add
        (measurable_const.mul (measurable_gaussianPDFReal 0 1))
    have hg₁_meas : Measurable g₁ :=
      (measurable_const.mul
        (((measurable_gaussianPDFReal 0 1).sub (measurable_gaussianPDFReal Δ 1)).max
          measurable_const)).add
        (measurable_const.mul (measurable_gaussianPDFReal 0 1))
    have hg₀_nonneg : ∀ x, 0 ≤ g₀ x := fun x =>
      add_nonneg (mul_nonneg (le_of_lt ht_pos) (le_max_right _ _))
        (mul_nonneg hr_nonneg (gaussianPDFReal_nonneg 0 1 x))
    have hg₁_nonneg : ∀ x, 0 ≤ g₁ x := fun x =>
      add_nonneg (mul_nonneg (le_of_lt ht_pos) (le_max_right _ _))
        (mul_nonneg hr_nonneg (gaussianPDFReal_nonneg 0 1 x))
    have hint0 : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
    have hint1 : Integrable (gaussianPDFReal Δ 1) volume := integrable_gaussianPDFReal Δ 1
    have hg₀_int : Integrable g₀ volume :=
      (((hint1.sub hint0).sup (integrable_zero _ _ _)).const_mul t).add (hint0.const_mul r)
    have hg₁_int : Integrable g₁ volume :=
      (((hint0.sub hint1).sup (integrable_zero _ _ _)).const_mul t).add (hint0.const_mul r)
    have hg₀_sum : ∫ x, g₀ x = 1 := by
      dsimp only [g₀]
      have ha1 : Integrable (fun x => t * max (gaussianPDFReal Δ 1 x - gaussianPDFReal 0 1 x) 0) volume :=
        ((hint1.sub hint0).sup (integrable_zero _ _ _)).const_mul t
      have ha2 : Integrable (fun x => r * gaussianPDFReal 0 1 x) volume := hint0.const_mul r
      rw [integral_add ha1 ha2,
        integral_const_mul, integral_const_mul, integral_posPart_sub_pdf_symm hΔ,
        integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      dsimp only [r, tv]
      ring
    have hg₁_sum : ∫ x, g₁ x = 1 := by
      dsimp only [g₁]
      have hb1 : Integrable (fun x => t * max (gaussianPDFReal 0 1 x - gaussianPDFReal Δ 1 x) 0) volume :=
        ((hint0.sub hint1).sup (integrable_zero _ _ _)).const_mul t
      have hb2 : Integrable (fun x => r * gaussianPDFReal 0 1 x) volume := hint0.const_mul r
      rw [integral_add hb1 hb2,
        integral_const_mul, integral_const_mul, integral_posPart_sub_pdf hΔ,
        integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      dsimp only [r, tv]
      ring
    let Q₀ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (g₀ x)
    let Q₁ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (g₁ x)
    have hQ₀_prob : IsProbabilityMeasure Q₀ := by
      refine ⟨?_⟩
      dsimp only [Q₀]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hg₀_int (Filter.Eventually.of_forall hg₀_nonneg),
        hg₀_sum, ENNReal.ofReal_one]
    have hQ₁_prob : IsProbabilityMeasure Q₁ := by
      refine ⟨?_⟩
      dsimp only [Q₁]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hg₁_int (Filter.Eventually.of_forall hg₁_nonneg),
        hg₁_sum, ENNReal.ofReal_one]
    refine ⟨Q₀, Q₁, hQ₀_prob, hQ₁_prob, ?_⟩
    rw [huber_eq_withDensity (le_of_lt hε0) (by linarith) 0 hg₀_meas hg₀_nonneg,
      huber_eq_withDensity (le_of_lt hε0) (by linarith) Δ hg₁_meas hg₁_nonneg]
    refine congrArg (volume.withDensity ·) (funext fun x => congrArg ENNReal.ofReal ?_)
    dsimp only [g₀, g₁, t]
    have hεne : ε ≠ 0 := ne_of_gt hε0
    rcases le_total (gaussianPDFReal 0 1 x) (gaussianPDFReal Δ 1 x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      field_simp [hεne]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      field_simp [hεne]
      ring

end Proofs

theorem BR.solution : Boundless.Problems.RS.EpsilonFloor.Goal := goal_true
