import Boundless.Problems.Curated.ShuffledAblqDominatingPair
import Mathlib

namespace Boundless.Problems.Curated.ShuffledAblqDominatingPair

open MeasureTheory

section Disproof

/-- 1D unit-variance Gaussian density `N(μ, 1)`. -/
private noncomputable def φ (μ x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((x - μ) ^ 2) / 2)

private lemma φ_pos (μ x : ℝ) : 0 < φ μ x := by
  unfold φ
  have hpi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

private lemma φ_nonneg (μ x : ℝ) : 0 ≤ φ μ x := (φ_pos μ x).le

private lemma φ_neg (μ x : ℝ) : φ μ (-x) = φ (-μ) x := by
  unfold φ; congr 2; ring

private lemma φ_measurable (μ : ℝ) : Measurable (φ μ) := by
  unfold φ
  fun_prop

private lemma φ_integrable (μ : ℝ) : Integrable (φ μ) volume := by
  have h0 : Integrable (ProbabilityTheory.gaussianPDFReal μ 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal μ 1
  refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
  unfold ProbabilityTheory.gaussianPDFReal φ
  simp only [NNReal.coe_one, mul_one, one_div]

private lemma φ_lt_of_gt {μ₁ μ₂ x : ℝ} (hμ : μ₁ < μ₂) (hx : (μ₁ + μ₂) / 2 < x) :
    φ μ₁ x < φ μ₂ x := by
  unfold φ
  have hc : 0 < 1 / Real.sqrt (2 * Real.pi) := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc
  nlinarith

private lemma φ_le_of_ge {μ₁ μ₂ x : ℝ} (hμ : μ₁ ≤ μ₂) (hx : (μ₁ + μ₂) / 2 ≤ x) :
    φ μ₁ x ≤ φ μ₂ x := by
  unfold φ
  have hc : 0 ≤ 1 / Real.sqrt (2 * Real.pi) :=
    (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  nlinarith

private lemma φ_ratio (μ₁ μ₂ x : ℝ) :
    φ μ₁ x / φ μ₂ x = Real.exp ((μ₁ - μ₂) * (2 * x - (μ₁ + μ₂)) / 2) := by
  unfold φ
  have hc : (1 / Real.sqrt (2 * Real.pi)) ≠ 0 :=
    (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1; ring

/-- Convex supermodularity of `x ↦ max 0 x`. -/
private lemma max_zero_supermod {g₁ g₂ h₁ h₂ : ℝ} (hg : g₁ ≤ g₂) (hh : h₁ ≤ h₂) :
    max 0 (g₁ + h₂) + max 0 (g₂ + h₁) ≤ max 0 (g₁ + h₁) + max 0 (g₂ + h₂) := by
  rcases le_total 0 (g₁ + h₂) with h1 | h1 <;>
  rcases le_total 0 (g₂ + h₁) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
    linarith [le_max_right 0 (g₁ + h₁), le_max_right 0 (g₂ + h₂)]
  · rw [max_eq_right h1, max_eq_left h2]
    linarith [le_max_left 0 (g₁ + h₁), le_max_right 0 (g₂ + h₂)]
  · rw [max_eq_left h1, max_eq_right h2]
    linarith [le_max_left 0 (g₁ + h₁), le_max_right 0 (g₂ + h₂)]
  · rw [max_eq_left h1, max_eq_left h2]
    linarith [le_max_left 0 (g₁ + h₁), le_max_left 0 (g₂ + h₂)]

/-- Strict convex supermodularity of `x ↦ max 0 x`. -/
private lemma max_zero_supermod_strict {g₁ g₂ h₁ h₂ : ℝ}
    (hg : g₁ < g₂) (h11 : g₁ + h₁ < 0) (h12 : 0 < g₁ + h₂) :
    max 0 (g₁ + h₂) + max 0 (g₂ + h₁) < max 0 (g₁ + h₁) + max 0 (g₂ + h₂) := by
  have h22 : 0 < g₂ + h₂ := by linarith
  rw [max_eq_right h12.le, max_eq_left h11.le, max_eq_right h22.le]
  rcases le_total 0 (g₂ + h₁) with h21 | h21
  · rw [max_eq_right h21]; linarith
  · rw [max_eq_left h21]; linarith

/-- Shifted densities on `ℝ × ℝ` for the `T = 2, b = 1, d = 1, σ = 1` counterexample. -/
private noncomputable def pAdapt (y : ℝ × ℝ) : ℝ :=
  (1 / 2) * (φ (-1) y.1 * φ (if y.1 < 1 / 2 then 1 else -1) y.2 + φ 1 y.1 * φ (-1) y.2)

private noncomputable def pRef (y : ℝ × ℝ) : ℝ :=
  (1 / 2) * (φ (-1) y.1 * φ 1 y.2 + φ 1 y.1 * φ (-1) y.2)

private noncomputable def qRef (y : ℝ × ℝ) : ℝ :=
  (1 / 2) * (φ (-1) y.1 * φ 0 y.2 + φ 0 y.1 * φ (-1) y.2)

private lemma pAdapt_nonneg (y : ℝ × ℝ) : 0 ≤ pAdapt y := by
  unfold pAdapt
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _))
                (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _)))

private lemma pRef_nonneg (y : ℝ × ℝ) : 0 ≤ pRef y := by
  unfold pRef
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _))
                (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _)))

private lemma qRef_nonneg (y : ℝ × ℝ) : 0 ≤ qRef y := by
  unfold qRef
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _))
                (mul_nonneg (φ_nonneg _ _) (φ_nonneg _ _)))

private lemma pAdapt_measurable : Measurable pAdapt := by
  unfold pAdapt
  have h1 : Measurable (fun y : ℝ × ℝ => φ (if y.1 < 1 / 2 then 1 else -1) y.2) := by
    have hEq : (fun y : ℝ × ℝ => φ (if y.1 < 1 / 2 then 1 else -1) y.2) =
        fun y => if y.1 < 1 / 2 then φ 1 y.2 else φ (-1) y.2 := by
      ext y; split_ifs <;> rfl
    rw [hEq]
    refine Measurable.ite ?_ ((φ_measurable 1).comp measurable_snd)
      ((φ_measurable (-1)).comp measurable_snd)
    exact measurableSet_lt measurable_fst measurable_const
  exact (((((φ_measurable (-1)).comp measurable_fst).mul h1).add
    (((φ_measurable 1).comp measurable_fst).mul ((φ_measurable (-1)).comp measurable_snd))).const_mul _)

private lemma pRef_measurable : Measurable pRef := by
  unfold pRef
  exact (((((φ_measurable (-1)).comp measurable_fst).mul ((φ_measurable 1).comp measurable_snd)).add
    (((φ_measurable 1).comp measurable_fst).mul ((φ_measurable (-1)).comp measurable_snd))).const_mul _)

private lemma qRef_measurable : Measurable qRef := by
  unfold qRef
  exact (((((φ_measurable (-1)).comp measurable_fst).mul ((φ_measurable 0).comp measurable_snd)).add
    (((φ_measurable 0).comp measurable_fst).mul ((φ_measurable (-1)).comp measurable_snd))).const_mul _)

private lemma integrable_prod_φ (μ₁ μ₂ : ℝ) :
    Integrable (fun y : ℝ × ℝ => φ μ₁ y.1 * φ μ₂ y.2) volume :=
  (φ_integrable μ₁).mul_prod (φ_integrable μ₂)

private lemma pAdapt_integrable : Integrable pAdapt volume := by
  have hbound : ∀ y : ℝ × ℝ,
      ‖pAdapt y‖ ≤ (1 / 2) * (φ (-1) y.1 * (φ 1 y.2 + φ (-1) y.2) + φ 1 y.1 * φ (-1) y.2) := by
    intro y
    rw [Real.norm_of_nonneg (pAdapt_nonneg y)]
    unfold pAdapt
    split_ifs
    · have := φ_nonneg (-1) y.2
      have := φ_nonneg (-1) y.1
      nlinarith
    · have := φ_nonneg 1 y.2
      have := φ_nonneg (-1) y.1
      nlinarith
  have hint : Integrable (fun y : ℝ × ℝ =>
      (1 / 2) * (φ (-1) y.1 * (φ 1 y.2 + φ (-1) y.2) + φ 1 y.1 * φ (-1) y.2)) volume := by
    have hEq : (fun y : ℝ × ℝ =>
        (1 / 2) * (φ (-1) y.1 * (φ 1 y.2 + φ (-1) y.2) + φ 1 y.1 * φ (-1) y.2)) =
        fun y => (1 / 2) * ((φ (-1) y.1 * φ 1 y.2 + φ (-1) y.1 * φ (-1) y.2) +
          φ 1 y.1 * φ (-1) y.2) := by
      ext y; ring
    rw [hEq]
    exact (((integrable_prod_φ (-1) 1).add (integrable_prod_φ (-1) (-1))).add
      (integrable_prod_φ 1 (-1))).const_mul _
  exact hint.mono' pAdapt_measurable.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

private lemma pRef_integrable : Integrable pRef volume := by
  unfold pRef
  exact ((integrable_prod_φ (-1) 1).add (integrable_prod_φ 1 (-1))).const_mul _

private lemma qRef_integrable : Integrable qRef volume := by
  unfold qRef
  exact ((integrable_prod_φ (-1) 0).add (integrable_prod_φ 0 (-1))).const_mul _

private lemma max_sub_integrable {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun y => max 0 (f y - g y)) volume :=
  (integrable_zero _ _ _).sup (hf.sub hg)

/-- Fold a 1D integral over `ℝ` onto `(0, ∞)` by pairing `x` and `-x`. -/
private lemma integral_fold_pos {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = ∫ x in Set.Ioi (0 : ℝ), (f x + f (-x)) := by
  have hsplit : ∫ x : ℝ, f x = (∫ x in Set.Iic (0 : ℝ), f x) + ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
    have h1 : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Iio (0 : ℝ), f x :=
      setIntegral_congr_set Iio_ae_eq_Iic.symm
    rw [h1]
    have h2 : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_neg) f (Set.Iio (0 : ℝ))
    rw [h2] at h3
    exact h3.symm
  rw [hsplit, hneg, add_comm, ← integral_add hf.integrableOn]
  exact (hf.comp_neg).integrableOn

/-- Pointwise comparison of 1D slices for all `y₀ : ℝ`. -/
private lemma slice_le (y₀ : ℝ) :
    ∫ y₁ : ℝ, max 0 (pRef (y₀, y₁) - qRef (y₀, y₁)) ≤
      ∫ y₁ : ℝ, max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁)) := by
  by_cases hlt : y₀ < 1 / 2
  · refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y₁ => ?_))
    simp only [pAdapt, pRef, hlt, ↓reduceIte]
  · push Not at hlt
    have hf_ref : Integrable (fun y₁ => max 0 (pRef (y₀, y₁) - qRef (y₀, y₁))) volume := by
      refine (integrable_zero _ _ _).sup ?_
      have h1 : Integrable (fun y₁ => pRef (y₀, y₁)) volume := by
        unfold pRef
        exact (((φ_integrable 1).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 1 y₀))).const_mul (1 / 2)
      have h2 : Integrable (fun y₁ => qRef (y₀, y₁)) volume := by
        unfold qRef
        exact (((φ_integrable 0).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 0 y₀))).const_mul (1 / 2)
      exact h1.sub h2
    have hf_ad : Integrable (fun y₁ => max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁))) volume := by
      refine (integrable_zero _ _ _).sup ?_
      have h1 : Integrable (fun y₁ => pAdapt (y₀, y₁)) volume := by
        unfold pAdapt
        simp only [not_lt.mpr hlt, ↓reduceIte]
        exact (((φ_integrable (-1)).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 1 y₀))).const_mul (1 / 2)
      have h2 : Integrable (fun y₁ => qRef (y₀, y₁)) volume := by
        unfold qRef
        exact (((φ_integrable 0).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 0 y₀))).const_mul (1 / 2)
      exact h1.sub h2
    rw [integral_fold_pos hf_ref, integral_fold_pos hf_ad]
    refine setIntegral_mono_on (hf_ref.integrableOn.add hf_ref.comp_neg.integrableOn)
      (hf_ad.integrableOn.add hf_ad.comp_neg.integrableOn) measurableSet_Ioi ?_
    intro y₁ hy₁
    have hy₁pos : 0 < y₁ := hy₁
    let a := (1 / 2 : ℝ) * φ (-1) y₀
    let c₀ := (1 / 2 : ℝ) * (φ 1 y₀ - φ 0 y₀)
    have ha : 0 < a := mul_pos (by norm_num) (φ_pos _ _)
    have hc₀ : 0 ≤ c₀ := mul_nonneg (by norm_num)
      (sub_nonneg.mpr (φ_le_of_ge (by norm_num) (by linarith)))
    let g₁ := c₀ * φ (-1) y₁
    let g₂ := c₀ * φ 1 y₁
    let h₁ := a * (φ (-1) y₁ - φ 0 y₁)
    let h₂ := a * (φ 1 y₁ - φ 0 y₁)
    have hφ_le : φ (-1) y₁ ≤ φ 1 y₁ := φ_le_of_ge (by norm_num) (by linarith)
    have hg : g₁ ≤ g₂ := mul_le_mul_of_nonneg_left hφ_le hc₀
    have hh : h₁ ≤ h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hφ_le _) ha.le
    have hEq_ref1 : pRef (y₀, y₁) - qRef (y₀, y₁) = g₁ + h₂ := by
      simp only [pRef, qRef, g₁, h₂, a, c₀]; ring
    have hEq_ref2 : pRef (y₀, -y₁) - qRef (y₀, -y₁) = g₂ + h₁ := by
      simp only [pRef, qRef, g₂, h₁, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    have hEq_ad1 : pAdapt (y₀, y₁) - qRef (y₀, y₁) = g₁ + h₁ := by
      simp only [pAdapt, qRef, not_lt.mpr hlt, ↓reduceIte, g₁, h₁, a, c₀]; ring
    have hEq_ad2 : pAdapt (y₀, -y₁) - qRef (y₀, -y₁) = g₂ + h₂ := by
      simp only [pAdapt, qRef, not_lt.mpr hlt, ↓reduceIte, g₂, h₂, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    rw [hEq_ref1, hEq_ref2, hEq_ad1, hEq_ad2]
    exact max_zero_supermod hg hh

/-- Strict slice inequality for `y₀ ∈ (1, 2)`. -/
private lemma slice_lt {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo (1 : ℝ) 2) :
    ∫ y₁ : ℝ, max 0 (pRef (y₀, y₁) - qRef (y₀, y₁)) <
      ∫ y₁ : ℝ, max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁)) := by
  have hge : 1 / 2 ≤ y₀ := by linarith [hy₀.1]
  have hf_ref : Integrable (fun y₁ => max 0 (pRef (y₀, y₁) - qRef (y₀, y₁))) volume := by
    refine (integrable_zero _ _ _).sup ?_
    have h1 : Integrable (fun y₁ => pRef (y₀, y₁)) volume := by
      unfold pRef
      exact (((φ_integrable 1).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 1 y₀))).const_mul (1 / 2)
    have h2 : Integrable (fun y₁ => qRef (y₀, y₁)) volume := by
      unfold qRef
      exact (((φ_integrable 0).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 0 y₀))).const_mul (1 / 2)
    exact h1.sub h2
  have hf_ad : Integrable (fun y₁ => max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁))) volume := by
    refine (integrable_zero _ _ _).sup ?_
    have h1 : Integrable (fun y₁ => pAdapt (y₀, y₁)) volume := by
      unfold pAdapt
      simp only [not_lt.mpr hge, ↓reduceIte]
      exact (((φ_integrable (-1)).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 1 y₀))).const_mul (1 / 2)
    have h2 : Integrable (fun y₁ => qRef (y₀, y₁)) volume := by
      unfold qRef
      exact (((φ_integrable 0).const_mul (φ (-1) y₀)).add ((φ_integrable (-1)).const_mul (φ 0 y₀))).const_mul (1 / 2)
    exact h1.sub h2
  rw [integral_fold_pos hf_ref, integral_fold_pos hf_ad]
  let F_ref : ℝ → ℝ := fun y₁ =>
    max 0 (pRef (y₀, y₁) - qRef (y₀, y₁)) + max 0 (pRef (y₀, -y₁) - qRef (y₀, -y₁))
  let F_ad : ℝ → ℝ := fun y₁ =>
    max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁)) + max 0 (pAdapt (y₀, -y₁) - qRef (y₀, -y₁))
  have hI_ref : IntegrableOn F_ref (Set.Ioi 0) volume :=
    hf_ref.integrableOn.add hf_ref.comp_neg.integrableOn
  have hI_ad : IntegrableOn F_ad (Set.Ioi 0) volume :=
    hf_ad.integrableOn.add hf_ad.comp_neg.integrableOn
  suffices hpos : 0 < ∫ y₁ in Set.Ioi (0 : ℝ), (F_ad y₁ - F_ref y₁) by
    rw [integral_sub hI_ad hI_ref] at hpos
    linarith
  have hnonneg : ∀ y₁ ∈ Set.Ioi (0 : ℝ), 0 ≤ F_ad y₁ - F_ref y₁ := by
    intro y₁ hy₁
    let a := (1 / 2 : ℝ) * φ (-1) y₀
    let c₀ := (1 / 2 : ℝ) * (φ 1 y₀ - φ 0 y₀)
    have ha : 0 < a := mul_pos (by norm_num) (φ_pos _ _)
    have hc₀ : 0 ≤ c₀ := mul_nonneg (by norm_num)
      (sub_nonneg.mpr (φ_le_of_ge (by norm_num) (by linarith [hy₀.1])))
    have hφ_le : φ (-1) y₁ ≤ φ 1 y₁ := φ_le_of_ge (by norm_num) (by linarith [hy₁.out])
    have h1 : pRef (y₀, y₁) - qRef (y₀, y₁) = c₀ * φ (-1) y₁ + a * (φ 1 y₁ - φ 0 y₁) := by
      simp only [pRef, qRef, a, c₀]; ring
    have h2 : pRef (y₀, -y₁) - qRef (y₀, -y₁) = c₀ * φ 1 y₁ + a * (φ (-1) y₁ - φ 0 y₁) := by
      simp only [pRef, qRef, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    have h3 : pAdapt (y₀, y₁) - qRef (y₀, y₁) = c₀ * φ (-1) y₁ + a * (φ (-1) y₁ - φ 0 y₁) := by
      simp only [pAdapt, qRef, not_lt.mpr hge, ↓reduceIte, a, c₀]; ring
    have h4 : pAdapt (y₀, -y₁) - qRef (y₀, -y₁) = c₀ * φ 1 y₁ + a * (φ 1 y₁ - φ 0 y₁) := by
      simp only [pAdapt, qRef, not_lt.mpr hge, ↓reduceIte, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    simp only [F_ad, F_ref, h1, h2, h3, h4]
    exact sub_nonneg.mpr (max_zero_supermod
      (mul_le_mul_of_nonneg_left hφ_le hc₀)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hφ_le _) ha.le))
  have hstrict : ∀ y₁ ∈ Set.Ioo (4 : ℝ) 5, 0 < F_ad y₁ - F_ref y₁ := by
    intro y₁ hy₁
    let a := (1 / 2 : ℝ) * φ (-1) y₀
    let c₀ := (1 / 2 : ℝ) * (φ 1 y₀ - φ 0 y₀)
    have ha : 0 < a := mul_pos (by norm_num) (φ_pos _ _)
    have hc₀ : 0 < c₀ := mul_pos (by norm_num)
      (sub_pos.mpr (φ_lt_of_gt (by norm_num) (by linarith [hy₀.1])))
    have hφ_lt : φ (-1) y₁ < φ 1 y₁ := φ_lt_of_gt (by norm_num) (by linarith [hy₁.1])
    have hg : c₀ * φ (-1) y₁ < c₀ * φ 1 y₁ := mul_lt_mul_of_pos_left hφ_lt hc₀
    have h12 : 0 < c₀ * φ (-1) y₁ + a * (φ 1 y₁ - φ 0 y₁) := by
      have h10 : φ 0 y₁ < φ 1 y₁ := φ_lt_of_gt (by norm_num) (by linarith [hy₁.1])
      exact add_pos (mul_pos hc₀ (φ_pos _ _)) (mul_pos ha (sub_pos.mpr h10))
    have h11 : c₀ * φ (-1) y₁ + a * (φ (-1) y₁ - φ 0 y₁) < 0 := by
      have hda : φ (-1) y₀ < φ 0 y₀ := φ_lt_of_gt (by norm_num) (by linarith [hy₀.1])
      have hca : c₀ + a < (1 / 2) * φ 1 y₀ := by
        simp only [c₀, a]; linarith
      have hratio_y0 : φ 1 y₀ / φ (-1) y₀ < Real.exp 4 := by
        rw [φ_ratio]
        refine Real.exp_lt_exp.mpr ?_
        linarith [hy₀.2]
      have hratio_y1 : Real.exp 4 < φ 0 y₁ / φ (-1) y₁ := by
        rw [φ_ratio]
        refine Real.exp_lt_exp.mpr ?_
        linarith [hy₁.1]
      have h1 : φ 1 y₀ * φ (-1) y₁ < φ (-1) y₀ * φ 0 y₁ := by
        have hlt_rat : φ 1 y₀ / φ (-1) y₀ < φ 0 y₁ / φ (-1) y₁ := hratio_y0.trans hratio_y1
        have hpos1 : 0 < φ (-1) y₀ := φ_pos _ _
        have hpos2 : 0 < φ (-1) y₁ := φ_pos _ _
        rw [div_lt_div_iff₀ hpos1 hpos2] at hlt_rat; linarith
      have h2 : (c₀ + a) * φ (-1) y₁ < (1 / 2) * φ 1 y₀ * φ (-1) y₁ :=
        mul_lt_mul_of_pos_right hca (φ_pos _ _)
      have h3 : (1 / 2) * φ 1 y₀ * φ (-1) y₁ < a * φ 0 y₁ := by
        simp only [a]; linarith
      linarith
    have h1 : pRef (y₀, y₁) - qRef (y₀, y₁) = c₀ * φ (-1) y₁ + a * (φ 1 y₁ - φ 0 y₁) := by
      simp only [pRef, qRef, a, c₀]; ring
    have h2 : pRef (y₀, -y₁) - qRef (y₀, -y₁) = c₀ * φ 1 y₁ + a * (φ (-1) y₁ - φ 0 y₁) := by
      simp only [pRef, qRef, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    have h3 : pAdapt (y₀, y₁) - qRef (y₀, y₁) = c₀ * φ (-1) y₁ + a * (φ (-1) y₁ - φ 0 y₁) := by
      simp only [pAdapt, qRef, not_lt.mpr hge, ↓reduceIte, a, c₀]; ring
    have h4 : pAdapt (y₀, -y₁) - qRef (y₀, -y₁) = c₀ * φ 1 y₁ + a * (φ 1 y₁ - φ 0 y₁) := by
      simp only [pAdapt, qRef, not_lt.mpr hge, ↓reduceIte, a, c₀, φ_neg, neg_neg, neg_zero]; ring
    simp only [F_ad, F_ref, h1, h2, h3, h4]
    exact sub_pos.mpr (max_zero_supermod_strict hg h11 h12)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) (hI_ad.sub hI_ref)]
  have hsub : Set.Ioo (4 : ℝ) 5 ⊆ Function.support (fun y₁ => F_ad y₁ - F_ref y₁) ∩ Set.Ioi 0 := by
    intro y₁ hy₁
    exact ⟨ne_of_gt (hstrict y₁ hy₁), show (0 : ℝ) < y₁ by linarith [hy₁.1]⟩
  calc
    (0 : ENNReal) < volume (Set.Ioo (4 : ℝ) 5) := by rw [Real.volume_Ioo]; norm_num
    _ ≤ volume (Function.support (fun y₁ => F_ad y₁ - F_ref y₁) ∩ Set.Ioi 0) :=
      measure_mono hsub

/-- Main 2D strict inequality: `∫ max(0, pRef - qRef) < ∫ max(0, pAdapt - qRef)`. -/
private lemma integral_pRef_lt_pAdapt :
    ∫ y : ℝ × ℝ, max 0 (pRef y - qRef y) < ∫ y : ℝ × ℝ, max 0 (pAdapt y - qRef y) := by
  have hI_ref := max_sub_integrable pRef_integrable qRef_integrable
  have hI_ad := max_sub_integrable pAdapt_integrable qRef_integrable
  have hI_ref' : Integrable (fun y : ℝ × ℝ => max 0 (pRef y - qRef y)) (volume.prod volume) :=
    hI_ref
  have hI_ad' : Integrable (fun y : ℝ × ℝ => max 0 (pAdapt y - qRef y)) (volume.prod volume) :=
    hI_ad
  change ∫ y : ℝ × ℝ, max 0 (pRef y - qRef y) ∂(volume.prod volume) <
    ∫ y : ℝ × ℝ, max 0 (pAdapt y - qRef y) ∂(volume.prod volume)
  rw [integral_prod _ hI_ref', integral_prod _ hI_ad']
  have hint_ref : Integrable (fun y₀ => ∫ y₁, max 0 (pRef (y₀, y₁) - qRef (y₀, y₁))) volume :=
    hI_ref'.integral_prod_left
  have hint_ad : Integrable (fun y₀ => ∫ y₁, max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁))) volume :=
    hI_ad'.integral_prod_left
  suffices hpos : 0 < ∫ y₀ : ℝ,
      ((∫ y₁, max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁))) -
       (∫ y₁, max 0 (pRef (y₀, y₁) - qRef (y₀, y₁)))) by
    rw [integral_sub hint_ad hint_ref] at hpos
    linarith
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y₀ => sub_nonneg.mpr (slice_le y₀))
    (hint_ad.sub hint_ref)]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun y₀ =>
      (∫ y₁, max 0 (pAdapt (y₀, y₁) - qRef (y₀, y₁))) -
      (∫ y₁, max 0 (pRef (y₀, y₁) - qRef (y₀, y₁)))) := by
    intro y₀ hy₀
    exact ne_of_gt (sub_pos.mpr (slice_lt hy₀))
  calc
    (0 : ENNReal) < volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
    _ ≤ volume _ := measure_mono hsub

/-- General upper bound for `hockeyStick 0` of two `withDensity` measures with integrable
nonnegative densities. -/
private lemma hockeyStick_zero_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    hockeyStick 0 (μ.withDensity fun x => ENNReal.ofReal (p x))
                  (μ.withDensity fun x => ENNReal.ofReal (q x)) ≤
      ∫ x, max 0 (p x - q x) ∂μ := by
  unfold hockeyStick
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, MeasurableSet.empty, ?_⟩
    simp
  · rintro r ⟨E, hE, rfl⟩
    rw [Real.exp_zero, one_mul]
    rw [withDensity_apply _ hE, withDensity_apply _ hE]
    have hpE : ∫⁻ x in E, ENNReal.ofReal (p x) ∂μ = ENNReal.ofReal (∫ x in E, p x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
        (Filter.Eventually.of_forall hp_nn)).symm
    have hqE : ∫⁻ x in E, ENNReal.ofReal (q x) ∂μ = ENNReal.ofReal (∫ x in E, q x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
        (Filter.Eventually.of_forall hq_nn)).symm
    rw [hpE, hqE, ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hp_nn x),
        ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hq_nn x),
        ← integral_sub hp_int.integrableOn hq_int.integrableOn]
    have hmax_int : Integrable (fun x => max 0 (p x - q x)) μ :=
      (integrable_zero _ _ _).sup (hp_int.sub hq_int)
    calc
      ∫ x in E, (p x - q x) ∂μ
        ≤ ∫ x in E, max 0 (p x - q x) ∂μ :=
          setIntegral_mono_on (hp_int.sub hq_int).integrableOn hmax_int.integrableOn hE
            (fun x _ => le_max_right 0 (p x - q x))
      _ ≤ ∫ x, max 0 (p x - q x) ∂μ :=
          setIntegral_le_integral hmax_int (Filter.Eventually.of_forall fun x => le_max_left 0 _)

/-- General lower bound for `hockeyStick 0` of two `withDensity` measures with integrable
nonnegative densities. -/
private lemma le_hockeyStick_zero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    ∫ x, max 0 (p x - q x) ∂μ ≤
      hockeyStick 0 (μ.withDensity fun x => ENNReal.ofReal (p x))
                    (μ.withDensity fun x => ENNReal.ofReal (q x)) := by
  unfold hockeyStick
  have hbdd : BddAbove {r : ℝ | ∃ E : Set Ω, MeasurableSet E ∧
      r = ((μ.withDensity fun x => ENNReal.ofReal (p x)) E).toReal -
          Real.exp 0 * ((μ.withDensity fun x => ENNReal.ofReal (q x)) E).toReal} := by
    refine ⟨∫ x, max 0 (p x - q x) ∂μ, ?_⟩
    rintro r ⟨E, hE, rfl⟩
    rw [Real.exp_zero, one_mul, withDensity_apply _ hE, withDensity_apply _ hE]
    have hpE : ∫⁻ x in E, ENNReal.ofReal (p x) ∂μ = ENNReal.ofReal (∫ x in E, p x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
        (Filter.Eventually.of_forall hp_nn)).symm
    have hqE : ∫⁻ x in E, ENNReal.ofReal (q x) ∂μ = ENNReal.ofReal (∫ x in E, q x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
        (Filter.Eventually.of_forall hq_nn)).symm
    rw [hpE, hqE, ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hp_nn x),
        ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hq_nn x),
        ← integral_sub hp_int.integrableOn hq_int.integrableOn]
    have hmax_int : Integrable (fun x => max 0 (p x - q x)) μ :=
      (integrable_zero _ _ _).sup (hp_int.sub hq_int)
    exact (setIntegral_mono_on (hp_int.sub hq_int).integrableOn hmax_int.integrableOn hE
      (fun x _ => le_max_right 0 _)).trans
      (setIntegral_le_integral hmax_int (Filter.Eventually.of_forall fun x => le_max_left 0 _))
  let E : Set Ω := {x | q x ≤ p x}
  have hE : MeasurableSet E := measurableSet_le hq_meas hp_meas
  refine le_csSup hbdd ⟨E, hE, ?_⟩
  rw [Real.exp_zero, one_mul, withDensity_apply _ hE, withDensity_apply _ hE]
  have hpE : ∫⁻ x in E, ENNReal.ofReal (p x) ∂μ = ENNReal.ofReal (∫ x in E, p x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
      (Filter.Eventually.of_forall hp_nn)).symm
  have hqE : ∫⁻ x in E, ENNReal.ofReal (q x) ∂μ = ENNReal.ofReal (∫ x in E, q x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
      (Filter.Eventually.of_forall hq_nn)).symm
  rw [hpE, hqE, ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hp_nn x),
      ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => hq_nn x),
      ← integral_sub hp_int.integrableOn hq_int.integrableOn]
  have hmax_int : Integrable (fun x => max 0 (p x - q x)) μ :=
    (integrable_zero _ _ _).sup (hp_int.sub hq_int)
  rw [← integral_add_compl hE hmax_int]
  have hcompl : ∫ x in Eᶜ, max 0 (p x - q x) ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hlt : p x < q x := not_le.mp hx
    exact max_eq_left (sub_nonpos.mpr hlt.le)
  rw [hcompl, add_zero]
  refine setIntegral_congr_fun hE fun x hx => ?_
  exact (max_eq_right (sub_nonneg.mpr hx))

/-- Measure-preserving equivalence `(Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)` shifted by `(-1, -1)`. -/
private noncomputable def shiftEquiv : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.finTwoArrow).trans (MeasurableEquiv.addRight ((-1 : ℝ), (-1 : ℝ)))

private lemma shiftEquiv_mp : MeasurePreserving shiftEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).trans (measurePreserving_add_right volume ((-1 : ℝ), (-1 : ℝ)))

private lemma gaussianDensity_fin2 (μ y : Fin 2 → ℝ) :
    gaussianDensity μ 1 y = φ (μ 0) (y 0) * φ (μ 1) (y 1) := by
  unfold gaussianDensity φ
  rw [Fin.prod_univ_two]
  simp only [one_pow, mul_one]

private lemma shiftEquiv_apply (y : Fin 2 → ℝ) : shiftEquiv y = (y 0 - 1, y 1 - 1) := by
  change (y 0 + -1, y 1 + -1) = (y 0 - 1, y 1 - 1)
  ext <;> ring

private lemma measurePS_density_eq (y : Fin 2 → ℝ) :
    (1 / ((2 : ℕ) : ℝ)) * ∑ t : Fin 2, gaussianDensity (fun j => 2 * basisVec t j) 1 y =
      pRef (shiftEquiv y) := by
  rw [Fin.sum_univ_two, gaussianDensity_fin2, gaussianDensity_fin2, shiftEquiv_apply]
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [basisVec, ↓reduceIte, h01, h10, mul_one, mul_zero, pRef, φ, Nat.cast_ofNat]
  ring_nf

private lemma measureQS_density_eq (y : Fin 2 → ℝ) :
    (1 / ((2 : ℕ) : ℝ)) * ∑ t : Fin 2, gaussianDensity (basisVec t) 1 y =
      qRef (shiftEquiv y) := by
  rw [Fin.sum_univ_two, gaussianDensity_fin2, gaussianDensity_fin2, shiftEquiv_apply]
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [basisVec, ↓reduceIte, h01, h10, qRef, φ, Nat.cast_ofNat]
  ring_nf

private lemma hockeyStick_PS_QS_le :
    hockeyStick 0 (measurePS 2 1) (measureQS 2 1) ≤ ∫ y : ℝ × ℝ, max 0 (pRef y - qRef y) := by
  have hPS : measurePS 2 1 = volume.withDensity (fun y => ENNReal.ofReal (pRef (shiftEquiv y))) :=
    congrArg volume.withDensity (funext fun y => congrArg ENNReal.ofReal (measurePS_density_eq y))
  have hQS : measureQS 2 1 = volume.withDensity (fun y => ENNReal.ofReal (qRef (shiftEquiv y))) :=
    congrArg volume.withDensity (funext fun y => congrArg ENNReal.ofReal (measureQS_density_eq y))
  rw [hPS, hQS]
  have hp_int : Integrable (pRef ∘ shiftEquiv) volume :=
    (shiftEquiv_mp.integrable_comp_emb shiftEquiv.measurableEmbedding).mpr pRef_integrable
  have hq_int : Integrable (qRef ∘ shiftEquiv) volume :=
    (shiftEquiv_mp.integrable_comp_emb shiftEquiv.measurableEmbedding).mpr qRef_integrable
  have hle := hockeyStick_zero_le
    (fun y => pRef_nonneg _) (fun y => qRef_nonneg _) hp_int hq_int
  refine hle.trans_eq ?_
  exact shiftEquiv_mp.integral_comp shiftEquiv.measurableEmbedding (fun z => max 0 (pRef z - qRef z))

/-- The adaptive counterexample query method `A` for `T = 2, b = 1, d = 1, X = Bool`. -/
private noncomputable def counterQuery : AdaptiveQueryMethod Bool 2 1 where
  query := fun t hist ox _ =>
    match ox with
    | none => 0
    | some false => -1
    | some true =>
      if h : t.val = 0 then 1
      else if hist ⟨0, by omega⟩ 0 < 1 / 2 then 1 else -1
  zero_out := fun _ _ => rfl
  norm_le_one := by
    intro t hist x
    rw [Fin.sum_univ_one]
    cases x
    · norm_num
    · dsimp only
      split_ifs <;> norm_num
  measurable_query := by
    intro t ox
    cases ox with
    | none => dsimp only; exact measurable_const
    | some b =>
      cases b with
      | false => dsimp only; exact measurable_const
      | true =>
        rw [measurable_pi_iff]
        intro _
        dsimp only
        by_cases ht : t.val = 0
        · simp only [ht, ↓reduceDIte]; exact measurable_const
        · simp only [ht, ↓reduceDIte]
          refine Measurable.ite ?_ measurable_const measurable_const
          have hcoord : Measurable (fun hist : Fin t.1 → Fin 1 → ℝ => hist ⟨0, by omega⟩ 0) :=
            (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (⟨0, by omega⟩ : Fin t.1))
          exact measurableSet_lt hcoord measurable_const

private def xData : Fin (1 * 2) → Option Bool :=
  fun i => if i.val = 0 then some false else some true

private def xData' : Fin (1 * 2) → Option Bool :=
  fun i => if i.val = 0 then some false else none

private lemma xData_adj : ZeroOutAdj xData xData' := by
  refine ⟨⟨1, by omega⟩, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j.val = 0 := by
      have := j.isLt
      have : j.val ≠ 1 := fun h => hj (Fin.ext h)
      omega
    simp [xData, xData', hj0]
  · simp [xData]
  · simp [xData']

/-- Measure-preserving equivalence `(Fin 2 → Fin 1 → ℝ) ≃ᵐ (ℝ × ℝ)`. -/
private noncomputable def fin21Equiv : (Fin 2 → Fin 1 → ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.finTwoArrow).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)
                               (MeasurableEquiv.funUnique (Fin 1) ℝ))

private lemma fin21Equiv_apply (y : Fin 2 → Fin 1 → ℝ) : fin21Equiv y = (y 0 0, y 1 0) := rfl

private lemma fin21Equiv_mp : MeasurePreserving fin21Equiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → Fin 1 → ℝ) ≃ᵐ _)
      volume volume := volume_preserving_finTwoArrow (Fin 1 → ℝ)
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)
                                 (MeasurableEquiv.funUnique (Fin 1) ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (volume_preserving_funUnique (Fin 1) ℝ).prod (volume_preserving_funUnique (Fin 1) ℝ)
  exact h1.trans h2

private lemma gaussianDensity_fin1 (μ y : Fin 1 → ℝ) :
    gaussianDensity μ 1 y = φ (μ 0) (y 0) := by
  unfold gaussianDensity φ
  rw [Fin.prod_univ_one]
  simp only [one_pow, mul_one]

private lemma perm_fin2_sum {f : Equiv.Perm (Fin 2) → ℝ} :
    ∑ π : Equiv.Perm (Fin 2), f π = f (Equiv.refl (Fin 2)) + f (Equiv.swap 0 1) := by
  have hne : (Equiv.refl (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
    intro h
    have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    simp at this
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    by_cases h : i = 0
    · exact Or.inl h
    · right; ext; have := i.isLt; have : i.val ≠ 0 := fun hz => h (Fin.ext hz); omega
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap 0 1} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : π 0 = 0
    · left
      ext i
      rcases hfin2 i with rfl | rfl
      · simp [h0]
      · have h1 : π 1 ≠ 0 := fun h => by
          have := π.injective (h.trans h0.symm); exact absurd this (by decide)
        have := (π 1).isLt
        have : (π 1).val ≠ 0 := fun h => h1 (Fin.ext h)
        change (π 1).val = 1; omega
    · right
      have h01 : π 0 = 1 := by
        have := (π 0).isLt
        have : (π 0).val ≠ 0 := fun h => h0 (Fin.ext h)
        exact Fin.ext (by omega)
      ext i
      rcases hfin2 i with rfl | rfl
      · simp [h01]
      · have h1 : π 1 ≠ 1 := fun h => by
          have := π.injective (h.trans h01.symm); exact absurd this (by decide)
        have := (π 1).isLt
        have : (π 1).val ≠ 1 := fun h => h1 (Fin.ext h)
        change (π 1).val = 0; omega
  rw [huniv, Finset.sum_pair hne]

private lemma ablqDensity_xData_eq (y : Fin 2 → Fin 1 → ℝ) :
    ablqDensity counterQuery 1 xData y = pAdapt (fin21Equiv y) := by
  unfold ablqDensity
  have hfact : ((1 * 2).factorial : ℝ) = 2 := by norm_num
  rw [hfact]
  have hcast : ∀ f : Equiv.Perm (Fin (1 * 2)) → ℝ,
      ∑ π : Equiv.Perm (Fin (1 * 2)), f π =
        f (Equiv.refl _) + f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro f
    simpa using (perm_fin2_sum (f := f))
  rw [hcast]
  simp only [Fin.prod_univ_two, gaussianDensity_fin1, Fin.sum_univ_one]
  rw [fin21Equiv_apply]
  simp only [batchIdx, Equiv.refl_apply,
    xData, counterQuery, histBefore, pAdapt]
  norm_num

private lemma ablqDensity_xData'_eq (y : Fin 2 → Fin 1 → ℝ) :
    ablqDensity counterQuery 1 xData' y = qRef (fin21Equiv y) := by
  unfold ablqDensity
  have hfact : ((1 * 2).factorial : ℝ) = 2 := by norm_num
  rw [hfact]
  have hcast : ∀ f : Equiv.Perm (Fin (1 * 2)) → ℝ,
      ∑ π : Equiv.Perm (Fin (1 * 2)), f π =
        f (Equiv.refl _) + f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro f
    simpa using (perm_fin2_sum (f := f))
  rw [hcast]
  simp only [Fin.prod_univ_two, gaussianDensity_fin1, Fin.sum_univ_one]
  rw [fin21Equiv_apply]
  simp only [batchIdx, Equiv.refl_apply,
    xData', counterQuery, histBefore, qRef]
  norm_num

private lemma le_hockeyStick_ABLQ :
    ∫ y : ℝ × ℝ, max 0 (pAdapt y - qRef y) ≤
      hockeyStick 0 (ablqMeasure counterQuery 1 xData) (ablqMeasure counterQuery 1 xData') := by
  have hp_eq : ablqDensity counterQuery 1 xData = fun y => pAdapt (fin21Equiv y) :=
    funext ablqDensity_xData_eq
  have hq_eq : ablqDensity counterQuery 1 xData' = fun y => qRef (fin21Equiv y) :=
    funext ablqDensity_xData'_eq
  unfold ablqMeasure
  rw [hp_eq, hq_eq]
  have hp_int : Integrable (pAdapt ∘ fin21Equiv) volume :=
    (fin21Equiv_mp.integrable_comp_emb fin21Equiv.measurableEmbedding).mpr pAdapt_integrable
  have hq_int : Integrable (qRef ∘ fin21Equiv) volume :=
    (fin21Equiv_mp.integrable_comp_emb fin21Equiv.measurableEmbedding).mpr qRef_integrable
  have hge := le_hockeyStick_zero (pAdapt_measurable.comp fin21Equiv.measurable)
    (qRef_measurable.comp fin21Equiv.measurable)
    (fun y => pAdapt_nonneg _) (fun y => qRef_nonneg _) hp_int hq_int
  refine le_trans ?_ hge
  exact le_of_eq (fin21Equiv_mp.integral_comp fin21Equiv.measurableEmbedding
    (fun z => max 0 (pAdapt z - qRef z))).symm

/-- Disproof of Chua et al. Conjecture 3.2 (`Goal`): at `T = 2, b = 1, d = 1, σ = 1, ε = 0`,
the adaptive query method `counterQuery` strictly exceeds `D_1(P_S ‖ Q_S)`. -/
theorem disprove_goal : ¬ Goal := by
  intro hGoal
  have h := hGoal 2 1 1 (by omega) le_rfl le_rfl 1 one_pos Bool counterQuery xData xData' xData_adj 0
  have h1 := hockeyStick_PS_QS_le
  have h2 := integral_pRef_lt_pAdapt
  have h3 := le_hockeyStick_ABLQ
  linarith

end Disproof

end Boundless.Problems.Curated.ShuffledAblqDominatingPair

theorem BR.solution : ¬ (Boundless.Problems.Curated.ShuffledAblqDominatingPair.Goal) :=
  Boundless.Problems.Curated.ShuffledAblqDominatingPair.disprove_goal
