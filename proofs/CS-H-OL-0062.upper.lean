import Boundless.Problems.OL.LinearBoBGap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

namespace CS_H_OL_0062_Upper

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

open Boundless.Problems.OL.LinearBoBGap

private lemma isProb_inst (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) :
    IsProbabilityMeasure (inst s Δ σ2 a) := by
  dsimp [inst]
  split_ifs <;> infer_instance

private lemma isMarkov_ofFun {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) :
    IsMarkovKernel (Kernel.ofFunOfCountable ν) :=
  ⟨fun a => by simp [Kernel.ofFunOfCountable]; exact hν a⟩

private lemma isProb_law {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π : Policy K) (t : ℕ) :
    IsProbabilityMeasure (law ν π t) := by
  induction t with
  | zero =>
    dsimp [law]
    infer_instance
  | succ t ih =>
    dsimp [law]
    have _ := ih
    have _ := π.markov t
    have _ := isMarkov_ofFun ν hν
    infer_instance

private lemma measurable_snoc {K t : ℕ} :
    Measurable (fun p : Hist K t × (Fin K × ℝ) =>
      Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_sum_fin {K T : ℕ} (f : Fin K → ℝ) :
    Measurable (fun h : Hist K T => ∑ t : Fin T, f (h t).1) :=
  Finset.measurable_sum univ fun t _ =>
    (measurable_of_finite f).comp (measurable_fst.comp (measurable_pi_apply t))

private lemma integrable_sum_fin {K T : ℕ} (μ : Measure (Hist K T)) [IsFiniteMeasure μ]
    (f : Fin K → ℝ) :
    Integrable (fun h : Hist K T => ∑ t : Fin T, f (h t).1) μ := by
  refine Integrable.of_bound (measurable_sum_fin f).aestronglyMeasurable
    ((T : ℝ) * ∑ a : Fin K, ‖f a‖) (ae_of_all _ fun h => ?_)
  refine (norm_sum_le univ _).trans ?_
  calc
    ∑ t : Fin T, ‖f (h t).1‖
        ≤ ∑ _t : Fin T, ∑ a : Fin K, ‖f a‖ :=
          sum_le_sum fun t _ => single_le_sum (fun a _ => norm_nonneg (f a)) (mem_univ _)
    _ = (T : ℝ) * ∑ a : Fin K, ‖f a‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma integrable_last_coord {T : ℕ} (μ : Measure (Hist 2 T × (Fin 2 × ℝ)))
    [IsFiniteMeasure μ] (f : Fin 2 → ℝ) :
    Integrable (fun p : Hist 2 T × (Fin 2 × ℝ) => f p.2.1) μ := by
  have hm : Measurable (fun p : Hist 2 T × (Fin 2 × ℝ) => f p.2.1) :=
    (measurable_of_finite f).comp (measurable_fst.comp measurable_snd)
  refine Integrable.of_bound hm.aestronglyMeasurable (|f 0| + |f 1|) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  have hle := single_le_sum (fun a _ => abs_nonneg (f a)) (mem_univ p.2.1)
  simpa [Fin.sum_univ_two] using hle

private lemma integral_uniformPolicy_sum {T : ℕ} (ν : Fin 2 → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (f : Fin 2 → ℝ) :
    ∫ h : Hist 2 T, ∑ t : Fin T, f (h t).1 ∂(law ν uniformPolicy T) =
      (T : ℝ) * ((f 0 + f 1) / 2) := by
  induction T with
  | zero =>
    simp
  | succ t ih =>
    have _ : IsProbabilityMeasure (law ν uniformPolicy t) := isProb_law ν hν uniformPolicy t
    have _ : IsMarkovKernel (uniformPolicy.κ t) := uniformPolicy.markov t
    have _ : IsMarkovKernel (Kernel.ofFunOfCountable ν) := isMarkov_ofFun ν hν
    let ρ : Measure (Fin 2) := (2⁻¹ : ENNReal) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)
    have hρ : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
    let η : Kernel (Hist 2 t) (Fin 2 × ℝ) :=
      uniformPolicy.κ t ⊗ₖ Kernel.prodMkLeft (Hist 2 t) (Kernel.ofFunOfCountable ν)
    have hlaw : law ν uniformPolicy (t + 1) =
        ((law ν uniformPolicy t) ⊗ₘ η).map
          (fun p : Hist 2 t × (Fin 2 × ℝ) => Fin.snoc (α := fun _ => Fin 2 × ℝ) p.1 p.2) := rfl
    rw [hlaw, integral_map measurable_snoc.aemeasurable
      (measurable_sum_fin f).aestronglyMeasurable]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hInt1 : Integrable (fun p : Hist 2 t × (Fin 2 × ℝ) => ∑ j : Fin t, f (p.1 j).1)
        ((law ν uniformPolicy t) ⊗ₘ η) := by
      have hm1 : Measurable (fun p : Hist 2 t × (Fin 2 × ℝ) => ∑ j : Fin t, f (p.1 j).1) :=
        (measurable_sum_fin f).comp measurable_fst
      refine Integrable.of_bound hm1.aestronglyMeasurable
        ((t : ℝ) * ∑ a : Fin 2, ‖f a‖) (ae_of_all _ fun p => ?_)
      refine (norm_sum_le univ _).trans ?_
      calc
        ∑ j : Fin t, ‖f (p.1 j).1‖
            ≤ ∑ _j : Fin t, ∑ a : Fin 2, ‖f a‖ :=
              sum_le_sum fun j _ => single_le_sum (fun a _ => norm_nonneg (f a)) (mem_univ _)
        _ = (t : ℝ) * ∑ a : Fin 2, ‖f a‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, Fin.sum_univ_two]
          ring
    have hInt2 : Integrable (fun p : Hist 2 t × (Fin 2 × ℝ) => f p.2.1)
        ((law ν uniformPolicy t) ⊗ₘ η) :=
      integrable_last_coord _ f
    rw [integral_add hInt1 hInt2]
    have h1 : (∫ p : Hist 2 t × (Fin 2 × ℝ), ∑ j : Fin t, f (p.1 j).1
          ∂((law ν uniformPolicy t) ⊗ₘ η)) = (t : ℝ) * ((f 0 + f 1) / 2) := by
      have hmap : (∫ p : Hist 2 t × (Fin 2 × ℝ), ∑ j : Fin t, f (p.1 j).1
            ∂((law ν uniformPolicy t) ⊗ₘ η)) =
          ∫ h : Hist 2 t, ∑ j : Fin t, f (h j).1 ∂(((law ν uniformPolicy t) ⊗ₘ η).fst) := by
        rw [Measure.fst, integral_map measurable_fst.aemeasurable
          (measurable_sum_fin f).aestronglyMeasurable]
      rw [hmap, Measure.fst_compProd, ih]
    have h2 : (∫ p : Hist 2 t × (Fin 2 × ℝ), f p.2.1
          ∂((law ν uniformPolicy t) ⊗ₘ η)) = (f 0 + f 1) / 2 := by
      have hη_eq : η = Kernel.const (Hist 2 t)
          (ρ ⊗ₘ Kernel.ofFunOfCountable ν) := by
        ext h s hs
        dsimp [η]
        rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
        simp [uniformPolicy, ρ]
      rw [hη_eq, Measure.compProd_const]
      have _ : IsProbabilityMeasure
          (ρ ⊗ₘ Kernel.ofFunOfCountable ν) :=
        inferInstance
      have hm2 : Measurable (fun q : Fin 2 × ℝ => f q.1) :=
        (measurable_of_finite f).comp measurable_fst
      have hsnd : (∫ p : Hist 2 t × (Fin 2 × ℝ), f p.2.1
            ∂((law ν uniformPolicy t).prod
              (ρ ⊗ₘ Kernel.ofFunOfCountable ν))) =
          ∫ q : Fin 2 × ℝ, f q.1
            ∂(ρ ⊗ₘ Kernel.ofFunOfCountable ν) := by
        have h : ∫ q : Fin 2 × ℝ, f q.1 ∂(ρ ⊗ₘ Kernel.ofFunOfCountable ν) =
            ∫ q : Fin 2 × ℝ, f q.1
              ∂((law ν uniformPolicy t).prod (ρ ⊗ₘ Kernel.ofFunOfCountable ν)).snd := by
          rw [Measure.snd_prod]
        rw [h, Measure.snd, integral_map measurable_snd.aemeasurable hm2.aestronglyMeasurable]
      rw [hsnd]
      have hfst : (ρ ⊗ₘ Kernel.ofFunOfCountable ν).fst = ρ :=
        Measure.fst_compProd ρ _
      have hmap_a : (∫ q : Fin 2 × ℝ, f q.1
            ∂(ρ ⊗ₘ Kernel.ofFunOfCountable ν)) =
          ∫ a : Fin 2, f a ∂ρ := by
        have hm_f : Measurable f := measurable_of_finite f
        have ha : ∫ a : Fin 2, f a ∂ρ =
            ∫ a : Fin 2, f a ∂(ρ ⊗ₘ Kernel.ofFunOfCountable ν).fst := by
          rw [hfst]
        rw [ha, Measure.fst, integral_map measurable_fst.aemeasurable hm_f.aestronglyMeasurable]
      rw [hmap_a]
      simp only [ρ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      have h0 : Integrable f (Measure.dirac (0 : Fin 2)) := Integrable.of_finite
      have h1d : Integrable f (Measure.dirac (1 : Fin 2)) := Integrable.of_finite
      rw [integral_add_measure h0 h1d]
      simp only [integral_dirac]
      ring
    rw [h1, h2]
    push_cast
    ring

private lemma mean_inst_zero (s Δ : ℝ) (σ2 : ℝ≥0) :
    mean (inst s Δ σ2) 0 = s * Δ / 2 := by
  simp [mean, inst]

private lemma mean_inst_one (s Δ : ℝ) (σ2 : ℝ≥0) :
    mean (inst s Δ σ2) 1 = -(s * Δ / 2) := by
  simp [mean, inst]

private lemma iSup_mean_inst {s Δ : ℝ} (hΔ : 0 < Δ) (hs : s = 1 ∨ s = -1) (σ2 : ℝ≥0) :
    (⨆ b : Fin 2, mean (inst s Δ σ2) b) = Δ / 2 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun b => ?_
    fin_cases b <;> rcases hs with rfl | rfl <;> simp [mean_inst_zero, mean_inst_one] <;> linarith
  · rcases hs with rfl | rfl
    · have h := le_ciSup (Finite.bddAbove_range (mean (inst 1 Δ σ2))) (0 : Fin 2)
      simpa [mean_inst_zero] using h
    · have h := le_ciSup (Finite.bddAbove_range (mean (inst (-1) Δ σ2))) (1 : Fin 2)
      rw [mean_inst_one] at h
      linarith

theorem upper_solution : Boundless.Problems.OL.LinearBoBGap.Upper := by
  intro T Δ σ2 _hT hΔ _hΔ2 _hσ2 s hs
  unfold regret
  have hsup := iSup_mean_inst hΔ hs σ2
  simp_rw [hsup]
  rw [integral_uniformPolicy_sum (inst s Δ σ2) (isProb_inst s Δ σ2)
    (fun a => Δ / 2 - mean (inst s Δ σ2) a)]
  have hsum : (Δ / 2 - mean (inst s Δ σ2) 0) + (Δ / 2 - mean (inst s Δ σ2) 1) = Δ := by
    rw [mean_inst_zero, mean_inst_one]
    ring
  rw [hsum]
  ring

end CS_H_OL_0062_Upper

theorem BR.solution : Boundless.Problems.OL.LinearBoBGap.Upper :=
  CS_H_OL_0062_Upper.upper_solution
