import Boundless.Problems.Fair.RobustnessStructuredSequential

namespace Boundless.Problems.Fair.RobustnessStructuredSequential

open MeasureTheory
open scoped ENNReal NNReal

section Proof

private lemma lintegral_sq_shift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (s : ℝ) (hMem : MemLp id 2 ν) (hMean : ∫ e, e ∂ν = 0) (hVar : ∫ e, e ^ 2 ∂ν = s ^ 2)
    (r : ℝ) :
    ∫⁻ e : ℝ, ENNReal.ofReal ((r + e) ^ 2) ∂ν = ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (s ^ 2) := by
  have hInt1 : Integrable (id : ℝ → ℝ) ν :=
    (hMem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hInt2 : Integrable (fun e : ℝ => e ^ 2) ν := hMem.integrable_sq
  have hIntConst : Integrable (fun _ : ℝ => r ^ 2) ν := integrable_const (r ^ 2)
  have hIntLin : Integrable (fun e : ℝ => 2 * r * e) ν := hInt1.const_mul (2 * r)
  have hIntSum : Integrable (fun e : ℝ => r ^ 2 + 2 * r * e + e ^ 2) ν :=
    (hIntConst.add hIntLin).add hInt2
  have hEq : (fun e : ℝ => (r + e) ^ 2) = (fun e : ℝ => r ^ 2 + 2 * r * e + e ^ 2) := by
    ext e
    ring
  have hIntSq : Integrable (fun e : ℝ => (r + e) ^ 2) ν := hEq ▸ hIntSum
  have hNonneg : 0 ≤ᵐ[ν] (fun e : ℝ => (r + e) ^ 2) :=
    Filter.Eventually.of_forall (fun e => sq_nonneg (r + e))
  rw [← ofReal_integral_eq_lintegral_ofReal hIntSq hNonneg]
  have hInt01 : Integrable (fun e : ℝ => r ^ 2 + 2 * r * e) ν := hIntConst.add hIntLin
  have hEval : ∫ e : ℝ, (r + e) ^ 2 ∂ν = r ^ 2 + s ^ 2 := by
    rw [hEq, integral_add hInt01 hInt2, integral_add hIntConst hIntLin]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [integral_const_mul, hMean, mul_zero, add_zero, hVar]
  rw [hEval, ENNReal.ofReal_add (sq_nonneg r) (sq_nonneg s)]

private lemma groupRisk_noisy {X : Type*} [MeasurableSpace X] (P : Population X)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ)
    (hMem : MemLp id 2 ν) (hMean : ∫ e, e ∂ν = 0) (hVar : ∫ e, e ^ 2 ∂ν = s ^ 2)
    (f : Bool → X → ℝ) (hf : ∀ a, Measurable (f a)) (a : Bool) :
    groupRisk (noisy P ν) f a = groupRisk P.μ f a + ENNReal.ofReal (s ^ 2) := by
  have hProb : IsProbabilityMeasure (P.μ a) := P.prob a
  let shift : (X × ℝ) × ℝ → X × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  let loss : X × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal ((q.2 - f a q.1) ^ 2)
  have hShiftMeas : Measurable shift :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hLossMeas : Measurable loss :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.sub ((hf a).comp measurable_fst)).pow_const 2)
  have hCompMeas : Measurable (loss ∘ shift) := hLossMeas.comp hShiftMeas
  have hStep1 : groupRisk (noisy P ν) f a = ∫⁻ z, loss (shift z) ∂((P.μ a).prod ν) := by
    unfold groupRisk noisy
    exact MeasureTheory.lintegral_map hLossMeas hShiftMeas
  have hStep2 : (∫⁻ z, loss (shift z) ∂((P.μ a).prod ν)) =
      ∫⁻ q, (∫⁻ e, loss (shift (q, e)) ∂ν) ∂(P.μ a) :=
    MeasureTheory.lintegral_prod (fun z => loss (shift z)) hCompMeas.aemeasurable
  have hInner : ∀ q : X × ℝ,
      (∫⁻ e, loss (shift (q, e)) ∂ν) = loss q + ENNReal.ofReal (s ^ 2) := by
    intro q
    have hSub : (fun e : ℝ => loss (shift (q, e))) =
        (fun e : ℝ => ENNReal.ofReal (((q.2 - f a q.1) + e) ^ 2)) := by
      funext e
      change ENNReal.ofReal ((q.2 + e - f a q.1) ^ 2) = ENNReal.ofReal (((q.2 - f a q.1) + e) ^ 2)
      congr 1
      ring
    rw [hSub]
    exact lintegral_sq_shift ν s hMem hMean hVar (q.2 - f a q.1)
  have hStep3 : (∫⁻ q, (∫⁻ e, loss (shift (q, e)) ∂ν) ∂(P.μ a)) =
      ∫⁻ q, (loss q + ENNReal.ofReal (s ^ 2)) ∂(P.μ a) :=
    MeasureTheory.lintegral_congr hInner
  have hStep4 : (∫⁻ q, (loss q + ENNReal.ofReal (s ^ 2)) ∂(P.μ a)) =
      (∫⁻ q, loss q ∂(P.μ a)) + ∫⁻ _ : X × ℝ, ENNReal.ofReal (s ^ 2) ∂(P.μ a) :=
    MeasureTheory.lintegral_add_right loss measurable_const
  have hStep5 : (∫⁻ _ : X × ℝ, ENNReal.ofReal (s ^ 2) ∂(P.μ a)) = ENNReal.ofReal (s ^ 2) := by
    rw [MeasureTheory.lintegral_const, @measure_univ _ _ (P.μ a) hProb, mul_one]
  rw [hStep1, hStep2, hStep3, hStep4, hStep5]
  rfl

private lemma totalRisk_noisy {X : Type*} [MeasurableSpace X] (P : Population X)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ)
    (hMem : MemLp id 2 ν) (hMean : ∫ e, e ∂ν = 0) (hVar : ∫ e, e ^ 2 ∂ν = s ^ 2)
    (f : Bool → X → ℝ) (hf : f ∈ (Regressors : Set (Bool → X → ℝ))) :
    totalRisk P (noisy P ν) f = totalRisk P P.μ f + ENNReal.ofReal (s ^ 2) := by
  unfold totalRisk
  have hGrp : ∀ a : Bool,
      groupRisk (noisy P ν) f a = groupRisk P.μ f a + ENNReal.ofReal (s ^ 2) :=
    groupRisk_noisy P ν s hMem hMean hVar f hf
  simp_rw [hGrp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hW : (∑ a : Bool, P.w a) = 1 := by
    simp [add_comm, P.w_sum]
  rw [hW, one_mul]

private lemma iInf_add_const_on {α : Type*} (R : α → ℝ≥0∞) (C : Set α)
    (c : ℝ≥0∞) (_ : c ≠ ⊤) :
    (⨅ f ∈ C, (R f + c)) = (⨅ f ∈ C, R f) + c := by
  by_cases hC : C.Nonempty
  · refine le_antisymm ?_ ?_
    · have hcm : c ≤ ⨅ f ∈ C, (R f + c) := by
        refine le_iInf fun f => le_iInf fun _ => ?_
        exact le_add_self
      have hsub : (⨅ f ∈ C, (R f + c)) - c ≤ ⨅ f ∈ C, R f := by
        refine le_iInf fun f => le_iInf fun hf => ?_
        exact tsub_le_iff_right.mpr (iInf₂_le f hf)
      calc
        ⨅ f ∈ C, (R f + c) = ((⨅ f ∈ C, (R f + c)) - c) + c :=
          (tsub_add_cancel_of_le hcm).symm
        _ ≤ (⨅ f ∈ C, R f) + c := add_le_add_left hsub c
    · refine le_iInf fun f => le_iInf fun hf => ?_
      exact add_le_add_left (iInf₂_le f hf) c
  · have hEmpty : ∀ f, ¬ (f ∈ C) := fun f hf => hC ⟨f, hf⟩
    have h1 : (⨅ f ∈ C, (R f + c)) = ⊤ := by
      simp [hEmpty]
    have h2 : (⨅ f ∈ C, R f) = ⊤ := by
      simp [hEmpty]
    rw [h1, h2, top_add]

private lemma iInf_congr_on {α : Type*} (R₁ R₂ : α → ℝ≥0∞) (C : Set α)
    (hEq : ∀ f ∈ C, R₁ f = R₂ f) :
    (⨅ f ∈ C, R₁ f) = ⨅ f ∈ C, R₂ f := by
  congr 1
  ext f
  by_cases hf : f ∈ C
  · simp [hf, hEq f hf]
  · simp [hf]

private lemma ennreal_add_sub_add_right (a b : ℝ≥0∞) (c : ℝ≥0) :
    (a + (c : ℝ≥0∞)) - (b + (c : ℝ≥0∞)) = a - b := by
  cases a using ENNReal.recTopCoe with
  | top =>
    cases b using ENNReal.recTopCoe with
    | top => simp [top_add]
    | coe b₀ =>
      have hbc : (b₀ : ℝ≥0∞) + (c : ℝ≥0∞) ≠ ⊤ := by simp
      simp [top_add, hbc]
  | coe a₀ =>
    cases b using ENNReal.recTopCoe with
    | top => simp [top_add]
    | coe b₀ =>
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_sub, ← ENNReal.coe_sub]
      congr 1
      exact add_tsub_add_eq_tsub_right a₀ c b₀

theorem goal_proved : Goal := by
  intro X _ P ν _ s hMem hMean hVar
  have hShift : ∀ f ∈ (Regressors : Set (Bool → X → ℝ)),
      totalRisk P (noisy P ν) f = totalRisk P P.μ f + ENNReal.ofReal (s ^ 2) :=
    fun f hf => totalRisk_noisy P ν s hMem hMean hVar f hf
  refine ⟨hShift, ?_⟩
  intro C hC
  let c : ℝ≥0∞ := ENNReal.ofReal (s ^ 2)
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hInfC : (⨅ f ∈ C, totalRisk P (noisy P ν) f) =
      (⨅ f ∈ C, totalRisk P P.μ f) + c := by
    rw [iInf_congr_on _ (fun f => totalRisk P P.μ f + c) C (fun f hf => hShift f (hC hf))]
    exact iInf_add_const_on (totalRisk P P.μ) C c hc_ne_top
  have hInfReg : (⨅ f ∈ (Regressors : Set (Bool → X → ℝ)), totalRisk P (noisy P ν) f) =
      (⨅ f ∈ (Regressors : Set (Bool → X → ℝ)), totalRisk P P.μ f) + c := by
    rw [iInf_congr_on _ (fun f => totalRisk P P.μ f + c) Regressors hShift]
    exact iInf_add_const_on (totalRisk P P.μ) Regressors c hc_ne_top
  refine ⟨?_, ?_⟩
  · ext f
    simp only [argminOn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfC, hfMin⟩
      refine ⟨hfC, ?_⟩
      rw [hShift f (hC hfC), hInfC] at hfMin
      exact (ENNReal.add_left_inj hc_ne_top).mp hfMin
    · rintro ⟨hfC, hfMin⟩
      refine ⟨hfC, ?_⟩
      rw [hShift f (hC hfC), hInfC, hfMin]
  · rw [hInfC, hInfReg]
    exact ennreal_add_sub_add_right _ _ (Real.toNNReal (s ^ 2))

end Proof

end Boundless.Problems.Fair.RobustnessStructuredSequential

theorem BR.solution : Boundless.Problems.Fair.RobustnessStructuredSequential.Goal :=
  Boundless.Problems.Fair.RobustnessStructuredSequential.goal_proved
