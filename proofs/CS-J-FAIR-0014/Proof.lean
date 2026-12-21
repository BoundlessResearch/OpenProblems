import Boundless.Problems.Fair.DemographicParityCost

namespace Boundless.Problems.Fair.DemographicParityCost

open MeasureTheory Set

private noncomputable def halfRule : Rule where
  α := fun _ _ => (1 / 2 : ℝ)
  meas := fun _ => measurable_const
  mem := fun _ _ => ⟨by norm_num, by norm_num⟩

private lemma halfRule_DP (P : Population) : halfRule.DP P := by
  unfold Rule.DP rate halfRule
  have := P.prob false
  have := P.prob true
  simp [integral_const]

private lemma risk_halfRule (P : Population) : risk P halfRule = 1 / 2 := by
  unfold risk halfRule Population.weight
  have := P.prob false
  have := P.prob true
  have hfun : ∀ t : ℝ, (1 / 2 : ℝ) * (1 - t) + (1 - 1 / 2) * t = 1 / 2 := fun t => by ring
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hfun, integral_const, smul_eq_mul, probReal_univ, one_mul]
  ring

private lemma risk_nonneg (P : Population) (r : Rule) : 0 ≤ risk P r := by
  unfold risk
  refine Finset.sum_nonneg fun a _ => ?_
  have hw : 0 ≤ P.weight a := by
    cases a
    · simp [Population.weight]; linarith [P.π_mem.2]
    · simp [Population.weight]; exact P.π_mem.1
  refine mul_nonneg hw ?_
  refine integral_nonneg_of_ae ?_
  have hae : ∀ᵐ t ∂(P.μ a), t ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact P.supp a
  refine hae.mono fun t ht => ?_
  have hα := r.mem a t
  have h1 : 0 ≤ r.α a t * (1 - t) := mul_nonneg hα.1 (by linarith [ht.2])
  have h2 : 0 ≤ (1 - r.α a t) * t := mul_nonneg (by linarith [hα.2]) ht.1
  exact add_nonneg h1 h2

private lemma bddBelow_risk (P : Population) : BddBelow (risk P '' univ) :=
  ⟨0, by rintro _ ⟨r, _, rfl⟩; exact risk_nonneg P r⟩

private lemma bddBelow_risk_DP (P : Population) : BddBelow (risk P '' {r | r.DP P}) :=
  ⟨0, by rintro _ ⟨r, _, rfl⟩; exact risk_nonneg P r⟩

private lemma bayes_nonneg (P : Population) : 0 ≤ bayes P := by
  unfold bayes
  refine le_csInf ⟨risk P halfRule, halfRule, mem_univ _, rfl⟩ ?_
  rintro _ ⟨r, _, rfl⟩
  exact risk_nonneg P r

private lemma bayesDP_le_half (P : Population) : bayesDP P ≤ 1 / 2 := by
  unfold bayesDP
  calc sInf (risk P '' {r | r.DP P})
      ≤ risk P halfRule := csInf_le (bddBelow_risk_DP P) ⟨halfRule, halfRule_DP P, rfl⟩
    _ = 1 / 2 := risk_halfRule P

private lemma cost_le_half (P : Population) : cost P ≤ 1 / 2 := by
  unfold cost
  linarith [bayesDP_le_half P, bayes_nonneg P]

private lemma integral_dirac_eq (a : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(Measure.dirac a) = f a := by
  have hae : f =ᵐ[Measure.dirac a] fun _ => f a := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({a} : Set ℝ)ᶜ) ?_ ?_
    · intro t ht hta
      exact ht (by simp [Set.mem_singleton_iff.mp hta])
    · rw [Measure.dirac_apply' a (measurableSet_singleton a).compl]
      simp
  rw [integral_congr_ae hae, integral_const]
  simp

private noncomputable def extremalPop : Population where
  π := 1 / 2
  π_mem := ⟨by norm_num, by norm_num⟩
  μ := fun a => if a then Measure.dirac (1 : ℝ) else Measure.dirac (0 : ℝ)
  prob := fun a => by
    cases a <;> simp <;> infer_instance
  supp := fun a => by
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Measure.dirac_apply' (0 : ℝ) measurableSet_Icc.compl]
      simp
    · simp only [↓reduceIte]
      rw [Measure.dirac_apply' (1 : ℝ) measurableSet_Icc.compl]
      simp

private def optRule : Rule where
  α := fun a _ => if a then (1 : ℝ) else 0
  meas := fun a => by cases a <;> exact measurable_const
  mem := fun a _ => by cases a <;> simp

private lemma risk_extremal (r : Rule) :
    risk extremalPop r = (1 / 2 : ℝ) * r.α false 0 + (1 / 2 : ℝ) * (1 - r.α true 1) := by
  unfold risk extremalPop Population.weight
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [integral_dirac_eq 0, integral_dirac_eq 1]
  ring

private lemma rate_extremal_false (r : Rule) : rate extremalPop r false = r.α false 0 := by
  unfold rate extremalPop
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact integral_dirac_eq 0 (r.α false)

private lemma rate_extremal_true (r : Rule) : rate extremalPop r true = r.α true 1 := by
  unfold rate extremalPop
  simp only [↓reduceIte]
  exact integral_dirac_eq 1 (r.α true)

private lemma risk_extremal_of_DP (r : Rule) (hDP : r.DP extremalPop) :
    risk extremalPop r = 1 / 2 := by
  have heq : r.α false 0 = r.α true 1 := by
    have := hDP
    unfold Rule.DP at this
    rwa [rate_extremal_false, rate_extremal_true] at this
  rw [risk_extremal, heq]
  ring

private lemma cost_extremal : cost extremalPop = 1 / 2 := by
  have hbayes_le : bayes extremalPop ≤ 0 := by
    unfold bayes
    calc sInf (risk extremalPop '' univ)
        ≤ risk extremalPop optRule := csInf_le (bddBelow_risk extremalPop) ⟨optRule, mem_univ _, rfl⟩
      _ = 0 := by
        rw [risk_extremal]
        simp [optRule]
  have hbayes : bayes extremalPop = 0 := le_antisymm hbayes_le (bayes_nonneg extremalPop)
  have hdp_ge : 1 / 2 ≤ bayesDP extremalPop := by
    unfold bayesDP
    refine le_csInf ⟨risk extremalPop halfRule, halfRule, halfRule_DP extremalPop, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_of_eq (risk_extremal_of_DP r hr).symm
  have hdp : bayesDP extremalPop = 1 / 2 := le_antisymm (bayesDP_le_half extremalPop) hdp_ge
  unfold cost
  linarith

/-- Complete proof of `Goal`: `IsLUB (range cost) (1 / 2)`. -/
theorem goal_true : Goal := by
  unfold Goal
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P, rfl⟩
    exact cost_le_half P
  · intro b hb
    exact hb ⟨extremalPop, cost_extremal⟩

end Boundless.Problems.Fair.DemographicParityCost

theorem BR.solution : Boundless.Problems.Fair.DemographicParityCost.Goal :=
  Boundless.Problems.Fair.DemographicParityCost.goal_true
