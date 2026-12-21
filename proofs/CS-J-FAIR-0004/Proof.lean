import Boundless.Problems.Fair.RiskControlBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Boundless.Problems.Fair.RiskControlBox

open MeasureTheory Set

section Results

/-- Pointwise Bayes-optimal decision rule `α_min(t) = 1_{t ≥ 1/2}`. -/
noncomputable def alphaMin (t : ℝ) : ℝ := by
  classical exact if (1 / 2 : ℝ) ≤ t then 1 else 0

lemma alphaMin_measurable : Measurable alphaMin := by
  classical
  unfold alphaMin
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma alphaMin_mem (t : ℝ) : alphaMin t ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold alphaMin
  split_ifs <;> simp

lemma alphaMin_integrand (t : ℝ) :
    alphaMin t * (1 - t) + (1 - alphaMin t) * t = min t (1 - t) := by
  classical
  unfold alphaMin
  split_ifs with h
  · have hle : 1 - t ≤ t := by linarith
    rw [min_eq_right hle]; ring
  · have hle : t ≤ 1 - t := by linarith
    rw [min_eq_left hle]; ring

lemma one_sub_alphaMin_integrand (t : ℝ) :
    (1 - alphaMin t) * (1 - t) + (1 - (1 - alphaMin t)) * t = 1 - min t (1 - t) := by
  have h := alphaMin_integrand t
  linarith

lemma integrand_bounds {α t : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    min t (1 - t) ≤ α * (1 - t) + (1 - α) * t ∧
      α * (1 - t) + (1 - α) * t ≤ 1 - min t (1 - t) := by
  rcases hα with ⟨hα0, hα1⟩
  rcases ht with ⟨ht0, ht1⟩
  by_cases h : t ≤ 1 - t
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · push Not at h
    rw [min_eq_right (le_of_lt h)]
    constructor <;> nlinarith

lemma ae_mem_Icc {k : ℕ} (P : Population k) (a : Fin k) :
    ∀ᵐ t ∂(P.μ a), t ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact P.supp a

lemma integrable_min {k : ℕ} (P : Population k) (a : Fin k) :
    Integrable (fun t : ℝ => min t (1 - t)) (P.μ a) := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_id.min (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc P a] with t ht
  rw [Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
  have h2 : min t (1 - t) ≤ 1 := le_trans (min_le_left _ _) ht.2
  constructor <;> linarith

lemma integrable_rule {k : ℕ} (P : Population k) (r : Rule k) (a : Fin k) :
    Integrable (fun t : ℝ => r.α a t * (1 - t) + (1 - r.α a t) * t) (P.μ a) := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  have hmeas : Measurable (fun t : ℝ => r.α a t * (1 - t) + (1 - r.α a t) * t) :=
    ((r.meas a).mul (measurable_const.sub measurable_id)).add
      ((measurable_const.sub (r.meas a)).mul measurable_id)
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc P a] with t ht
  rw [Real.norm_eq_abs, abs_le]
  have hb := integrand_bounds (r.mem a t) ht
  have h0 : 0 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
  constructor <;> linarith [hb.1, hb.2]

lemma groupRisk_mem_Icc {k : ℕ} (P : Population k) (r : Rule k) (a : Fin k) :
    groupRisk P r a ∈ Icc (bayesRisk P a) (1 - bayesRisk P a) := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  have h1 : bayesRisk P a ≤ groupRisk P r a := by
    unfold bayesRisk groupRisk
    apply integral_mono_ae (integrable_min P a) (integrable_rule P r a)
    filter_upwards [ae_mem_Icc P a] with t ht
    exact (integrand_bounds (r.mem a t) ht).1
  have h2 : groupRisk P r a ≤ 1 - bayesRisk P a := by
    have hconst : ∫ _t : ℝ, (1 : ℝ) ∂(P.μ a) = 1 := by simp
    have hsub : 1 - bayesRisk P a = ∫ t : ℝ, (1 - min t (1 - t)) ∂(P.μ a) := by
      unfold bayesRisk
      rw [integral_sub (integrable_const (1 : ℝ)) (integrable_min P a), hconst]
    rw [hsub]
    unfold groupRisk
    apply integral_mono_ae (integrable_rule P r a)
      ((integrable_const (1 : ℝ)).sub (integrable_min P a))
    filter_upwards [ae_mem_Icc P a] with t ht
    exact (integrand_bounds (r.mem a t) ht).2
  exact ⟨h1, h2⟩

/-- Bayes-optimal rule attaining `bayesRisk P a` simultaneously on every group. -/
noncomputable def bayesRule (k : ℕ) : Rule k where
  α := fun _ t => alphaMin t
  meas := fun _ => alphaMin_measurable
  mem := fun _ t => alphaMin_mem t

lemma groupRisk_bayesRule {k : ℕ} (P : Population k) (a : Fin k) :
    groupRisk P (bayesRule k) a = bayesRisk P a := by
  unfold groupRisk bayesRule bayesRisk
  simp only [alphaMin_integrand]

/-- Complete proof of `Goal`: achievable risk vectors form the exact box
`∏_a [bayesRisk P a, 1 - bayesRisk P a]`, and `bayesRule k` simultaneously attains every group's
Bayes risk while satisfying any feasible risk-control bound `b`. -/
theorem goal_proved : Goal := by
  intro k P
  constructor
  · ext v
    simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨r, rfl⟩ a
      exact groupRisk_mem_Icc P r a
    · intro hv
      let lam : Fin k → ℝ := fun a =>
        if (1 - bayesRisk P a) - bayesRisk P a = 0 then 0
        else (v a - bayesRisk P a) / ((1 - bayesRisk P a) - bayesRisk P a)
      have hlam : ∀ a, lam a ∈ Icc (0 : ℝ) 1 := by
        intro a
        dsimp only [lam]
        split_ifs with h0
        · exact ⟨le_refl 0, zero_le_one⟩
        · have hle : bayesRisk P a ≤ 1 - bayesRisk P a := le_trans (hv a).1 (hv a).2
          have hpos : 0 < (1 - bayesRisk P a) - bayesRisk P a :=
            lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm h0)
          constructor
          · exact div_nonneg (sub_nonneg.mpr (hv a).1) (le_of_lt hpos)
          · rw [div_le_one hpos]
            linarith [(hv a).2]
      let r : Rule k := {
        α := fun a t => (1 - lam a) * alphaMin t + lam a * (1 - alphaMin t)
        meas := fun a =>
          (measurable_const.mul alphaMin_measurable).add
            (measurable_const.mul (measurable_const.sub alphaMin_measurable))
        mem := fun a t => by
          have hl := hlam a
          have ha := alphaMin_mem t
          constructor <;> nlinarith [hl.1, hl.2, ha.1, ha.2]
      }
      refine ⟨r, ?_⟩
      ext a
      have : IsProbabilityMeasure (P.μ a) := P.prob a
      have hint : ∀ t : ℝ, r.α a t * (1 - t) + (1 - r.α a t) * t =
          (1 - lam a) * min t (1 - t) + lam a * (1 - min t (1 - t)) := by
        intro t
        have hmin := alphaMin_integrand t
        change ((1 - lam a) * alphaMin t + lam a * (1 - alphaMin t)) * (1 - t) +
          (1 - ((1 - lam a) * alphaMin t + lam a * (1 - alphaMin t))) * t = _
        rw [← hmin]; ring
      unfold groupRisk
      simp_rw [hint]
      have hminI := integrable_min P a
      have hmaxI : Integrable (fun t : ℝ => 1 - min t (1 - t)) (P.μ a) := (integrable_const (1 : ℝ)).sub hminI
      rw [integral_add (hminI.const_mul (1 - lam a)) (hmaxI.const_mul (lam a)),
        integral_const_mul, integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hminI]
      simp only [integral_const, smul_eq_mul, mul_one, probReal_univ]
      change (1 - lam a) * bayesRisk P a + lam a * (1 - bayesRisk P a) = v a
      dsimp only [lam]
      split_ifs with h0
      · have hveq : v a = bayesRisk P a := le_antisymm (by linarith [(hv a).2, h0]) (hv a).1
        linarith
      · field_simp [h0]
        ring
  · intro b ⟨r, hr⟩
    refine ⟨bayesRule k, fun a => ?_⟩
    rw [groupRisk_bayesRule]
    exact ⟨rfl, le_trans (groupRisk_mem_Icc P r a).1 (hr a)⟩

end Results

end Boundless.Problems.Fair.RiskControlBox

theorem BR.solution : Boundless.Problems.Fair.RiskControlBox.Goal :=
  Boundless.Problems.Fair.RiskControlBox.goal_proved
