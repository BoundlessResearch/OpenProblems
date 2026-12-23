import Boundless.Problems.Fair.GeneralDeltaCostFunction
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open Boundless.Problems.Fair.DemographicParityCost
open Boundless.Problems.Fair.GeneralDeltaCostFunction

section Proof

private lemma weight_nonneg (P : Population) (a : Bool) : 0 ≤ P.weight a := by
  cases a
  · simp only [Population.weight, Bool.false_eq_true, ↓reduceIte]
    linarith [P.π_mem.2]
  · simp only [Population.weight, ↓reduceIte]
    exact P.π_mem.1

private lemma integrable_dirac_of_measurable {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    Integrable f (Measure.dirac x) := by
  refine Integrable.mono' (integrable_const ‖f x‖) hf.aestronglyMeasurable ?_
  rw [ae_dirac_iff (measurableSet_le hf.norm measurable_const)]

private lemma integral_twoPoint {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ t, f t ∂(twoPoint p) = (1 - p) * f 0 + p * f 1 := by
  unfold twoPoint
  have h0 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac 0) :=
    (integrable_dirac_of_measurable hf 0).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac 1) :=
    (integrable_dirac_of_measurable hf 1).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure]
  rw [integral_dirac' f 0 hf.stronglyMeasurable, integral_dirac' f 1 hf.stronglyMeasurable]
  rw [smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by linarith [hp.2]),
    ENNReal.toReal_ofReal hp.1]

private lemma riskIntegrand_measurable (r : Rule) (a : Bool) :
    Measurable (fun t : ℝ => r.α a t * (1 - t) + (1 - r.α a t) * t) :=
  ((r.meas a).mul (measurable_const.sub measurable_id)).add
    ((measurable_const.sub (r.meas a)).mul measurable_id)

private lemma rate_twoPoint {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    (r : Rule) (a : Bool) :
    rate P r a = (1 - p a) * r.α a 0 + p a * r.α a 1 := by
  unfold rate
  rw [hμ a]
  exact integral_twoPoint (hp a) (r.meas a)

private lemma groupRisk_twoPoint {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    (r : Rule) (a : Bool) :
    ∫ t, (r.α a t * (1 - t) + (1 - r.α a t) * t) ∂(P.μ a) =
      (1 - p a) * r.α a 0 + p a * (1 - r.α a 1) := by
  rw [hμ a, integral_twoPoint (hp a) (riskIntegrand_measurable r a)]
  ring

private lemma risk_twoPoint {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a)) (r : Rule) :
    risk P r = ∑ a : Bool, P.weight a * ((1 - p a) * r.α a 0 + p a * (1 - r.α a 1)) := by
  unfold risk
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [groupRisk_twoPoint hp hμ r a]

private lemma risk_twoPoint_nonneg {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a)) (r : Rule) :
    0 ≤ risk P r := by
  rw [risk_twoPoint hp hμ r]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg P a) ?_
  have h0 := r.mem a 0
  have h1 := r.mem a 1
  nlinarith [(hp a).1, (hp a).2, h0.1, h0.2, h1.1, h1.2]

private noncomputable def optRule : Rule where
  α _ t := if t = 1 then 1 else 0
  meas _ := Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  mem _ t := by
    by_cases h : t = 1 <;> simp [h]

private lemma bayes_twoPoint_eq_zero {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a)) :
    bayes P = 0 := by
  have hopt : risk P optRule = 0 := by
    rw [risk_twoPoint hp hμ optRule]
    simp [optRule]
  apply le_antisymm
  · refine csInf_le ?_ ⟨optRule, mem_univ _, hopt⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    exact risk_twoPoint_nonneg hp hμ r
  · refine le_csInf ⟨0, optRule, mem_univ _, hopt⟩ ?_
    rintro _ ⟨r, _, rfl⟩
    exact risk_twoPoint_nonneg hp hμ r

private lemma form_le_risk_of_DP {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    {r : Rule} (hr : r.DP P) :
    form P p (rate P r false) ≤ risk P r := by
  rw [risk_twoPoint hp hμ r]
  unfold form
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg P a)
  have hrate : (1 - p a) * r.α a 0 + p a * r.α a 1 = rate P r false := by
    cases a
    · exact (rate_twoPoint hp hμ r false).symm
    · exact (rate_twoPoint hp hμ r true).symm.trans hr.symm
  have h0 := r.mem a 0
  have h1 := r.mem a 1
  have hpa := hp a
  rw [abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hpa.1, hpa.2, hrate]

private lemma min_endpoints_le_form (P : Population) (p : Bool → ℝ) (t : ℝ) :
    min (form P p (p false)) (form P p (p true)) ≤ form P p t := by
  have hf : form P p (p false) = P.weight true * |p false - p true| := by
    simp [form]
  have ht : form P p (p true) = P.weight false * |p false - p true| := by
    simp [form, abs_sub_comm]
  have hft : form P p t = P.weight false * |t - p false| + P.weight true * |t - p true| := by
    simp [form]
    ring
  have htri : |p false - p true| ≤ |t - p false| + |t - p true| := by
    calc
      |p false - p true| = |(p false - t) + (t - p true)| := by ring_nf
      _ ≤ |p false - t| + |t - p true| := abs_add_le _ _
      _ = |t - p false| + |t - p true| := by rw [abs_sub_comm]
  rcases le_total (P.weight false) (P.weight true) with hle | hle
  · refine le_trans (min_le_right _ _) ?_
    rw [ht, hft]
    have h1 : P.weight false * |p false - p true| ≤
        P.weight false * (|t - p false| + |t - p true|) :=
      mul_le_mul_of_nonneg_left htri (weight_nonneg P false)
    have h2 : P.weight false * |t - p true| ≤ P.weight true * |t - p true| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    linarith
  · refine le_trans (min_le_left _ _) ?_
    rw [hf, hft]
    have h1 : P.weight true * |p false - p true| ≤
        P.weight true * (|t - p false| + |t - p true|) :=
      mul_le_mul_of_nonneg_left htri (weight_nonneg P true)
    have h2 : P.weight true * |t - p false| ≤ P.weight false * |t - p false| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    linarith

private noncomputable def uVal (pa t : ℝ) : ℝ :=
  if t ≤ pa then 0 else (t - pa) / (1 - pa)

private noncomputable def vVal (pa t : ℝ) : ℝ :=
  if t ≤ pa then (if pa = 0 then 1 else t / pa) else 1

private lemma uVal_mem {pa t : ℝ} (_hpa : pa ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    uVal pa t ∈ Icc (0 : ℝ) 1 := by
  unfold uVal
  split_ifs with h
  · constructor <;> norm_num
  · have hpos : 0 < 1 - pa := by linarith [ht.2]
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hpos)
    · exact (div_le_one hpos).mpr (by linarith [ht.2])

private lemma vVal_mem {pa t : ℝ} (hpa : pa ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    vVal pa t ∈ Icc (0 : ℝ) 1 := by
  unfold vVal
  split_ifs with h h0
  · constructor <;> norm_num
  · have hpos : 0 < pa := lt_of_le_of_ne hpa.1 (Ne.symm h0)
    constructor
    · exact div_nonneg ht.1 (le_of_lt hpos)
    · exact (div_le_one hpos).mpr h
  · constructor <;> norm_num

private noncomputable def ruleAt (p : Bool → ℝ) (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Rule where
  α a x := if x = 1 then vVal (p a) t else uVal (p a) t
  meas a := Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  mem a x := by
    by_cases hx : x = 1
    · simp only [hx, ↓reduceIte]; exact vVal_mem (hp a) ht
    · simp only [hx, ↓reduceIte]; exact uVal_mem (hp a) ht

private lemma rate_ruleAt {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : Bool) :
    rate P (ruleAt p hp t ht) a = t := by
  rw [rate_twoPoint hp hμ]
  simp only [ruleAt, zero_ne_one, ↓reduceIte, uVal, vVal]
  split_ifs with h h0
  · have ht0 : t = 0 := le_antisymm (by linarith) ht.1
    rw [h0, ht0]; ring
  · field_simp [h0]
    ring
  · have h1 : 1 - p a ≠ 0 := by linarith [ht.2]
    field_simp [h1]
    ring

private lemma ruleAt_DP {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ruleAt p hp t ht).DP P := by
  unfold Rule.DP
  rw [rate_ruleAt hp hμ ht false, rate_ruleAt hp hμ ht true]

private lemma risk_ruleAt {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    risk P (ruleAt p hp t ht) = form P p t := by
  rw [risk_twoPoint hp hμ]
  unfold form
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [ruleAt, zero_ne_one, ↓reduceIte, uVal, vVal]
  split_ifs with h h0
  · have ht0 : t = 0 := le_antisymm (by linarith) ht.1
    rw [h0, ht0]; simp
  · rw [abs_of_nonpos (by linarith)]
    field_simp [h0]
    ring
  · have h1 : 1 - p a ≠ 0 := by linarith [ht.2]
    rw [abs_of_pos (by linarith)]
    field_simp [h1]
    ring

private lemma bayesDP_le_form {P : Population} {p : Bool → ℝ}
    (hp : ∀ a, p a ∈ Icc (0 : ℝ) 1) (hμ : ∀ a, P.μ a = twoPoint (p a))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bayesDP P ≤ form P p t := by
  unfold bayesDP
  refine csInf_le ?_ ⟨ruleAt p hp t ht, ruleAt_DP hp hμ ht, risk_ruleAt hp hμ ht⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨r, _, rfl⟩
  exact risk_twoPoint_nonneg hp hμ r

/-- Complete proof of `Goal` for `CS-J-FAIR-0017`. -/
theorem goal_true : Boundless.Problems.Fair.GeneralDeltaCostFunction.Goal := by
  intro P p hp hμ
  unfold cost
  rw [bayes_twoPoint_eq_zero hp hμ, sub_zero]
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact bayesDP_le_form hp hμ (by constructor <;> norm_num)
    · exact bayesDP_le_form hp hμ (hp false)
    · exact bayesDP_le_form hp hμ (hp true)
    · exact bayesDP_le_form hp hμ (by constructor <;> norm_num)
  · have hne : (risk P '' {r | r.DP P}).Nonempty :=
      ⟨form P p 0, ruleAt p hp 0 (by constructor <;> norm_num),
        ruleAt_DP hp hμ (by constructor <;> norm_num),
        risk_ruleAt hp hμ (by constructor <;> norm_num)⟩
    refine le_csInf hne ?_
    rintro _ ⟨r, hr, rfl⟩
    calc
      min (min (form P p 0) (form P p (p false))) (min (form P p (p true)) (form P p 1))
          ≤ min (form P p (p false)) (form P p (p true)) :=
        le_min (le_trans (min_le_left _ _) (min_le_right _ _))
          (le_trans (min_le_right _ _) (min_le_left _ _))
      _ ≤ form P p (rate P r false) := min_endpoints_le_form P p (rate P r false)
      _ ≤ risk P r := form_le_risk_of_DP hp hμ hr

end Proof

namespace BR
theorem solution : Boundless.Problems.Fair.GeneralDeltaCostFunction.Goal := goal_true
end BR
