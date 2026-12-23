import Boundless.Problems.Fair.FairnessDpJointMinimax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open Boundless.Problems.Fair.DemographicParityCost
open Boundless.Problems.Fair.FairnessDpJointMinimax

section Proof

private lemma rrPosterior_eq (p η : ℝ) :
    rrPosterior p η = 1 / 2 + (2 * p - 1) * (η - 1 / 2) := by
  unfold rrPosterior
  ring

private lemma measurable_rrPosterior (p : ℝ) : Measurable (rrPosterior p) := by
  unfold rrPosterior
  exact (measurable_const.mul measurable_id).add
    (measurable_const.mul (measurable_const.sub measurable_id))

private noncomputable def rrInv (p s : ℝ) : ℝ := 1 / 2 + (s - 1 / 2) / (2 * p - 1)

private lemma measurable_rrInv (p : ℝ) : Measurable (rrInv p) := by
  unfold rrInv
  exact measurable_const.add ((measurable_id.sub measurable_const).div_const (2 * p - 1))

private lemma rrInv_rrPosterior {p : ℝ} (hp : 2 * p - 1 ≠ 0) (η : ℝ) :
    rrInv p (rrPosterior p η) = η := by
  unfold rrInv rrPosterior
  field_simp [hp]
  ring

private def pullRule (p : ℝ) (r : Rule) : Rule where
  α a η := r.α a (rrPosterior p η)
  meas a := (r.meas a).comp (measurable_rrPosterior p)
  mem a η := r.mem a (rrPosterior p η)

private noncomputable def pushRule (p : ℝ) (r : Rule) : Rule where
  α a s := r.α a (rrInv p s)
  meas a := (r.meas a).comp (measurable_rrInv p)
  mem a s := r.mem a (rrInv p s)

private lemma pull_push_eq {p : ℝ} (hp : 2 * p - 1 ≠ 0) (r : Rule) :
    pullRule p (pushRule p r) = r := by
  cases r with
  | mk α meas mem =>
    simp only [pullRule, pushRule, Rule.mk.injEq]
    funext a η
    rw [rrInv_rrPosterior hp]

private def constRule (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : Rule where
  α _ _ := c
  meas _ := measurable_const
  mem _ _ := hc

private lemma weight_nonneg (P : Population) (a : Bool) : 0 ≤ P.weight a := by
  cases a
  · simp only [Population.weight, Bool.false_eq_true, ↓reduceIte]
    linarith [P.π_mem.2]
  · simp only [Population.weight, ↓reduceIte]
    exact P.π_mem.1

private lemma weight_sum (P : Population) : ∑ a : Bool, P.weight a = 1 := by
  simp [Population.weight]

private lemma ae_mem_Icc (P : Population) (a : Bool) :
    ∀ᵐ t ∂(P.μ a), t ∈ Icc (0 : ℝ) 1 :=
  mem_ae_iff.mpr (P.supp a)

private lemma riskIntegrand_measurable (r : Rule) (a : Bool) :
    Measurable (fun t : ℝ => r.α a t * (1 - t) + (1 - r.α a t) * t) :=
  ((r.meas a).mul (measurable_const.sub measurable_id)).add
    ((measurable_const.sub (r.meas a)).mul measurable_id)

private lemma riskIntegrand_mem_Icc (r : Rule) (a : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    r.α a t * (1 - t) + (1 - r.α a t) * t ∈ Icc (0 : ℝ) 1 := by
  have hα := r.mem a t
  constructor <;> nlinarith [hα.1, hα.2, ht.1, ht.2]

private lemma integrable_riskIntegrand (P : Population) (r : Rule) (a : Bool) :
    Integrable (fun t : ℝ => r.α a t * (1 - t) + (1 - r.α a t) * t) (P.μ a) := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  refine Integrable.mono' (integrable_const (1 : ℝ)) (riskIntegrand_measurable r a).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc P a] with t ht
  have hmem := riskIntegrand_mem_Icc r a ht
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

private lemma risk_nonneg (P : Population) (r : Rule) : 0 ≤ risk P r := by
  unfold risk
  refine Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg P a) ?_
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_Icc P a] with t ht
  exact (riskIntegrand_mem_Icc r a ht).1

private lemma rate_constRule (P : Population) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (a : Bool) :
    rate P (constRule c hc) a = c := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  simp [rate, constRule]

private lemma constRule_DP (P : Population) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    (constRule c hc).DP P := by
  unfold Rule.DP
  rw [rate_constRule, rate_constRule]

private lemma risk_constHalf (P : Population) :
    risk P (constRule (1 / 2) (by constructor <;> norm_num)) = 1 / 2 := by
  unfold risk
  have hterm : ∀ a : Bool,
      ∫ t, ((constRule (1 / 2) (by constructor <;> norm_num)).α a t * (1 - t) +
        (1 - (constRule (1 / 2) (by constructor <;> norm_num)).α a t) * t) ∂(P.μ a) = 1 / 2 := by
    intro a
    have : IsProbabilityMeasure (P.μ a) := P.prob a
    have hfun : (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) + (1 - 1 / 2) * t) = fun _ => (1 / 2 : ℝ) := by
      funext t; ring
    simp only [constRule, hfun, integral_const, probReal_univ, one_smul]
  simp_rw [hterm, ← Finset.sum_mul, weight_sum, one_mul]

private lemma rate_privatised {P Q : Population} {p : ℝ} (hQ : IsPrivatised P p Q)
    (r : Rule) (a : Bool) :
    rate Q r a = rate P (pullRule p r) a := by
  unfold rate pullRule
  rw [hQ.2 a]
  exact integral_map (measurable_rrPosterior p).aemeasurable (r.meas a).aestronglyMeasurable

private lemma dp_privatised_iff {P Q : Population} {p : ℝ} (hQ : IsPrivatised P p Q) (r : Rule) :
    r.DP Q ↔ (pullRule p r).DP P := by
  unfold Rule.DP
  rw [rate_privatised hQ r false, rate_privatised hQ r true]

private lemma risk_privatised {P Q : Population} {p : ℝ} (hQ : IsPrivatised P p Q) (r : Rule) :
    risk Q r = 1 / 2 + (2 * p - 1) * (risk P (pullRule p r) - 1 / 2) := by
  have hweight : ∀ a : Bool, Q.weight a = P.weight a := by
    intro a; cases a <;> simp [Population.weight, hQ.1]
  have hgroup : ∀ a : Bool,
      ∫ s, (r.α a s * (1 - s) + (1 - r.α a s) * s) ∂(Q.μ a) =
        1 / 2 + (2 * p - 1) *
          ((∫ η, ((pullRule p r).α a η * (1 - η) +
            (1 - (pullRule p r).α a η) * η) ∂(P.μ a)) - 1 / 2) := by
    intro a
    have : IsProbabilityMeasure (P.μ a) := P.prob a
    rw [hQ.2 a]
    rw [integral_map (measurable_rrPosterior p).aemeasurable
      (riskIntegrand_measurable r a).aestronglyMeasurable]
    have hpt : (fun η : ℝ => r.α a (rrPosterior p η) * (1 - rrPosterior p η) +
        (1 - r.α a (rrPosterior p η)) * rrPosterior p η) =
        fun η : ℝ => 1 / 2 + (2 * p - 1) *
          (((pullRule p r).α a η * (1 - η) + (1 - (pullRule p r).α a η) * η) - 1 / 2) := by
      funext η
      simp only [pullRule, rrPosterior]
      ring
    rw [hpt]
    have hint : Integrable (fun η : ℝ =>
        (pullRule p r).α a η * (1 - η) + (1 - (pullRule p r).α a η) * η) (P.μ a) :=
      integrable_riskIntegrand P (pullRule p r) a
    have hint_sub : Integrable (fun η : ℝ =>
        ((pullRule p r).α a η * (1 - η) + (1 - (pullRule p r).α a η) * η) - 1 / 2) (P.μ a) :=
      hint.sub (integrable_const _)
    rw [integral_add (integrable_const _) (hint_sub.const_mul _)]
    rw [integral_const_mul, integral_sub hint (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  unfold risk
  simp_rw [hweight, hgroup]
  have hsum :
      ∑ a : Bool, P.weight a *
        (1 / 2 + (2 * p - 1) *
          ((∫ η, ((pullRule p r).α a η * (1 - η) +
            (1 - (pullRule p r).α a η) * η) ∂(P.μ a)) - 1 / 2)) =
      (∑ a : Bool, P.weight a) * (1 / 2) +
        (2 * p - 1) *
          ((∑ a : Bool, P.weight a *
            ∫ η, ((pullRule p r).α a η * (1 - η) +
              (1 - (pullRule p r).α a η) * η) ∂(P.μ a)) -
            (∑ a : Bool, P.weight a) * (1 / 2)) := by
    simp
    ring
  rw [hsum, weight_sum]
  ring

private lemma sInf_affine_image {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S)
    {c : ℝ} (hc : 0 < c) :
    sInf ((fun x => 1 / 2 + c * (x - 1 / 2)) '' S) = 1 / 2 + c * (sInf S - 1 / 2) := by
  apply le_antisymm
  · have hle : ∀ x ∈ S, sInf ((fun y => 1 / 2 + c * (y - 1 / 2)) '' S) ≤ 1 / 2 + c * (x - 1 / 2) := by
      intro x hx
      refine csInf_le ?_ ⟨x, hx, rfl⟩
      rcases hbdd with ⟨m, hm⟩
      refine ⟨1 / 2 + c * (m - 1 / 2), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hmy : m ≤ y := hm hy
      nlinarith
    have hinf : (sInf ((fun y => 1 / 2 + c * (y - 1 / 2)) '' S) - 1 / 2) / c ≤ sInf S - 1 / 2 := by
      have h1 : (sInf ((fun y => 1 / 2 + c * (y - 1 / 2)) '' S) - 1 / 2) / c + 1 / 2 ≤ sInf S := by
        refine le_csInf hS fun x hx => ?_
        have hfx := hle x hx
        have h1 : (sInf ((fun y => 1 / 2 + c * (y - 1 / 2)) '' S) - 1 / 2) / c ≤ x - 1 / 2 :=
          (div_le_iff₀ hc).mpr (by nlinarith)
        linarith
      linarith
    have : c * ((sInf ((fun y => 1 / 2 + c * (y - 1 / 2)) '' S) - 1 / 2) / c) ≤ c * (sInf S - 1 / 2) :=
      mul_le_mul_of_nonneg_left hinf (le_of_lt hc)
    rw [mul_div_cancel₀ _ (ne_of_gt hc)] at this
    linarith
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : sInf S ≤ x := csInf_le hbdd hx
    nlinarith

private lemma bddBelow_risk_image (P : Population) (U : Set Rule) : BddBelow (risk P '' U) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, _, rfl⟩
  exact risk_nonneg P r

private lemma bayes_le_half (P : Population) : bayes P ≤ 1 / 2 := by
  unfold bayes
  have hmem : (1 / 2 : ℝ) ∈ risk P '' univ :=
    ⟨constRule (1 / 2) (by constructor <;> norm_num), mem_univ _, risk_constHalf P⟩
  exact csInf_le (bddBelow_risk_image P univ) hmem

private lemma cost_nonneg (P : Population) : 0 ≤ cost P := by
  unfold cost bayes bayesDP
  have hne : (risk P '' {r | r.DP P}).Nonempty :=
    ⟨risk P (constRule 0 (by constructor <;> norm_num)),
      constRule 0 (by constructor <;> norm_num),
      constRule_DP P 0 (by constructor <;> norm_num), rfl⟩
  have hsub : risk P '' {r | r.DP P} ⊆ risk P '' univ :=
    image_mono (subset_univ _)
  have hle : sInf (risk P '' univ) ≤ sInf (risk P '' {r | r.DP P}) :=
    csInf_le_csInf (bddBelow_risk_image P univ) hne hsub
  linarith

private lemma bayes_privatised_eq {P Q : Population} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hQ : IsPrivatised P p Q) :
    bayes Q = 1 / 2 + (2 * p - 1) * (bayes P - 1 / 2) := by
  by_cases hhalf : p = 1 / 2
  · subst hhalf
    have hconst : ∀ r : Rule, risk Q r = 1 / 2 := fun r => by
      rw [risk_privatised hQ r]; ring
    have hset : risk Q '' univ = {1 / 2} := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl⟩; exact hconst r
      · intro hx; exact ⟨constRule 0 (by constructor <;> norm_num), (hconst _).trans hx.symm⟩
    unfold bayes
    rw [hset, csInf_singleton]
    ring
  · have hc : 0 < 2 * p - 1 := by
      have : 1 / 2 < p := lt_of_le_of_ne hp (Ne.symm hhalf)
      linarith
    have hset : risk Q '' univ =
        (fun x => 1 / 2 + (2 * p - 1) * (x - 1 / 2)) '' (risk P '' univ) := by
      ext y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨risk P (pullRule p r), ⟨pullRule p r, rfl⟩, (risk_privatised hQ r).symm⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        refine ⟨pushRule p r, ?_⟩
        rw [risk_privatised hQ (pushRule p r), pull_push_eq (ne_of_gt hc)]
    have hne : (risk P '' univ).Nonempty :=
      ⟨risk P (constRule 0 (by constructor <;> norm_num)),
        constRule 0 (by constructor <;> norm_num), mem_univ _, rfl⟩
    unfold bayes
    rw [hset]
    exact sInf_affine_image hne (bddBelow_risk_image P univ) hc

private lemma bayesDP_privatised_eq {P Q : Population} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hQ : IsPrivatised P p Q) :
    bayesDP Q = 1 / 2 + (2 * p - 1) * (bayesDP P - 1 / 2) := by
  by_cases hhalf : p = 1 / 2
  · subst hhalf
    have hconst : ∀ r : Rule, risk Q r = 1 / 2 := fun r => by
      rw [risk_privatised hQ r]; ring
    have hset : risk Q '' {r | r.DP Q} = {1 / 2} := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨r, _, rfl⟩; exact hconst r
      · intro hx
        exact ⟨constRule 0 (by constructor <;> norm_num),
          constRule_DP Q 0 (by constructor <;> norm_num), (hconst _).trans hx.symm⟩
    unfold bayesDP
    rw [hset, csInf_singleton]
    ring
  · have hc : 0 < 2 * p - 1 := by
      have : 1 / 2 < p := lt_of_le_of_ne hp (Ne.symm hhalf)
      linarith
    have hset : risk Q '' {r | r.DP Q} =
        (fun x => 1 / 2 + (2 * p - 1) * (x - 1 / 2)) '' (risk P '' {r | r.DP P}) := by
      ext y
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨risk P (pullRule p r),
          ⟨pullRule p r, (dp_privatised_iff hQ r).mp hr, rfl⟩,
          (risk_privatised hQ r).symm⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        refine ⟨pushRule p r, ?_, ?_⟩
        · rw [dp_privatised_iff hQ (pushRule p r), pull_push_eq (ne_of_gt hc)]
          exact hr
        · rw [risk_privatised hQ (pushRule p r), pull_push_eq (ne_of_gt hc)]
    have hne : (risk P '' {r | r.DP P}).Nonempty :=
      ⟨risk P (constRule 0 (by constructor <;> norm_num)),
        constRule 0 (by constructor <;> norm_num),
        constRule_DP P 0 (by constructor <;> norm_num), rfl⟩
    unfold bayesDP
    rw [hset]
    exact sInf_affine_image hne (bddBelow_risk_image P {r | r.DP P}) hc

private lemma cost_privatised_eq {P Q : Population} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hQ : IsPrivatised P p Q) :
    cost Q = (2 * p - 1) * cost P := by
  unfold cost
  rw [bayesDP_privatised_eq hp hQ, bayes_privatised_eq hp hQ]
  ring

/-- Complete proof of `Goal` for `CS-J-FAIR-0015`. -/
theorem goal_true : Boundless.Problems.Fair.FairnessDpJointMinimax.Goal := by
  refine ⟨rrPosterior_eq, ?_⟩
  intro P p p' hp hpp' _ Q Q' hQ hQ'
  have hp' : 1 / 2 ≤ p' := le_trans hp hpp'
  rw [cost_privatised_eq hp hQ, cost_privatised_eq hp' hQ',
    bayes_privatised_eq hp hQ, bayes_privatised_eq hp' hQ']
  have hcost : 0 ≤ cost P := cost_nonneg P
  have hbayes : bayes P ≤ 1 / 2 := bayes_le_half P
  constructor <;> nlinarith

end Proof

namespace BR
theorem solution : Boundless.Problems.Fair.FairnessDpJointMinimax.Goal := goal_true
end BR
