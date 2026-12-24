import Boundless.Problems.Fair.DpApproximateFairnessCost
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open Boundless.Problems.Fair.DemographicParityCost
open Boundless.Problems.Fair.DpApproximateFairnessCost

section Proof

open Classical

/-! ### Part 1: Integration against finitely supported probability measures -/

private lemma setIntegral_finset_eq_sum {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s : Finset ℝ) (f : ℝ → ℝ) :
    ∫ x in (↑s : Set ℝ), f x ∂μ = ∑ x ∈ s, μ.real {x} * f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Finset.sum_insert ha]
    have hdisj : Disjoint ({a} : Set ℝ) (↑s : Set ℝ) := by
      rw [Set.disjoint_singleton_left]
      exact ha
    have hint_a : IntegrableOn f {a} μ := integrableOn_singleton
    have hint_s : IntegrableOn f (↑s : Set ℝ) μ := by
      clear ih hdisj ha hint_a
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t _ iht =>
        rw [Finset.coe_insert, Set.insert_eq]
        exact integrableOn_singleton.union iht
    rw [Set.insert_eq, setIntegral_union hdisj s.measurableSet hint_a hint_s, ih,
      integral_singleton, smul_eq_mul]

private lemma integral_of_finset_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : Finset ℝ} (hs : μ (↑s : Set ℝ)ᶜ = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = ∑ x ∈ s, μ.real {x} * f x := by
  have h1 : ∫ x in (↑s : Set ℝ), f x ∂μ = ∫ x, f x ∂μ := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr hs] with x hx
    exact False.elim (hx.elim id)
  rw [← h1]
  exact setIntegral_finset_eq_sum s f

private lemma sum_finset_weight_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Finset ℝ} (hs : μ (↑s : Set ℝ)ᶜ = 0) :
    ∑ x ∈ s, μ.real {x} = 1 := by
  have h := integral_of_finset_support hs (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h
  exact h.symm

private lemma risk_eq_sum_groupRisk (P : Population) (r : Rule) :
    risk P r = (1 - P.π) * groupRisk P r false + P.π * groupRisk P r true := by
  unfold risk groupRisk Population.weight
  simp [Fintype.sum_bool]
  ring

private lemma rate_finset (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (r : Rule) (a : Bool) :
    rate P r a = ∑ x ∈ s a, (P.μ a).real {x} * r.α a x := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  unfold rate
  exact integral_of_finset_support (hs a) (r.α a)

private lemma groupRisk_finset (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (r : Rule) (a : Bool) :
    groupRisk P r a =
      (∑ x ∈ s a, (P.μ a).real {x} * x) +
      (∑ x ∈ s a, (P.μ a).real {x} * (1 - 2 * x) * r.α a x) := by
  have : IsProbabilityMeasure (P.μ a) := P.prob a
  unfold groupRisk
  rw [integral_of_finset_support (hs a)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma measurable_of_finset_indicator (A B : Finset ℝ) (θ : ℝ) :
    Measurable (fun x : ℝ => if x ∈ A then (1 : ℝ) else if x ∈ B then θ else 0) :=
  Measurable.ite A.measurableSet measurable_const
    (Measurable.ite B.measurableSet measurable_const measurable_const)

/-! ### Part 2: Finite-breakpoint Lagrangian dual and strong duality -/

private noncomputable def dualBase (P : Population) (s : Bool → Finset ℝ) : ℝ :=
  (1 - P.π) * (∑ x ∈ s false, (P.μ false).real {x} * x) +
  P.π * (∑ x ∈ s true, (P.μ true).real {x} * x)

private noncomputable def dualD (P : Population) (s : Bool → Finset ℝ) (lam : ℝ) : ℝ :=
  dualBase P s +
  (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lam)) +
  (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lam))

private noncomputable def dualG (P : Population) (s : Bool → Finset ℝ) (γ lam : ℝ) : ℝ :=
  dualD P s lam - |lam| * γ

private noncomputable def critSet (P : Population) (s : Bool → Finset ℝ) : Finset ℝ :=
  insert 0
    (((s false).image fun x => -((1 - P.π) * (1 - 2 * x))) ∪
     ((s true).image fun x => P.π * (1 - 2 * x)))

private lemma zero_mem_critSet (P : Population) (s : Bool → Finset ℝ) :
    (0 : ℝ) ∈ critSet P s :=
  Finset.mem_insert_self 0 _

private lemma critSet_nonempty (P : Population) (s : Bool → Finset ℝ) :
    (critSet P s).Nonempty :=
  ⟨0, zero_mem_critSet P s⟩

private lemma min_zero_le_mul_alpha {c α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    min 0 c ≤ c * α := by
  by_cases hc : c ≤ 0
  · rw [min_eq_right hc]
    nlinarith [hα.1, hα.2]
  · rw [min_eq_left (le_of_not_ge hc)]
    exact mul_nonneg (le_of_not_ge hc) hα.1

private lemma weak_duality (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ)
    {r : Rule} (hr : |rate P r false - rate P r true| ≤ γ) :
    dualG P s γ lam ≤ risk P r := by
  have h1 : lam * (rate P r false - rate P r true) ≤ |lam| * γ := by
    calc
      lam * (rate P r false - rate P r true)
          ≤ |lam * (rate P r false - rate P r true)| := le_abs_self _
      _ = |lam| * |rate P r false - rate P r true| := abs_mul _ _
      _ ≤ |lam| * γ := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hfalse :
      ∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lam) ≤
        (1 - P.π) * (∑ x ∈ s false, (P.μ false).real {x} * (1 - 2 * x) * r.α false x) +
        lam * rate P r false := by
    rw [rate_finset P hs r false, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw : 0 ≤ (P.μ false).real {x} := measureReal_nonneg
    have hm := mul_le_mul_of_nonneg_left
      (min_zero_le_mul_alpha (c := (1 - P.π) * (1 - 2 * x) + lam) (r.mem false x)) hw
    linarith [show (P.μ false).real {x} * (((1 - P.π) * (1 - 2 * x) + lam) * r.α false x) =
      (1 - P.π) * ((P.μ false).real {x} * (1 - 2 * x) * r.α false x) +
        lam * ((P.μ false).real {x} * r.α false x) by ring]
  have htrue :
      ∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lam) ≤
        P.π * (∑ x ∈ s true, (P.μ true).real {x} * (1 - 2 * x) * r.α true x) -
        lam * rate P r true := by
    rw [rate_finset P hs r true, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw : 0 ≤ (P.μ true).real {x} := measureReal_nonneg
    have hm := mul_le_mul_of_nonneg_left
      (min_zero_le_mul_alpha (c := P.π * (1 - 2 * x) - lam) (r.mem true x)) hw
    linarith [show (P.μ true).real {x} * ((P.π * (1 - 2 * x) - lam) * r.α true x) =
      P.π * ((P.μ true).real {x} * (1 - 2 * x) * r.α true x) -
        lam * ((P.μ true).real {x} * r.α true x) by ring]
  unfold dualG dualD dualBase
  rw [risk_eq_sum_groupRisk, groupRisk_finset P hs r false, groupRisk_finset P hs r true]
  linarith

private lemma dualD_affine_on_gap (P : Population) (s : Bool → Finset ℝ) {a b t : ℝ}
    (hab : a ≤ t) (htb : t ≤ b)
    (hgap : ∀ c ∈ critSet P s, c ≤ a ∨ b ≤ c) :
    ∃ m k : ℝ, dualD P s a = m * a + k ∧ dualD P s t = m * t + k ∧ dualD P s b = m * b + k := by
  have hfalse : ∀ x ∈ s false, ∃ m k : ℝ,
      min 0 ((1 - P.π) * (1 - 2 * x) + a) = m * a + k ∧
      min 0 ((1 - P.π) * (1 - 2 * x) + t) = m * t + k ∧
      min 0 ((1 - P.π) * (1 - 2 * x) + b) = m * b + k := by
    intro x hx
    have hmem : -((1 - P.π) * (1 - 2 * x)) ∈ critSet P s := by
      unfold critSet
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    rcases hgap _ hmem with hle | hge
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith)]; ring
    · refine ⟨1, (1 - P.π) * (1 - 2 * x), ?_, ?_, ?_⟩
      · rw [min_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
  have htrue : ∀ x ∈ s true, ∃ m k : ℝ,
      min 0 (P.π * (1 - 2 * x) - a) = m * a + k ∧
      min 0 (P.π * (1 - 2 * x) - t) = m * t + k ∧
      min 0 (P.π * (1 - 2 * x) - b) = m * b + k := by
    intro x hx
    have hmem : P.π * (1 - 2 * x) ∈ critSet P s := by
      unfold critSet
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    rcases hgap _ hmem with hle | hge
    · refine ⟨-1, P.π * (1 - 2 * x), ?_, ?_, ?_⟩
      · rw [min_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith)]; ring
  choose mf kf hfa hft hfb using hfalse
  choose mt kt hta htt htb' using htrue
  refine ⟨(∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * mf x hx else 0) +
      (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * mt x hx else 0),
    dualBase P s +
      (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * kf x hx else 0) +
      (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * kt x hx else 0), ?_, ?_, ?_⟩
  · unfold dualD
    have s1 : ∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + a) =
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * mf x hx else 0) * a +
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * kf x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, hfa x hx]; ring
    have s2 : ∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - a) =
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * mt x hx else 0) * a +
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * kt x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, hta x hx]; ring
    rw [s1, s2]; ring
  · unfold dualD
    have s1 : ∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + t) =
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * mf x hx else 0) * t +
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * kf x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, hft x hx]; ring
    have s2 : ∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - t) =
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * mt x hx else 0) * t +
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * kt x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, htt x hx]; ring
    rw [s1, s2]; ring
  · unfold dualD
    have s1 : ∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + b) =
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * mf x hx else 0) * b +
        (∑ x ∈ s false, if hx : x ∈ s false then (P.μ false).real {x} * kf x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, hfb x hx]; ring
    have s2 : ∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - b) =
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * mt x hx else 0) * b +
        (∑ x ∈ s true, if hx : x ∈ s true then (P.μ true).real {x} * kt x hx else 0) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hx, ↓reduceDIte, htb' x hx]; ring
    rw [s1, s2]; ring

private lemma dualG_le_max_critSet (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    dualG P s γ t ≤ (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) := by
  have : IsProbabilityMeasure (P.μ false) := P.prob false
  have : IsProbabilityMeasure (P.μ true) := P.prob true
  set Λ := critSet P s
  have hne : Λ.Nonempty := critSet_nonempty P s
  set lmin := Λ.min' hne
  set lmax := Λ.max' hne
  have hlmin_mem : lmin ∈ Λ := Finset.min'_mem Λ hne
  have hlmax_mem : lmax ∈ Λ := Finset.max'_mem Λ hne
  by_cases hlt : t < lmin
  · refine le_trans ?_ (Finset.le_sup' (dualG P s γ) hlmin_mem)
    have hlmin0 : lmin ≤ 0 := Finset.min'_le Λ 0 (zero_mem_critSet P s)
    have hf : ∀ x ∈ s false,
        min 0 ((1 - P.π) * (1 - 2 * x) + t) = (1 - P.π) * (1 - 2 * x) + t ∧
        min 0 ((1 - P.π) * (1 - 2 * x) + lmin) = (1 - P.π) * (1 - 2 * x) + lmin := by
      intro x hx
      have hmem : -((1 - P.π) * (1 - 2 * x)) ∈ Λ :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      have hle : lmin ≤ -((1 - P.π) * (1 - 2 * x)) := Finset.min'_le Λ _ hmem
      exact ⟨min_eq_right (by linarith), min_eq_right (by linarith)⟩
    have ht : ∀ x ∈ s true,
        min 0 (P.π * (1 - 2 * x) - t) = 0 ∧
        min 0 (P.π * (1 - 2 * x) - lmin) = 0 := by
      intro x hx
      have hmem : P.π * (1 - 2 * x) ∈ Λ :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      have hle : lmin ≤ P.π * (1 - 2 * x) := Finset.min'_le Λ _ hmem
      exact ⟨min_eq_left (by linarith), min_eq_left (by linarith)⟩
    have hdiff : dualG P s γ lmin - dualG P s γ t = (1 + γ) * (lmin - t) := by
      unfold dualG dualD
      have sf : (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lmin)) -
          (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + t)) =
          lmin - t := by
        rw [← Finset.sum_sub_distrib]
        calc
          ∑ x ∈ s false, ((P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lmin) -
              (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + t))
              = ∑ x ∈ s false, (P.μ false).real {x} * (lmin - t) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [(hf x hx).1, (hf x hx).2]; ring
          _ = (∑ x ∈ s false, (P.μ false).real {x}) * (lmin - t) := (Finset.sum_mul _ _ _).symm
          _ = lmin - t := by rw [sum_finset_weight_eq_one (hs false), one_mul]
      have st : (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lmin)) -
          (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - t)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [(ht x hx).1, (ht x hx).2]; ring
      rw [abs_of_nonpos hlmin0, abs_of_nonpos (by linarith)]
      linarith
    nlinarith
  · by_cases hgt : lmax < t
    · refine le_trans ?_ (Finset.le_sup' (dualG P s γ) hlmax_mem)
      have hlmax0 : 0 ≤ lmax := Finset.le_max' Λ 0 (zero_mem_critSet P s)
      have hf : ∀ x ∈ s false,
          min 0 ((1 - P.π) * (1 - 2 * x) + t) = 0 ∧
          min 0 ((1 - P.π) * (1 - 2 * x) + lmax) = 0 := by
        intro x hx
        have hmem : -((1 - P.π) * (1 - 2 * x)) ∈ Λ :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
        have hle : -((1 - P.π) * (1 - 2 * x)) ≤ lmax := Finset.le_max' Λ _ hmem
        exact ⟨min_eq_left (by linarith), min_eq_left (by linarith)⟩
      have ht : ∀ x ∈ s true,
          min 0 (P.π * (1 - 2 * x) - t) = P.π * (1 - 2 * x) - t ∧
          min 0 (P.π * (1 - 2 * x) - lmax) = P.π * (1 - 2 * x) - lmax := by
        intro x hx
        have hmem : P.π * (1 - 2 * x) ∈ Λ :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
        have hle : P.π * (1 - 2 * x) ≤ lmax := Finset.le_max' Λ _ hmem
        exact ⟨min_eq_right (by linarith), min_eq_right (by linarith)⟩
      have hdiff : dualG P s γ lmax - dualG P s γ t = (1 + γ) * (t - lmax) := by
        unfold dualG dualD
        have sf : (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lmax)) -
            (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + t)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [(hf x hx).1, (hf x hx).2]; ring
        have st : (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lmax)) -
            (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - t)) =
            t - lmax := by
          rw [← Finset.sum_sub_distrib]
          calc
            ∑ x ∈ s true, ((P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lmax) -
                (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - t))
                = ∑ x ∈ s true, (P.μ true).real {x} * (t - lmax) := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [(ht x hx).1, (ht x hx).2]; ring
            _ = (∑ x ∈ s true, (P.μ true).real {x}) * (t - lmax) := (Finset.sum_mul _ _ _).symm
            _ = t - lmax := by rw [sum_finset_weight_eq_one (hs true), one_mul]
        rw [abs_of_nonneg hlmax0, abs_of_nonneg (by linarith)]
        linarith
      nlinarith
    · have hlmin_le : lmin ≤ t := not_lt.mp hlt
      have ht_le_lmax : t ≤ lmax := not_lt.mp hgt
      have hL_ne : (Λ.filter (· ≤ t)).Nonempty := ⟨lmin, Finset.mem_filter.mpr ⟨hlmin_mem, hlmin_le⟩⟩
      have hR_ne : (Λ.filter (t ≤ ·)).Nonempty := ⟨lmax, Finset.mem_filter.mpr ⟨hlmax_mem, ht_le_lmax⟩⟩
      set a := (Λ.filter (· ≤ t)).max' hL_ne
      set b := (Λ.filter (t ≤ ·)).min' hR_ne
      have ha_mem : a ∈ Λ := (Finset.mem_filter.mp (Finset.max'_mem _ hL_ne)).1
      have ha_le : a ≤ t := (Finset.mem_filter.mp (Finset.max'_mem _ hL_ne)).2
      have hb_mem : b ∈ Λ := (Finset.mem_filter.mp (Finset.min'_mem _ hR_ne)).1
      have ht_le_b : t ≤ b := (Finset.mem_filter.mp (Finset.min'_mem _ hR_ne)).2
      have hgap : ∀ c ∈ Λ, c ≤ a ∨ b ≤ c := by
        intro c hc
        rcases le_total c t with hct | htc
        · exact Or.inl (Finset.le_max' _ c (Finset.mem_filter.mpr ⟨hc, hct⟩))
        · exact Or.inr (Finset.min'_le _ c (Finset.mem_filter.mpr ⟨hc, htc⟩))
      rcases dualD_affine_on_gap P s ha_le ht_le_b hgap with ⟨m, k, hDa, hDt, hDb⟩
      have hG_aff : ∃ m' k' : ℝ,
          dualG P s γ a = m' * a + k' ∧ dualG P s γ t = m' * t + k' ∧ dualG P s γ b = m' * b + k' := by
        rcases hgap 0 (zero_mem_critSet P s) with h0a | hb0
        · refine ⟨m - γ, k, ?_, ?_, ?_⟩
          · unfold dualG; rw [hDa, abs_of_nonneg h0a]; ring
          · unfold dualG; rw [hDt, abs_of_nonneg (le_trans h0a ha_le)]; ring
          · unfold dualG; rw [hDb, abs_of_nonneg (le_trans h0a (le_trans ha_le ht_le_b))]; ring
        · refine ⟨m + γ, k, ?_, ?_, ?_⟩
          · unfold dualG; rw [hDa, abs_of_nonpos (le_trans (le_trans ha_le ht_le_b) hb0)]; ring
          · unfold dualG; rw [hDt, abs_of_nonpos (le_trans ht_le_b hb0)]; ring
          · unfold dualG; rw [hDb, abs_of_nonpos hb0]; ring
      rcases hG_aff with ⟨m', k', hGa, hGt, hGb⟩
      have hle_max : dualG P s γ t ≤ max (dualG P s γ a) (dualG P s γ b) := by
        rw [hGa, hGt, hGb]
        rcases le_total m' 0 with hm | hm
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · exact le_trans (by nlinarith) (le_max_right _ _)
      exact le_trans hle_max (max_le (Finset.le_sup' _ ha_mem) (Finset.le_sup' _ hb_mem))

private lemma exists_small_step (Λ : Finset ℝ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Λ, y ≠ x → δ < |y - x| := by
  let S := (Λ.erase x).image fun y => |y - x|
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS / 2, ?_, ?_⟩
    · have hmem := Finset.min'_mem S hS
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
      have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
      have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyne)
      linarith
    · intro y hy hyne
      have hmem : |y - x| ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hyne, hy⟩)
      have hle : S.min' hS ≤ |y - x| := Finset.min'_le S _ hmem
      have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyne)
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy hyne
    exfalso
    exact hS ⟨|y - x|, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hyne, hy⟩)⟩

private noncomputable def rMin (P : Population) (s : Bool → Finset ℝ) (lam : ℝ) : ℝ :=
  (∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam < 0), (P.μ false).real {x}) -
  (∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0), (P.μ true).real {x})

private noncomputable def rMax (P : Population) (s : Bool → Finset ℝ) (lam : ℝ) : ℝ :=
  (∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam ≤ 0), (P.μ false).real {x}) -
  (∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam < 0), (P.μ true).real {x})

private lemma dualD_step_pos (P : Population) (s : Bool → Finset ℝ) (lam : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ y ∈ critSet P s, y ≠ lam → δ < |y - lam|) :
    dualD P s (lam + δ) - dualD P s lam = δ * rMin P s lam := by
  have sf :
      (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + (lam + δ))) -
      (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lam)) =
      δ * ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam < 0), (P.μ false).real {x} := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    set c := (1 - P.π) * (1 - 2 * x) + lam
    by_cases hc : c < 0
    · have hmem : -((1 - P.π) * (1 - 2 * x)) ∈ critSet P s :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      have hne : -((1 - P.π) * (1 - 2 * x)) ≠ lam := by intro heq; linarith
      have hdist := hsmall _ hmem hne
      have habs : |-((1 - P.π) * (1 - 2 * x)) - lam| = -c := by
        rw [show -((1 - P.π) * (1 - 2 * x)) - lam = -c by dsimp [c]; ring,
          abs_of_pos (by linarith)]
      have hcd : c + δ < 0 := by linarith
      simp only [hc, ↓reduceIte, show (1 - P.π) * (1 - 2 * x) + (lam + δ) = c + δ by dsimp [c]; ring,
        min_eq_right (le_of_lt hc), min_eq_right (le_of_lt hcd)]
      ring
    · have hc0 : 0 ≤ c := not_lt.mp hc
      simp only [hc, ↓reduceIte, show (1 - P.π) * (1 - 2 * x) + (lam + δ) = c + δ by dsimp [c]; ring,
        min_eq_left hc0, min_eq_left (by linarith : 0 ≤ c + δ)]
      ring
  have st :
      (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - (lam + δ))) -
      (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lam)) =
      -(δ * ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0), (P.μ true).real {x}) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    set c := P.π * (1 - 2 * x) - lam
    by_cases hc : c ≤ 0
    · simp only [hc, ↓reduceIte, show P.π * (1 - 2 * x) - (lam + δ) = c - δ by dsimp [c]; ring,
        min_eq_right hc, min_eq_right (by linarith : c - δ ≤ 0)]
      ring
    · have hc0 : 0 < c := not_le.mp hc
      have hmem : P.π * (1 - 2 * x) ∈ critSet P s :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      have hne : P.π * (1 - 2 * x) ≠ lam := by intro heq; linarith
      have hdist := hsmall _ hmem hne
      have habs : |P.π * (1 - 2 * x) - lam| = c := abs_of_pos hc0
      have hcd : 0 ≤ c - δ := by linarith
      simp only [hc, ↓reduceIte, show P.π * (1 - 2 * x) - (lam + δ) = c - δ by dsimp [c]; ring,
        min_eq_left (le_of_lt hc0), min_eq_left hcd]
      ring
  unfold dualD rMin
  linarith

private lemma dualD_step_neg (P : Population) (s : Bool → Finset ℝ) (lam : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ y ∈ critSet P s, y ≠ lam → δ < |y - lam|) :
    dualD P s (lam - δ) - dualD P s lam = -(δ * rMax P s lam) := by
  have sf :
      (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + (lam - δ))) -
      (∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lam)) =
      -(δ * ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam ≤ 0), (P.μ false).real {x}) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    set c := (1 - P.π) * (1 - 2 * x) + lam
    by_cases hc : c ≤ 0
    · simp only [hc, ↓reduceIte, show (1 - P.π) * (1 - 2 * x) + (lam - δ) = c - δ by dsimp [c]; ring,
        min_eq_right hc, min_eq_right (by linarith : c - δ ≤ 0)]
      ring
    · have hc0 : 0 < c := not_le.mp hc
      have hmem : -((1 - P.π) * (1 - 2 * x)) ∈ critSet P s :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      have hne : -((1 - P.π) * (1 - 2 * x)) ≠ lam := by intro heq; linarith
      have hdist := hsmall _ hmem hne
      have habs : |-((1 - P.π) * (1 - 2 * x)) - lam| = c := by
        rw [show -((1 - P.π) * (1 - 2 * x)) - lam = -c by dsimp [c]; ring, abs_neg, abs_of_pos hc0]
      have hcd : 0 ≤ c - δ := by linarith
      simp only [hc, ↓reduceIte, show (1 - P.π) * (1 - 2 * x) + (lam - δ) = c - δ by dsimp [c]; ring,
        min_eq_left (le_of_lt hc0), min_eq_left hcd]
      ring
  have st :
      (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - (lam - δ))) -
      (∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lam)) =
      δ * ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam < 0), (P.μ true).real {x} := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    set c := P.π * (1 - 2 * x) - lam
    by_cases hc : c < 0
    · have hmem : P.π * (1 - 2 * x) ∈ critSet P s :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      have hne : P.π * (1 - 2 * x) ≠ lam := by intro heq; linarith
      have hdist := hsmall _ hmem hne
      have habs : |P.π * (1 - 2 * x) - lam| = -c := abs_of_neg hc
      have hcd : c + δ < 0 := by linarith
      simp only [hc, ↓reduceIte, show P.π * (1 - 2 * x) - (lam - δ) = c + δ by dsimp [c]; ring,
        min_eq_right (le_of_lt hc), min_eq_right (le_of_lt hcd)]
      ring
    · have hc0 : 0 ≤ c := not_lt.mp hc
      simp only [hc, ↓reduceIte, show P.π * (1 - 2 * x) - (lam - δ) = c + δ by dsimp [c]; ring,
        min_eq_left hc0, min_eq_left (by linarith : 0 ≤ c + δ)]
      ring
  unfold dualD rMax
  linarith

private lemma exists_complementary_rule (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (lam z : ℝ)
    (hz1 : rMin P s lam ≤ z) (hz2 : z ≤ rMax P s lam) :
    ∃ r : Rule, rate P r false - rate P r true = z ∧
      risk P r + lam * z = dualD P s lam := by
  let A0m := (s false).filter fun x => (1 - P.π) * (1 - 2 * x) + lam < 0
  let A0e := (s false).filter fun x => (1 - P.π) * (1 - 2 * x) + lam = 0
  let A1m := (s true).filter fun x => P.π * (1 - 2 * x) - lam < 0
  let A1e := (s true).filter fun x => P.π * (1 - 2 * x) - lam = 0
  let θ : ℝ := if rMax P s lam = rMin P s lam then 0 else (z - rMin P s lam) / (rMax P s lam - rMin P s lam)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [θ]
    split_ifs with heq
    · constructor <;> norm_num
    · have hpos : 0 < rMax P s lam - rMin P s lam := sub_pos.mpr (lt_of_le_of_ne (le_trans hz1 hz2) (Ne.symm heq))
      exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
  let r : Rule := {
    α := fun a x => match a with
      | false => if x ∈ A0m then 1 else if x ∈ A0e then θ else 0
      | true  => if x ∈ A1m then 1 else if x ∈ A1e then 1 - θ else 0
    meas := fun a => by
      cases a
      · exact measurable_of_finset_indicator A0m A0e θ
      · exact measurable_of_finset_indicator A1m A1e (1 - θ)
    mem := fun a x => by
      cases a <;> dsimp only <;> split_ifs <;>
        first
        | exact ⟨by norm_num, by norm_num⟩
        | exact hθ
        | exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  }
  have hdiff_r : rMax P s lam - rMin P s lam =
      (∑ x ∈ A0e, (P.μ false).real {x}) + (∑ x ∈ A1e, (P.μ true).real {x}) := by
    unfold rMax rMin
    have h0 :
        (∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam ≤ 0), (P.μ false).real {x}) -
        (∑ x ∈ A0m, (P.μ false).real {x}) = ∑ x ∈ A0e, (P.μ false).real {x} := by
      have hunion : (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + lam ≤ 0) = A0m ∪ A0e := by
        ext x; simp only [A0m, A0e, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, le_of_lt_or_eq (by tauto)⟩
      have hdisj : Disjoint A0m A0e := by
        rw [Finset.disjoint_left]; intro x h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hunion, Finset.sum_union hdisj]; ring
    have h1 :
        (∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0), (P.μ true).real {x}) -
        (∑ x ∈ A1m, (P.μ true).real {x}) = ∑ x ∈ A1e, (P.μ true).real {x} := by
      have hunion : (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0) = A1m ∪ A1e := by
        ext x; simp only [A1m, A1e, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, le_of_lt_or_eq (by tauto)⟩
      have hdisj : Disjoint A1m A1e := by
        rw [Finset.disjoint_left]; intro x h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hunion, Finset.sum_union hdisj]; ring
    linarith
  have hrate0 : rate P r false =
      (∑ x ∈ A0m, (P.μ false).real {x}) + θ * (∑ x ∈ A0e, (P.μ false).real {x}) := by
    rw [rate_finset P hs r false, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only [r, A0m, A0e]
    simp only [Finset.mem_filter, hx, true_and]
    split_ifs with hlt heq
    · linarith
    · ring
    · ring
    · ring
  have hrate1 : rate P r true =
      (∑ x ∈ A1m, (P.μ true).real {x}) + (1 - θ) * (∑ x ∈ A1e, (P.μ true).real {x}) := by
    rw [rate_finset P hs r true, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only [r, A1m, A1e]
    simp only [Finset.mem_filter, hx, true_and]
    split_ifs with hlt heq
    · linarith
    · ring
    · ring
    · ring
  have hrate_diff : rate P r false - rate P r true = z := by
    have hsum1 :
        (∑ x ∈ A1m, (P.μ true).real {x}) + (∑ x ∈ A1e, (P.μ true).real {x}) =
        ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0), (P.μ true).real {x} := by
      have hunion : (s true).filter (fun x => P.π * (1 - 2 * x) - lam ≤ 0) = A1m ∪ A1e := by
        ext x; simp only [A1m, A1e, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, le_of_lt_or_eq (by tauto)⟩
      have hdisj : Disjoint A1m A1e := by
        rw [Finset.disjoint_left]; intro x h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hunion, Finset.sum_union hdisj]
    have hlin : rate P r false - rate P r true = rMin P s lam + θ * (rMax P s lam - rMin P s lam) := by
      rw [hrate0, hrate1, hdiff_r]
      unfold rMin
      linarith
    rw [hlin]
    dsimp only [θ]
    split_ifs with heq
    · linarith
    · have hne : rMax P s lam - rMin P s lam ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hne]
      ring
  refine ⟨r, hrate_diff, ?_⟩
  rw [← hrate_diff, risk_eq_sum_groupRisk, groupRisk_finset P hs r false, groupRisk_finset P hs r true,
    rate_finset P hs r false, rate_finset P hs r true]
  unfold dualD dualBase
  have h0 :
      (1 - P.π) * (∑ x ∈ s false, (P.μ false).real {x} * (1 - 2 * x) * r.α false x) +
      lam * (∑ x ∈ s false, (P.μ false).real {x} * r.α false x) =
      ∑ x ∈ s false, (P.μ false).real {x} * min 0 ((1 - P.π) * (1 - 2 * x) + lam) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only [r, A0m, A0e]
    simp only [Finset.mem_filter, hx, true_and]
    split_ifs with hlt heq
    · rw [min_eq_right (le_of_lt hlt)]; ring
    · rw [heq, min_self]; linear_combination ((P.μ false).real {x} * θ) * heq
    · rw [min_eq_left (le_of_not_ge fun h => by rcases lt_or_eq_of_le h with h1 | h2 <;> contradiction)]; ring
  have h1 :
      P.π * (∑ x ∈ s true, (P.μ true).real {x} * (1 - 2 * x) * r.α true x) -
      lam * (∑ x ∈ s true, (P.μ true).real {x} * r.α true x) =
      ∑ x ∈ s true, (P.μ true).real {x} * min 0 (P.π * (1 - 2 * x) - lam) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only [r, A1m, A1e]
    simp only [Finset.mem_filter, hx, true_and]
    split_ifs with hlt heq
    · rw [min_eq_right (le_of_lt hlt)]; ring
    · rw [heq, min_self]; linear_combination ((P.μ true).real {x} * (1 - θ)) * heq
    · rw [min_eq_left (le_of_not_ge fun h => by rcases lt_or_eq_of_le h with h1 | h2 <;> contradiction)]; ring
  linarith

private lemma bayesRelaxed_eq_sup_dual (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    bayesRelaxed P γ = (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) := by
  set Λ := critSet P s
  have hne : Λ.Nonempty := critSet_nonempty P s
  set M := Λ.sup' hne (dualG P s γ)
  rcases Finset.exists_mem_eq_sup' hne (dualG P s γ) with ⟨lam, hlam_mem, hlam_eq⟩
  have hmax : ∀ t : ℝ, dualG P s γ t ≤ dualG P s γ lam := fun t => by
    rw [← hlam_eq]; exact dualG_le_max_critSet P hs hγ t
  rcases exists_small_step Λ lam with ⟨δ, hδ, hsmall⟩
  have hpos_step : dualG P s γ (lam + δ) ≤ dualG P s γ lam := hmax (lam + δ)
  have hneg_step : dualG P s γ (lam - δ) ≤ dualG P s γ lam := hmax (lam - δ)
  have hd_pos := dualD_step_pos P s lam hδ hsmall
  have hd_neg := dualD_step_neg P s lam hδ hsmall
  have hz_exists : ∃ z : ℝ, rMin P s lam ≤ z ∧ z ≤ rMax P s lam ∧ |z| ≤ γ ∧ lam * z = |lam| * γ := by
    rcases lt_trichotomy lam 0 with hlt | heq | hgt
    · have h0ne : (0 : ℝ) ≠ lam := ne_of_gt (by linarith)
      have hdist0 : δ < |0 - lam| := hsmall 0 (zero_mem_critSet P s) h0ne
      rw [zero_sub, abs_neg, abs_of_neg hlt] at hdist0
      have h1 : rMin P s lam ≤ -γ := by
        unfold dualG at hpos_step
        rw [abs_of_neg hlt, abs_of_neg (by linarith : lam + δ < 0)] at hpos_step
        nlinarith
      have h2 : -γ ≤ rMax P s lam := by
        unfold dualG at hneg_step
        rw [abs_of_neg hlt, abs_of_neg (by linarith : lam - δ < 0)] at hneg_step
        nlinarith
      refine ⟨-γ, h1, h2, by rw [abs_neg, abs_of_nonneg hγ], by rw [abs_of_neg hlt]; ring⟩
    · subst heq
      have h1 : rMin P s 0 ≤ γ := by
        unfold dualG at hpos_step
        rw [zero_add, abs_zero, abs_of_pos hδ] at hpos_step
        rw [zero_add] at hd_pos
        nlinarith
      have h2 : -γ ≤ rMax P s 0 := by
        unfold dualG at hneg_step
        rw [zero_sub, abs_zero, abs_neg, abs_of_pos hδ] at hneg_step
        rw [zero_sub] at hd_neg
        nlinarith
      refine ⟨max (-γ) (rMin P s 0), le_max_right _ _, max_le h2 (by
        have : rMin P s 0 ≤ rMax P s 0 := by
          unfold rMin rMax
          have hsub0 : (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 < 0) ⊆
              (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 ≤ 0) :=
            fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩
          have hsub1 : (s true).filter (fun x => P.π * (1 - 2 * x) - 0 < 0) ⊆
              (s true).filter (fun x => P.π * (1 - 2 * x) - 0 ≤ 0) :=
            fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩
          have s0 : ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 < 0), (P.μ false).real {x} ≤
              ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 ≤ 0), (P.μ false).real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => measureReal_nonneg
          have s1 : ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - 0 < 0), (P.μ true).real {x} ≤
              ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - 0 ≤ 0), (P.μ true).real {x} :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => measureReal_nonneg
          linarith
        exact this), ?_, by simp⟩
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) h1⟩
    · have h0ne : (0 : ℝ) ≠ lam := ne_of_lt hgt
      have hdist0 : δ < |0 - lam| := hsmall 0 (zero_mem_critSet P s) h0ne
      rw [zero_sub, abs_neg, abs_of_pos hgt] at hdist0
      have h1 : rMin P s lam ≤ γ := by
        unfold dualG at hpos_step
        rw [abs_of_pos hgt, abs_of_pos (by linarith : 0 < lam + δ)] at hpos_step
        nlinarith
      have h2 : γ ≤ rMax P s lam := by
        unfold dualG at hneg_step
        rw [abs_of_pos hgt, abs_of_pos (by linarith : 0 < lam - δ)] at hneg_step
        nlinarith
      refine ⟨γ, h1, h2, by rw [abs_of_nonneg hγ], by rw [abs_of_pos hgt]⟩
  rcases hz_exists with ⟨z, hz1, hz2, hzγ, hlamz⟩
  rcases exists_complementary_rule P hs lam z hz1 hz2 with ⟨r, hr_diff, hr_risk⟩
  have hr_feas : |rate P r false - rate P r true| ≤ γ := by rw [hr_diff]; exact hzγ
  have hr_eq : risk P r = M := by
    change risk P r = Λ.sup' hne (dualG P s γ)
    rw [hlam_eq]; unfold dualG; linarith
  apply le_antisymm
  · refine csInf_le ?_ ⟨r, hr_feas, hr_eq⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨r', hr', rfl⟩
    change Λ.sup' hne (dualG P s γ) ≤ risk P r'
    rw [hlam_eq]
    exact weak_duality P hs hγ lam hr'
  · refine le_csInf ⟨M, r, hr_feas, hr_eq⟩ ?_
    rintro _ ⟨r', hr', rfl⟩
    change Λ.sup' hne (dualG P s γ) ≤ risk P r'
    rw [hlam_eq]
    exact weak_duality P hs hγ lam hr'

/-! ### Part 3: Unconstrained Bayes risk, optimal rates, and rate gap -/

private lemma groupRisk_min_eq (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (a : Bool) :
    sInf (range fun r' : Rule => groupRisk P r' a) =
      (∑ x ∈ s a, (P.μ a).real {x} * x) +
      (∑ x ∈ s a, (P.μ a).real {x} * min 0 (1 - 2 * x)) := by
  set val := (∑ x ∈ s a, (P.μ a).real {x} * x) +
    (∑ x ∈ s a, (P.μ a).real {x} * min 0 (1 - 2 * x))
  have hle : ∀ r : Rule, val ≤ groupRisk P r a := by
    intro r
    rw [groupRisk_finset P hs r a]
    refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
    have hw : 0 ≤ (P.μ a).real {x} := measureReal_nonneg
    have hm := mul_le_mul_of_nonneg_left (min_zero_le_mul_alpha (c := 1 - 2 * x) (r.mem a x)) hw
    linarith [show (P.μ a).real {x} * ((1 - 2 * x) * r.α a x) = (P.μ a).real {x} * (1 - 2 * x) * r.α a x by ring]
  let Am := (s a).filter fun x => 1 - 2 * x < 0
  let r0 : Rule := {
    α := fun _ x => if x ∈ Am then 1 else 0
    meas := fun _ => Measurable.ite Am.measurableSet measurable_const measurable_const
    mem := fun _ x => by split_ifs <;> (constructor <;> norm_num)
  }
  have hr0 : groupRisk P r0 a = val := by
    rw [groupRisk_finset P hs r0 a]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only [r0, Am]
    simp only [Finset.mem_filter, hx, true_and]
    split_ifs with hlt
    · rw [min_eq_right (le_of_lt hlt)]; ring
    · rw [min_eq_left (not_lt.mp hlt)]; ring
  apply le_antisymm
  · exact csInf_le ⟨val, by rintro _ ⟨r, rfl⟩; exact hle r⟩ ⟨r0, hr0⟩
  · exact le_csInf ⟨val, r0, hr0⟩ (by rintro _ ⟨r, rfl⟩; exact hle r)

private lemma bayes_eq_dualD_zero (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (hπ0 : 0 < P.π) (hπ1 : P.π < 1) :
    bayes P = dualD P s 0 := by
  have hle : ∀ r : Rule, dualD P s 0 ≤ risk P r := by
    intro r
    have hw := weak_duality P hs (by norm_num : (0 : ℝ) ≤ 2) 0
      (r := r) (by
        have h0 : rate P r false ∈ Icc (0 : ℝ) 1 := by
          rw [rate_finset P hs r false]
          have : IsProbabilityMeasure (P.μ false) := P.prob false
          refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (r.mem false x).1, ?_⟩
          calc
            ∑ x ∈ s false, (P.μ false).real {x} * r.α false x
                ≤ ∑ x ∈ s false, (P.μ false).real {x} * 1 :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (r.mem false x).2 measureReal_nonneg
            _ = 1 := by simp [sum_finset_weight_eq_one (hs false)]
        have h1 : rate P r true ∈ Icc (0 : ℝ) 1 := by
          rw [rate_finset P hs r true]
          have : IsProbabilityMeasure (P.μ true) := P.prob true
          refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (r.mem true x).1, ?_⟩
          calc
            ∑ x ∈ s true, (P.μ true).real {x} * r.α true x
                ≤ ∑ x ∈ s true, (P.μ true).real {x} * 1 :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (r.mem true x).2 measureReal_nonneg
            _ = 1 := by simp [sum_finset_weight_eq_one (hs true)]
        rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2])
    simpa [dualG] using hw
  have hsub : rMin P s 0 ≤ rMax P s 0 := by
    unfold rMin rMax
    have h0 : ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 < 0), (P.μ false).real {x} ≤
        ∑ x ∈ (s false).filter (fun x => (1 - P.π) * (1 - 2 * x) + 0 ≤ 0), (P.μ false).real {x} :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩)
        fun _ _ _ => measureReal_nonneg
    have h1 : ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - 0 < 0), (P.μ true).real {x} ≤
        ∑ x ∈ (s true).filter (fun x => P.π * (1 - 2 * x) - 0 ≤ 0), (P.μ true).real {x} :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩)
        fun _ _ _ => measureReal_nonneg
    linarith
  rcases exists_complementary_rule P hs 0 (rMin P s 0) le_rfl hsub with ⟨r0, _, hr0⟩
  simp only [zero_mul, add_zero] at hr0
  unfold bayes
  apply le_antisymm
  · exact csInf_le ⟨dualD P s 0, by rintro _ ⟨r, _, rfl⟩; exact hle r⟩ ⟨r0, mem_univ _, hr0⟩
  · exact le_csInf ⟨dualD P s 0, r0, mem_univ _, hr0⟩ (by rintro _ ⟨r, _, rfl⟩; exact hle r)

private noncomputable def optL (P : Population) (s : Bool → Finset ℝ) (a : Bool) : ℝ :=
  ∑ x ∈ (s a).filter (fun x => 1 - 2 * x < 0), (P.μ a).real {x}

private noncomputable def optU (P : Population) (s : Bool → Finset ℝ) (a : Bool) : ℝ :=
  ∑ x ∈ (s a).filter (fun x => 1 - 2 * x ≤ 0), (P.μ a).real {x}

private lemma optRates_eq_Icc (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) (a : Bool) :
    optRates P a = Icc (optL P s a) (optU P s a) := by
  ext t
  constructor
  · rintro ⟨r, hr_opt, rfl⟩
    rw [groupRisk_min_eq P hs a, groupRisk_finset P hs r a] at hr_opt
    have hterm : ∀ x ∈ s a, (P.μ a).real {x} * (1 - 2 * x) * r.α a x =
        (P.μ a).real {x} * min 0 (1 - 2 * x) := by
      have hsum_eq : ∑ x ∈ s a, ((P.μ a).real {x} * (1 - 2 * x) * r.α a x -
          (P.μ a).real {x} * min 0 (1 - 2 * x)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hnn : ∀ x ∈ s a, 0 ≤ (P.μ a).real {x} * (1 - 2 * x) * r.α a x -
          (P.μ a).real {x} * min 0 (1 - 2 * x) := by
        intro x _
        have hw : 0 ≤ (P.μ a).real {x} := measureReal_nonneg
        have hm := mul_le_mul_of_nonneg_left (min_zero_le_mul_alpha (c := 1 - 2 * x) (r.mem a x)) hw
        linarith [show (P.μ a).real {x} * ((1 - 2 * x) * r.α a x) =
          (P.μ a).real {x} * (1 - 2 * x) * r.α a x by ring]
      intro x hx
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq x hx
      linarith
    rw [rate_finset P hs r a]
    constructor
    · unfold optL
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x hx => ?_
      split_ifs with hlt
      · have heq := hterm x hx
        rw [min_eq_right (le_of_lt hlt)] at heq
        have hmul : (P.μ a).real {x} * (1 - 2 * x) * (r.α a x - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h1
        · rcases mul_eq_zero.mp h0 with hw0 | hc0
          · rw [hw0]; simp
          · linarith
        · have : r.α a x = 1 := by linarith
          rw [this, mul_one]
      · exact mul_nonneg measureReal_nonneg (r.mem a x).1
    · unfold optU
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x hx => ?_
      split_ifs with hle
      · exact mul_le_of_le_one_right measureReal_nonneg (r.mem a x).2
      · have hgt : 0 < 1 - 2 * x := not_le.mp hle
        have heq := hterm x hx
        rw [min_eq_left (le_of_lt hgt)] at heq
        have hmul : (P.μ a).real {x} * r.α a x * (1 - 2 * x) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hc0
        · rw [h0]
        · linarith
  · rintro ⟨ht1, ht2⟩
    let Am := (s a).filter fun x => 1 - 2 * x < 0
    let Ae := (s a).filter fun x => 1 - 2 * x = 0
    let θ : ℝ := if optU P s a = optL P s a then 0 else (t - optL P s a) / (optU P s a - optL P s a)
    have hθ : θ ∈ Icc (0 : ℝ) 1 := by
      dsimp only [θ]
      split_ifs with heq
      · constructor <;> norm_num
      · have hpos : 0 < optU P s a - optL P s a :=
          sub_pos.mpr (lt_of_le_of_ne (le_trans ht1 ht2) (Ne.symm heq))
        exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
    let r : Rule := {
      α := fun _ x => if x ∈ Am then 1 else if x ∈ Ae then θ else 0
      meas := fun _ => measurable_of_finset_indicator Am Ae θ
      mem := fun _ x => by
        split_ifs
        · exact ⟨by norm_num, by norm_num⟩
        · exact hθ
        · exact ⟨by norm_num, by norm_num⟩
    }
    have hdiff : optU P s a - optL P s a = ∑ x ∈ Ae, (P.μ a).real {x} := by
      unfold optU optL
      have hunion : (s a).filter (fun x => 1 - 2 * x ≤ 0) = Am ∪ Ae := by
        ext x; simp only [Am, Ae, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, le_of_lt_or_eq (by tauto)⟩
      have hdisj : Disjoint Am Ae := by
        rw [Finset.disjoint_left]; intro x h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [hunion, Finset.sum_union hdisj]; ring
    refine ⟨r, ?_, ?_⟩
    · rw [groupRisk_min_eq P hs a, groupRisk_finset P hs r a]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [r, Am, Ae]
      simp only [Finset.mem_filter, hx, true_and]
      split_ifs with hlt heq
      · rw [min_eq_right (le_of_lt hlt)]; ring
      · rw [heq, min_self]; ring
      · rw [min_eq_left (le_of_not_ge fun h => by rcases lt_or_eq_of_le h with h1 | h2 <;> contradiction)]; ring
    · rw [rate_finset P hs r a]
      have hrate : ∑ x ∈ s a, (P.μ a).real {x} * r.α a x =
          optL P s a + θ * (optU P s a - optL P s a) := by
        rw [hdiff, Finset.mul_sum]
        unfold optL
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp only [r, Am, Ae]
        simp only [Finset.mem_filter, hx, true_and]
        split_ifs with hlt heq
        · linarith
        · ring
        · ring
        · ring
      rw [hrate]
      dsimp only [θ]
      split_ifs with heq
      · linarith
      · have hne : optU P s a - optL P s a ≠ 0 := sub_ne_zero.mpr heq
        field_simp [hne]; ring

private lemma rateGap_eq_max (P : Population) {s : Bool → Finset ℝ}
    (hs : ∀ a, P.μ a (↑(s a) : Set ℝ)ᶜ = 0) :
    rateGap P = max 0 (max (optL P s false - optU P s true) (optL P s true - optU P s false)) := by
  set G := max 0 (max (optL P s false - optU P s true) (optL P s true - optU P s false))
  have hLU : ∀ a, optL P s a ≤ optU P s a := fun a =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩)
      fun _ _ _ => measureReal_nonneg
  have hle : ∀ d ∈ {d | ∃ t₀ ∈ optRates P false, ∃ t₁ ∈ optRates P true, d = |t₀ - t₁|}, G ≤ d := by
    rintro d ⟨t₀, ht₀, t₁, ht₁, rfl⟩
    rw [optRates_eq_Icc P hs false] at ht₀
    rw [optRates_eq_Icc P hs true] at ht₁
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith [ht₀.1, ht₁.2]) (le_abs_self (t₀ - t₁))
    · exact le_trans (by linarith [ht₁.1, ht₀.2]) (neg_le_abs (t₀ - t₁))
  have hmem : G ∈ {d | ∃ t₀ ∈ optRates P false, ∃ t₁ ∈ optRates P true, d = |t₀ - t₁|} := by
    change ∃ t₀ ∈ optRates P false, ∃ t₁ ∈ optRates P true, G = |t₀ - t₁|
    by_cases h1 : optU P s true < optL P s false
    · refine ⟨optL P s false, ?_, optU P s true, ?_, ?_⟩
      · rw [optRates_eq_Icc P hs false]; exact ⟨le_rfl, hLU false⟩
      · rw [optRates_eq_Icc P hs true]; exact ⟨hLU true, le_rfl⟩
      · have hG : G = optL P s false - optU P s true := by
          dsimp only [G]
          have hinner : max (optL P s false - optU P s true) (optL P s true - optU P s false) =
              optL P s false - optU P s true := max_eq_left (by linarith [hLU false, hLU true])
          rw [hinner, max_eq_right (by linarith)]
        rw [hG, abs_of_pos (by linarith)]
    · by_cases h2 : optU P s false < optL P s true
      · refine ⟨optU P s false, ?_, optL P s true, ?_, ?_⟩
        · rw [optRates_eq_Icc P hs false]; exact ⟨hLU false, le_rfl⟩
        · rw [optRates_eq_Icc P hs true]; exact ⟨le_rfl, hLU true⟩
        · have hG : G = optL P s true - optU P s false := by
            dsimp only [G]
            have hinner : max (optL P s false - optU P s true) (optL P s true - optU P s false) =
                optL P s true - optU P s false := max_eq_right (by linarith [hLU false, hLU true])
            rw [hinner, max_eq_right (by linarith)]
          rw [hG, abs_of_neg (by linarith)]; ring
      · set t := max (optL P s false) (optL P s true)
        refine ⟨t, ?_, t, ?_, ?_⟩
        · rw [optRates_eq_Icc P hs false]
          exact ⟨le_max_left _ _, max_le (hLU false) (not_lt.mp h2)⟩
        · rw [optRates_eq_Icc P hs true]
          exact ⟨le_max_right _ _, max_le (not_lt.mp h1) (hLU true)⟩
        · have hG : G = 0 := by
            dsimp only [G]
            rw [max_eq_left (max_le (by linarith) (by linarith))]
          rw [hG, sub_self, abs_zero]
  unfold rateGap
  exact le_antisymm (csInf_le ⟨G, hle⟩ hmem) (le_csInf ⟨G, hmem⟩ hle)

/-! ### Part 4: Finite maximum of affine functions is piecewise linear -/

private lemma piecewiseLinearOn_finset_sup_affine {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c d : ι → ℝ) {a b : ℝ} (hab : a ≤ b) :
    PiecewiseLinearOn (fun t => S.sup' hS fun i => c i * t + d i) a b := by
  let inters : Finset ℝ :=
    ((S ×ˢ S).filter fun p => c p.1 ≠ c p.2).image (fun p => (d p.2 - d p.1) / (c p.1 - c p.2))
  let B : Finset ℝ := insert a (insert b (inters.filter fun t => t ∈ Icc a b))
  have haB : a ∈ B := Finset.mem_insert_self a _
  have hbB : b ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hB_sub : ∀ t ∈ B, t ∈ Icc a b := by
    intro t ht
    simp only [B, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | rfl | ⟨_, hmem⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact hmem
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨a, haB⟩
  let n : ℕ := B.card - 1
  have hcard : B.card = n + 1 := (Nat.sub_add_cancel hB_pos).symm
  let e : Fin (n + 1) ↪o ℝ := B.orderEmbOfFin hcard
  have he_range : ∀ k : Fin (n + 1), e k ∈ B := fun k => Finset.orderEmbOfFin_mem B hcard k
  have he_min : e 0 = a := by
    apply le_antisymm
    · have ha_mem : a ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact haB
      rcases ha_mem with ⟨k, hk⟩
      rw [← hk]; exact e.monotone (Fin.zero_le k)
    · exact (hB_sub _ (he_range 0)).1
  have he_max : e (Fin.last n) = b := by
    apply le_antisymm
    · exact (hB_sub _ (he_range (Fin.last n))).2
    · have hb_mem : b ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hbB
      rcases hb_mem with ⟨k, hk⟩
      rw [← hk]; exact e.monotone (Fin.le_last k)
  refine ⟨n, e, he_min, he_max, e.monotone, ?_⟩
  intro i
  set xL := e i.castSucc
  set xR := e i.succ
  have hxLR : xL < xR := e.strictMono Fin.castSucc_lt_succ
  set mid := (xL + xR) / 2
  rcases Finset.exists_mem_eq_sup' hS (fun j => c j * mid + d j) with ⟨j0, hj0, hmid_eq⟩
  refine ⟨c j0, d j0, ?_⟩
  intro t ht
  apply le_antisymm
  · refine Finset.sup'_le hS _ fun j hj => ?_
    by_contra hgt
    push Not at hgt
    have hmid_le : c j * mid + d j ≤ c j0 * mid + d j0 := by
      rw [← hmid_eq]; exact Finset.le_sup' (fun k => c k * mid + d k) hj
    have hcne : c j0 ≠ c j := by
      intro heq
      rw [heq] at hgt hmid_le
      linarith
    set tstar := (d j - d j0) / (c j0 - c j)
    have htstar_mem : tstar ∈ inters := by
      refine Finset.mem_image.mpr ⟨(j0, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj0, hj⟩, hcne⟩, rfl⟩
    have hsub_mid : (c j0 - c j) * mid + (d j0 - d j) ≥ 0 := by linarith
    have hsub_t : (c j0 - c j) * t + (d j0 - d j) < 0 := by linarith
    have htstar_eq : (c j0 - c j) * tstar = d j - d j0 := by
      dsimp only [tstar]; field_simp [sub_ne_zero.mpr hcne]
    have htstar_open : xL < tstar ∧ tstar < xR := by
      have hmid_open : xL < mid ∧ mid < xR := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      rcases lt_or_gt_of_ne hcne with hclt | hcgt
      · have h1 : mid ≤ tstar := by nlinarith
        have h2 : tstar < t := by nlinarith
        exact ⟨lt_of_lt_of_le hmid_open.1 h1, lt_of_lt_of_le h2 ht.2⟩
      · have h1 : t < tstar := by nlinarith
        have h2 : tstar ≤ mid := by nlinarith
        exact ⟨lt_of_le_of_lt ht.1 h1, lt_of_le_of_lt h2 hmid_open.2⟩
    have htstar_Icc : tstar ∈ Icc a b :=
      ⟨le_trans (hB_sub xL (he_range i.castSucc)).1 (le_of_lt htstar_open.1),
       le_trans (le_of_lt htstar_open.2) (hB_sub xR (he_range i.succ)).2⟩
    have htstar_B : tstar ∈ B :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨htstar_mem, htstar_Icc⟩))
    have htstar_range : tstar ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact htstar_B
    rcases htstar_range with ⟨k, hk⟩
    have h1 : i.castSucc < k := e.strictMono.lt_iff_lt.mp (by rw [hk]; exact htstar_open.1)
    have h2 : k < i.succ := e.strictMono.lt_iff_lt.mp (by rw [hk]; exact htstar_open.2)
    have hval1 : i.val < k.val := h1
    have hval2 : k.val < i.val + 1 := h2
    omega
  · exact Finset.le_sup' (fun k => c k * t + d k) hj0

/-! ### Part 5: Complete proof of `Goal` -/

/-- Complete proof of `Goal` for `CS-J-FAIR-0030`. -/
theorem goal_true : Boundless.Problems.Fair.DpApproximateFairnessCost.Goal := by
  intro P hfin hπ0 hπ1
  choose s hs using hfin
  have hcost_eq : ∀ γ : ℝ, 0 ≤ γ →
      costRelaxed P γ = (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) - bayes P := by
    intro γ hγ
    unfold costRelaxed
    rw [bayesRelaxed_eq_sup_dual P hs hγ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. ConvexOn ℝ (Ici 0) (costRelaxed P)
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    simp only [smul_eq_mul]
    rw [hcost_eq x hx, hcost_eq y hy, hcost_eq (a * x + b * y) hxy]
    have hsup : (critSet P s).sup' (critSet_nonempty P s) (dualG P s (a * x + b * y)) ≤
        a * (critSet P s).sup' (critSet_nonempty P s) (dualG P s x) +
        b * (critSet P s).sup' (critSet_nonempty P s) (dualG P s y) := by
      refine Finset.sup'_le (critSet_nonempty P s) _ fun lam hlam => ?_
      have haff : dualG P s (a * x + b * y) lam = a * dualG P s x lam + b * dualG P s y lam := by
        unfold dualG
        calc
          dualD P s lam - |lam| * (a * x + b * y)
              = (a + b) * dualD P s lam - |lam| * (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (dualD P s lam - |lam| * x) + b * (dualD P s lam - |lam| * y) := by ring
      rw [haff]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (dualG P s x) hlam) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (dualG P s y) hlam) hb)
    have hsub : a * bayes P + b * bayes P = bayes P := by
      calc a * bayes P + b * bayes P = (a + b) * bayes P := by ring
      _ = bayes P := by rw [hab, one_mul]
    linarith
  · -- 2. AntitoneOn (costRelaxed P) (Ici 0)
    intro x hx y hy hxy
    rw [hcost_eq x hx, hcost_eq y hy]
    refine sub_le_sub_right (Finset.sup'_le (critSet_nonempty P s) _ fun lam hlam => ?_) _
    refine le_trans ?_ (Finset.le_sup' (dualG P s x) hlam)
    unfold dualG
    nlinarith [abs_nonneg lam]
  · -- 3. PiecewiseLinearOn (costRelaxed P) 0 1
    have hpl := piecewiseLinearOn_finset_sup_affine (critSet P s) (critSet_nonempty P s)
      (fun lam => -|lam|) (fun lam => dualD P s lam - bayes P) (by norm_num : (0 : ℝ) ≤ 1)
    rcases hpl with ⟨n, x, hx0, hxn, hmono, hcell⟩
    refine ⟨n, x, hx0, hxn, hmono, fun i => ?_⟩
    rcases hcell i with ⟨c, d, haff⟩
    refine ⟨c, d, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := by
      calc (0 : ℝ) = x 0 := hx0.symm
      _ ≤ x i.castSucc := hmono (Fin.zero_le _)
      _ ≤ t := ht.1
    rw [hcost_eq t ht0]
    have hshift :
        (critSet P s).sup' (critSet_nonempty P s) (dualG P s t) - bayes P =
        (critSet P s).sup' (critSet_nonempty P s) (fun lam => -|lam| * t + (dualD P s lam - bayes P)) := by
      apply le_antisymm
      · rw [sub_le_iff_le_add]
        refine Finset.sup'_le (critSet_nonempty P s) _ fun lam hlam => ?_
        have h1 := Finset.le_sup' (fun k => -|k| * t + (dualD P s k - bayes P)) hlam
        unfold dualG; linarith
      · refine Finset.sup'_le (critSet_nonempty P s) _ fun lam hlam => ?_
        have h1 := Finset.le_sup' (dualG P s t) hlam
        change dualD P s lam - |lam| * t ≤ (critSet P s).sup' (critSet_nonempty P s) (dualG P s t) at h1
        linarith
    rw [hshift]
    exact haff t ht
  · -- 4. costRelaxed P 0 = cost P
    unfold costRelaxed cost bayesRelaxed bayesDP
    congr 2
    ext r
    simp only [Rule.DP, abs_nonpos_iff, sub_eq_zero]
  · -- 5. ∀ γ ≥ 0, costRelaxed P γ = 0 ↔ rateGap P ≤ γ
    intro γ hγ
    rw [hcost_eq γ hγ, bayes_eq_dualD_zero P hs hπ0 hπ1, rateGap_eq_max P hs]
    have hrMin0 : rMin P s 0 = optL P s false - optU P s true := by
      unfold rMin optL optU
      congr 1
      · congr 1; ext x; simp only [Finset.mem_filter, add_zero]
        exact and_congr_right fun _ => mul_neg_iff.trans (by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h; linarith]
          · intro h; exact Or.inl ⟨by linarith, h⟩)
      · congr 1; ext x; simp only [Finset.mem_filter, sub_zero]
        exact and_congr_right fun _ => mul_nonpos_iff.trans (by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h; linarith]
          · intro h; exact Or.inl ⟨le_of_lt hπ0, h⟩)
    have hrMax0 : rMax P s 0 = optU P s false - optL P s true := by
      unfold rMax optL optU
      congr 1
      · congr 1; ext x; simp only [Finset.mem_filter, add_zero]
        exact and_congr_right fun _ => mul_nonpos_iff.trans (by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h; linarith]
          · intro h; exact Or.inl ⟨by linarith, h⟩)
      · congr 1; ext x; simp only [Finset.mem_filter, sub_zero]
        exact and_congr_right fun _ => mul_neg_iff.trans (by
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h; linarith]
          · intro h; exact Or.inl ⟨hπ0, h⟩)
    constructor
    · intro hzero
      have hsup_eq : (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) = dualD P s 0 := by
        linarith
      rcases exists_small_step (critSet P s) 0 with ⟨δ, hδ, hsmall⟩
      have h1 : dualG P s γ δ ≤ dualD P s 0 := by
        rw [← hsup_eq]; exact dualG_le_max_critSet P hs hγ δ
      have h2 : dualG P s γ (-δ) ≤ dualD P s 0 := by
        rw [← hsup_eq]; exact dualG_le_max_critSet P hs hγ (-δ)
      have hdp := dualD_step_pos P s 0 hδ hsmall
      have hdn := dualD_step_neg P s 0 hδ hsmall
      rw [zero_add, hrMin0] at hdp
      rw [zero_sub, hrMax0] at hdn
      unfold dualG at h1 h2
      rw [abs_of_pos hδ] at h1
      rw [abs_neg, abs_of_pos hδ] at h2
      refine max_le hγ (max_le ?_ ?_)
      · nlinarith
      · nlinarith
    · intro hgap
      have h1 : rMin P s 0 ≤ γ := by
        rw [hrMin0]
        exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hgap
      have h2 : -γ ≤ rMax P s 0 := by
        rw [hrMax0]
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hgap
        linarith
      have hsub : rMin P s 0 ≤ rMax P s 0 := by
        rw [hrMin0, hrMax0]
        have hL0 : optL P s false ≤ optU P s false :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩)
            fun _ _ _ => measureReal_nonneg
        have hL1 : optL P s true ≤ optU P s true :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, le_of_lt hx.2⟩)
            fun _ _ _ => measureReal_nonneg
        linarith
      set z := max (-γ) (rMin P s 0)
      have hz1 : rMin P s 0 ≤ z := le_max_right _ _
      have hz2 : z ≤ rMax P s 0 := max_le h2 hsub
      have hzγ : |z| ≤ γ := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) h1⟩
      rcases exists_complementary_rule P hs 0 z hz1 hz2 with ⟨r, hr_diff, hr_risk⟩
      simp only [zero_mul, add_zero] at hr_risk
      have hsup_le : (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) ≤ dualD P s 0 := by
        refine Finset.sup'_le (critSet_nonempty P s) _ fun lam _ => ?_
        rw [← hr_risk]
        exact weak_duality P hs hγ lam (by rw [hr_diff]; exact hzγ)
      have hle_sup : dualD P s 0 ≤ (critSet P s).sup' (critSet_nonempty P s) (dualG P s γ) := by
        have h0 := Finset.le_sup' (dualG P s γ) (zero_mem_critSet P s)
        simp only [dualG, abs_zero, zero_mul, sub_zero] at h0
        exact h0
      linarith

end Proof

theorem BR.solution : Boundless.Problems.Fair.DpApproximateFairnessCost.Goal := goal_true
