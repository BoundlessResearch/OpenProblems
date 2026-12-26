import Boundless.Problems.Curated.HeilbronnTriangleExponent
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open Finset

namespace HeilbronnLowerProof

lemma sum_powerset_bernoulli {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      rw [hcard]
      have h1 : ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card + 1 - S.card) =
          (1 - p) * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        have hsub : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert a),
          p ^ S.card * (1 - p) ^ (s.card + 1 - S.card) =
          p * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hna : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hna]
          have hsub : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
          rw [hsub, pow_succ]
          ring
        · intro x hx y hy hxy
          have hx' : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          have hy' : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using
            congrArg (fun t => t.erase a) hxy
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

lemma sum_powerset_bernoulli_subset {α : Type*} [DecidableEq α]
    (U A : Finset α) (hA : A ⊆ U) (p : ℝ) :
    ∑ S ∈ U.powerset.filter (fun S => A ⊆ S),
      p ^ S.card * (1 - p) ^ (U.card - S.card) = p ^ A.card := by
  have hbij : (U.powerset.filter (fun S => A ⊆ S)) =
      (U \ A).powerset.image (fun T => A ∪ T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSU, hAS⟩
      refine ⟨S \ A, ?_, Finset.union_sdiff_of_subset hAS⟩
      exact Finset.sdiff_subset_sdiff hSU (Finset.Subset.refl A)
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset hA (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hbij, Finset.sum_image]
  · have hsum : ∑ T ∈ (U \ A).powerset,
        p ^ (A ∪ T).card * (1 - p) ^ (U.card - (A ∪ T).card) =
        p ^ A.card * ∑ T ∈ (U \ A).powerset,
          p ^ T.card * (1 - p) ^ ((U \ A).card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hdisj : Disjoint A T :=
        Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT) Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj]
      have hU : U.card = A.card + (U \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card hA
        omega
      have hsub : U.card - (A.card + T.card) = (U \ A).card - T.card := by omega
      rw [hsub, pow_add]
      ring
    rw [hsum, sum_powerset_bernoulli, mul_one]
  · intro x hx y hy hxy
    have hdx : Disjoint A x :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hx) Finset.disjoint_sdiff
    have hdy : Disjoint A y :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hy) Finset.disjoint_sdiff
    have hx' : (A ∪ x) \ A = x := Finset.union_sdiff_cancel_left hdx
    have hy' : (A ∪ y) \ A = y := Finset.union_sdiff_cancel_left hdy
    dsimp only at hxy
    rw [← hx', ← hy', hxy]

lemma exists_ge_bernoulli_expectation {α : Type*} [DecidableEq α]
    (U : Finset α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset α → ℝ) (B : ℝ)
    (hB : B ≤ ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * f S) :
    ∃ S ∈ U.powerset, B ≤ f S := by
  by_contra h
  push Not at h
  have hlt : ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * f S <
      ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * B := by
    have hne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
    have hle : ∀ S ∈ U.powerset,
        p ^ S.card * (1 - p) ^ (U.card - S.card) * f S ≤
        p ^ S.card * (1 - p) ^ (U.card - S.card) * B := by
      intro S hS
      have hw : 0 ≤ p ^ S.card * (1 - p) ^ (U.card - S.card) :=
        mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left (le_of_lt (h S hS)) hw
    have hex : ∃ S ∈ U.powerset,
        p ^ S.card * (1 - p) ^ (U.card - S.card) * f S <
        p ^ S.card * (1 - p) ^ (U.card - S.card) * B := by
      by_cases hpz : p = 0
      · refine ⟨∅, Finset.empty_mem_powerset U, ?_⟩
        subst hpz
        simp [h ∅ (Finset.empty_mem_powerset U)]
      · have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        refine ⟨U, Finset.mem_powerset_self U, ?_⟩
        have hw : 0 < p ^ U.card * (1 - p) ^ (U.card - U.card) := by
          simp [pow_pos hppos]
        exact mul_lt_mul_of_pos_left (h U (Finset.mem_powerset_self U)) hw
    exact Finset.sum_lt_sum hle hex
  have hsumB : ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * B = B := by
    rw [← Finset.sum_mul, sum_powerset_bernoulli, one_mul]
  linarith

def IsIndep {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (I : Finset α) : Prop :=
  ∀ e ∈ E, ¬ (e ⊆ I)

instance {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (I : Finset α) :
    Decidable (IsIndep E I) :=
  Finset.decidableDforallFinset

def indepSets {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ.filter (IsIndep E)

def alphaNum {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) : ℕ :=
  (indepSets E).sup Finset.card

lemma empty_mem_indepSets {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (h3 : ∀ e ∈ E, e.card = 3) :
    ∅ ∈ indepSets E := by
  simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, IsIndep]
  intro e he hsub
  have hc := h3 e he
  have h0 : e.card ≤ 0 := Finset.card_le_card hsub
  omega

lemma exists_indep_of_alphaNum {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (h3 : ∀ e ∈ E, e.card = 3) :
    ∃ I ∈ indepSets E, I.card = alphaNum E := by
  have hne : (indepSets E).Nonempty := ⟨∅, empty_mem_indepSets E h3⟩
  rcases Finset.exists_mem_eq_sup (indepSets E) hne Finset.card with ⟨I, hI, hEq⟩
  exact ⟨I, hI, hEq.symm⟩

lemma card_le_alphaNum {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) {I : Finset α} (hI : I ∈ indepSets E) :
    I.card ≤ alphaNum E :=
  Finset.le_sup (f := Finset.card) hI

lemma exists_indep_subset_remove_edges {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (h3 : ∀ e ∈ E, e.card = 3) (S : Finset α) :
    ∃ I ⊆ S, IsIndep E I ∧
      (S.card : ℝ) - ((E.filter (fun e => e ⊆ S)).card : ℝ) ≤ (I.card : ℝ) := by
  classical
  have hpick : ∀ e : Finset α, e ∈ E.filter (fun e => e ⊆ S) → ∃ x, x ∈ e := by
    intro e he
    have hc := h3 e (Finset.mem_filter.mp he).1
    exact Finset.card_pos.mp (by omega)
  let bad : Finset (Finset α) := E.filter (fun e => e ⊆ S)
  let kill : Finset α := bad.attach.image (fun e => (hpick e.1 e.2).choose)
  refine ⟨S \ kill, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he hsub
    have heS : e ⊆ S := hsub.trans Finset.sdiff_subset
    have hebad : e ∈ bad := Finset.mem_filter.mpr ⟨he, heS⟩
    let x := (hpick e hebad).choose
    have hx_e : x ∈ e := (hpick e hebad).choose_spec
    have hx_kill : x ∈ kill := Finset.mem_image.mpr ⟨⟨e, hebad⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub hx_e)).2 hx_kill
  · have hkill_le : kill.card ≤ bad.card := by
      calc kill.card ≤ bad.attach.card := Finset.card_image_le
        _ = bad.card := Finset.card_attach
    have hdiff : S.card ≤ (S \ kill).card + kill.card := by
      have h1 : S ⊆ (S \ kill) ∪ kill := by
        intro x hx
        by_cases hxk : x ∈ kill
        · exact Finset.mem_union_right _ hxk
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxk⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hcast : (S.card : ℝ) ≤ ((S \ kill).card : ℝ) + (bad.card : ℝ) := by
      exact_mod_cast (hdiff.trans (Nat.add_le_add_left hkill_le _))
    linarith

lemma three_mul_card_edges_le {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hdeg : ∀ v : α, (E.filter (fun e => v ∈ e)).card ≤ d) :
    3 * E.card ≤ Fintype.card α * d := by
  have h1 : 3 * E.card = ∑ e ∈ E, e.card := by
    rw [Finset.sum_congr rfl (fun e he => h3 e he), Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ e ∈ E, e.card = ∑ v : α, (E.filter (fun e => v ∈ e)).card := by
    calc ∑ e ∈ E, e.card
        = ∑ e ∈ E, ∑ v : α, if v ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp [Finset.sum_ite_mem]
      _ = ∑ v : α, ∑ e ∈ E, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ v : α, (E.filter (fun e => v ∈ e)).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, h2]
  calc ∑ v : α, (E.filter (fun e => v ∈ e)).card
      ≤ ∑ _v : α, d := Finset.sum_le_sum (fun v _ => hdeg v)
    _ = Fintype.card α * d := by simp [Finset.sum_const]

lemma alphaNum_alteration_lb {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (hd : 2 ≤ d)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hdeg : ∀ v : α, (E.filter (fun e => v ∈ e)).card ≤ d) :
    (Fintype.card α : ℝ) / (2 * Real.sqrt d) ≤ (alphaNum E : ℝ) := by
  let q : ℝ := 1 / Real.sqrt (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by linarith
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 * (d : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    exact div_le_one_of_le₀ h1 (le_of_lt (Real.sqrt_pos.mpr h2d_pos))
  let U : Finset α := Finset.univ
  have hUcard : U.card = Fintype.card α := Finset.card_univ
  have hEs : ∑ S ∈ U.powerset,
      q ^ S.card * (1 - q) ^ (U.card - S.card) * (S.card : ℝ) = q * (Fintype.card α : ℝ) := by
    have hstep : ∀ S ∈ U.powerset, (S.card : ℝ) = ∑ v ∈ U, if v ∈ S then (1 : ℝ) else 0 := by
      intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSU, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    calc ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) * (S.card : ℝ)
        = ∑ S ∈ U.powerset, ∑ v ∈ U,
            if v ∈ S then q ^ S.card * (1 - q) ^ (U.card - S.card) else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hstep S hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
      _ = ∑ v ∈ U, ∑ S ∈ U.powerset.filter (fun S => {v} ⊆ S),
            q ^ S.card * (1 - q) ^ (U.card - S.card) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext S
            simp
      _ = ∑ v ∈ U, q ^ ({v} : Finset α).card := by
            refine Finset.sum_congr rfl fun v hv => ?_
            exact sum_powerset_bernoulli_subset U {v} (Finset.singleton_subset_iff.mpr hv) q
      _ = q * (Fintype.card α : ℝ) := by
            simp [hUcard, mul_comm]
  have hEe : ∑ S ∈ U.powerset,
      q ^ S.card * (1 - q) ^ (U.card - S.card) *
        ((E.filter (fun e => e ⊆ S)).card : ℝ) = q ^ 3 * (E.card : ℝ) := by
    calc ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) *
          ((E.filter (fun e => e ⊆ S)).card : ℝ)
        = ∑ S ∈ U.powerset, ∑ e ∈ E,
            if e ⊆ S then q ^ S.card * (1 - q) ^ (U.card - S.card) else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> simp
      _ = ∑ e ∈ E, ∑ S ∈ U.powerset.filter (fun S => e ⊆ S),
            q ^ S.card * (1 - q) ^ (U.card - S.card) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter]
      _ = ∑ e ∈ E, q ^ e.card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            exact sum_powerset_bernoulli_subset U e (Finset.subset_univ e) q
      _ = ∑ e ∈ E, q ^ 3 := Finset.sum_congr rfl fun e he => by rw [h3 e he]
      _ = q ^ 3 * (E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hEbound : (E.card : ℝ) ≤ (Fintype.card α : ℝ) * (d : ℝ) / 3 := by
    have hnat : (3 : ℝ) * (E.card : ℝ) ≤ (Fintype.card α : ℝ) * (d : ℝ) := by
      exact_mod_cast three_mul_card_edges_le E d h3 hdeg
    linarith
  have hq2 : q ^ 2 = 1 / (2 * (d : ℝ)) := by
    dsimp [q]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h2d_pos)]
  have hq3 : q ^ 3 * (E.card : ℝ) ≤ q * (Fintype.card α : ℝ) / 6 := by
    have hq3_eq : q ^ 3 = q * q ^ 2 := by ring
    rw [hq3_eq, hq2]
    have hstep : q * (1 / (2 * (d : ℝ))) * (E.card : ℝ) ≤
        q * (1 / (2 * (d : ℝ))) * ((Fintype.card α : ℝ) * (d : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hEbound (by positivity)
    have hsimp : q * (1 / (2 * (d : ℝ))) * ((Fintype.card α : ℝ) * (d : ℝ) / 3) =
        q * (Fintype.card α : ℝ) / 6 := by
      field_simp [ne_of_gt hd_pos]
      ring
    linarith
  have hcomb : (5 / 6 : ℝ) * q * (Fintype.card α : ℝ) ≤
      ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) *
        ((S.card : ℝ) - ((E.filter (fun e => e ⊆ S)).card : ℝ)) := by
    have hsplit : ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) *
        ((S.card : ℝ) - ((E.filter (fun e => e ⊆ S)).card : ℝ)) =
        (∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) * (S.card : ℝ)) -
        (∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) *
          ((E.filter (fun e => e ⊆ S)).card : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hsplit, hEs, hEe]
    linarith
  rcases exists_ge_bernoulli_expectation U q (le_of_lt hq_pos) hq_le _ _ hcomb with ⟨S, _, hS⟩
  rcases exists_indep_subset_remove_edges E h3 S with ⟨I, _, hIind, hIcard⟩
  have hIalpha : (I.card : ℝ) ≤ (alphaNum E : ℝ) := by
    exact_mod_cast card_le_alphaNum E (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hIind⟩)
  have hconst : (1 / (2 * Real.sqrt (d : ℝ))) ≤ (5 / 6 : ℝ) * q := by
    dsimp [q]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq2 : Real.sqrt 2 ≤ 5 / 3 := by
      have : (2 : ℝ) ≤ (5 / 3 : ℝ) ^ 2 := by norm_num
      have h1 := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)] at h1
    have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsq2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have : 5 / 6 * (1 / (Real.sqrt 2 * Real.sqrt (d : ℝ))) * (2 * Real.sqrt (d : ℝ)) =
        (5 / 3) / Real.sqrt 2 := by
      field_simp [ne_of_gt hsqd, ne_of_gt hsq2p]
      ring
    rw [this, le_div_iff₀ hsq2p]
    linarith
  have hN0 : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  have hfinal : (Fintype.card α : ℝ) / (2 * Real.sqrt (d : ℝ)) ≤
      (5 / 6 : ℝ) * q * (Fintype.card α : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hconst hN0
    have h2 : (Fintype.card α : ℝ) / (2 * Real.sqrt (d : ℝ)) =
        1 / (2 * Real.sqrt (d : ℝ)) * (Fintype.card α : ℝ) := by ring
    linarith
  linarith

def shadow2 {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (I : Finset α) : Finset (Finset α) :=
  E.filter (fun e => (e ∩ I).card = 2)

noncomputable def Xv {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (δ : ℝ) (v : α) (I : Finset α) : ℝ :=
  if v ∈ I then Real.sqrt (d : ℝ)
  else ∑ e ∈ E.filter (fun e => v ∈ e),
    (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0)

noncomputable def Xtot {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (δ : ℝ) (I : Finset α) : ℝ :=
  ∑ v : α, Xv E d δ v I

lemma Xtot_le_claim1 {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hdeg : ∀ v : α, (E.filter (fun e => v ∈ e)).card ≤ d)
    (I : Finset α) :
    Xtot E d δ I ≤
      (Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (I.card : ℝ) + ((shadow2 E I).card : ℝ) := by
  unfold Xtot Xv
  have hsplit : ∑ v : α, (if v ∈ I then Real.sqrt (d : ℝ)
      else ∑ e ∈ E.filter (fun e => v ∈ e),
        (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0)) =
      Real.sqrt (d : ℝ) * (I.card : ℝ) +
      δ * (∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
        (((e.erase v) ∩ I).card : ℝ)) +
      (∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
        if e.erase v ⊆ I then (1 : ℝ) else 0) := by
    have hpart := (Finset.sum_sdiff (Finset.subset_univ I) (f := fun v : α =>
      if v ∈ I then Real.sqrt (d : ℝ)
      else ∑ e ∈ E.filter (fun e => v ∈ e),
        (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0))).symm
    rw [hpart]
    have hIn : ∑ v ∈ I, (if v ∈ I then Real.sqrt (d : ℝ)
        else ∑ e ∈ E.filter (fun e => v ∈ e),
          (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0)) =
        Real.sqrt (d : ℝ) * (I.card : ℝ) := by
      calc ∑ v ∈ I, _ = ∑ _v ∈ I, Real.sqrt (d : ℝ) :=
            Finset.sum_congr rfl fun v hv => by simp [hv]
        _ = Real.sqrt (d : ℝ) * (I.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hOut : ∑ v ∈ Finset.univ \ I, (if v ∈ I then Real.sqrt (d : ℝ)
        else ∑ e ∈ E.filter (fun e => v ∈ e),
          (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0)) =
        δ * (∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
          (((e.erase v) ∩ I).card : ℝ)) +
        (∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
          if e.erase v ⊆ I then (1 : ℝ) else 0) := by
      have h1 : ∀ v ∈ Finset.univ \ I,
          (if v ∈ I then Real.sqrt (d : ℝ)
           else ∑ e ∈ E.filter (fun e => v ∈ e),
             (δ * (((e.erase v) ∩ I).card : ℝ) + if e.erase v ⊆ I then (1 : ℝ) else 0)) =
          δ * (∑ e ∈ E.filter (fun e => v ∈ e), (((e.erase v) ∩ I).card : ℝ)) +
          (∑ e ∈ E.filter (fun e => v ∈ e), if e.erase v ⊆ I then (1 : ℝ) else 0) := by
        intro v hv
        have hnv : v ∉ I := (Finset.mem_sdiff.mp hv).2
        simp only [hnv, ite_false]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hIn, hOut]
    ring
  rw [hsplit]
  have hterm1 : ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
      (((e.erase v) ∩ I).card : ℝ) ≤ 2 * (d : ℝ) * (I.card : ℝ) := by
    have hnat : ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
        ((e.erase v) ∩ I).card ≤ 2 * d * I.card := by
      have hstep1 : ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
          ((e.erase v) ∩ I).card ≤
          ∑ v : α, ∑ e ∈ E, if v ∈ e then ((e.erase v) ∩ I).card else 0 := by
        calc ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e), ((e.erase v) ∩ I).card
            = ∑ v ∈ Finset.univ \ I, ∑ e ∈ E, if v ∈ e then ((e.erase v) ∩ I).card else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_filter]
          _ ≤ ∑ v : α, ∑ e ∈ E, if v ∈ e then ((e.erase v) ∩ I).card else 0 :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hstep2 : ∑ v : α, ∑ e ∈ E, (if v ∈ e then ((e.erase v) ∩ I).card else 0) =
          ∑ u ∈ I, ∑ e ∈ E.filter (fun e => u ∈ e), (e.erase u).card := by
        calc ∑ v : α, ∑ e ∈ E, (if v ∈ e then ((e.erase v) ∩ I).card else 0)
            = ∑ e ∈ E, ∑ v : α, if v ∈ e then ∑ u ∈ I, if u ∈ e.erase v then 1 else 0 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => ?_
                split_ifs
                · rw [Finset.sum_boole, Nat.cast_id]
                  congr 1
                  ext u
                  simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
                  tauto
                · rfl
          _ = ∑ e ∈ E, ∑ u ∈ I, ∑ v : α, if v ∈ e ∧ u ∈ e.erase v then 1 else 0 := by
                refine Finset.sum_congr rfl fun e _ => ?_
                trans (∑ v : α, ∑ u ∈ I, if v ∈ e ∧ u ∈ e.erase v then 1 else 0)
                · refine Finset.sum_congr rfl fun v _ => ?_
                  split_ifs with hv
                  · refine Finset.sum_congr rfl fun u _ => by simp [hv]
                  · simp [hv]
                · exact Finset.sum_comm
          _ = ∑ u ∈ I, ∑ e ∈ E, if u ∈ e then (e.erase u).card else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e _ => ?_
                by_cases hu : u ∈ e
                · simp only [hu, ite_true, Finset.sum_boole, Nat.cast_id]
                  congr 1
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  constructor
                  · rintro ⟨hv, hne, _⟩
                    exact ⟨Ne.symm hne, hv⟩
                  · rintro ⟨hne, hv⟩
                    exact ⟨hv, Ne.symm hne, hu⟩
                · simp only [hu, ite_false]
                  refine Finset.sum_eq_zero fun v _ => ?_
                  rw [ite_eq_right_iff]
                  intro ⟨_, h⟩
                  exact (hu (Finset.mem_of_mem_erase h)).elim
          _ = ∑ u ∈ I, ∑ e ∈ E.filter (fun e => u ∈ e), (e.erase u).card := by
                refine Finset.sum_congr rfl fun u _ => (Finset.sum_filter _ _).symm
      have hstep3 : ∑ u ∈ I, ∑ e ∈ E.filter (fun e => u ∈ e), (e.erase u).card ≤
          2 * d * I.card := by
        calc ∑ u ∈ I, ∑ e ∈ E.filter (fun e => u ∈ e), (e.erase u).card
            = ∑ u ∈ I, ∑ e ∈ E.filter (fun e => u ∈ e), 2 := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e he => ?_
                have hmem := Finset.mem_filter.mp he
                rw [Finset.card_erase_of_mem hmem.2, h3 e hmem.1]
          _ = ∑ u ∈ I, (E.filter (fun e => u ∈ e)).card * 2 := by
                refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ _u ∈ I, d * 2 :=
                Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right 2 (hdeg u)
          _ = 2 * d * I.card := by
                rw [Finset.sum_const, smul_eq_mul]
                ring
      exact (hstep1.trans_eq hstep2).trans hstep3
    exact_mod_cast hnat
  have hterm2 : ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
      (if e.erase v ⊆ I then (1 : ℝ) else 0) = ((shadow2 E I).card : ℝ) := by
    have hnat : ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
        (if e.erase v ⊆ I then 1 else 0) = (shadow2 E I).card := by
      calc ∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
            (if e.erase v ⊆ I then 1 else 0)
          = ∑ v ∈ Finset.univ \ I, ∑ e ∈ E,
              if v ∈ e ∧ e.erase v ⊆ I then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp_all
        _ = ∑ e ∈ E, ∑ v ∈ Finset.univ \ I,
              if v ∈ e ∧ e.erase v ⊆ I then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ E, if (e ∩ I).card = 2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hc : e.card = 3 := h3 e he
              by_cases h2 : (e ∩ I).card = 2
              · simp only [h2, ite_true]
                have hdiff_card : (e \ I).card = 1 := by
                  have := Finset.card_sdiff_add_card_inter e I
                  omega
                rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw⟩
                have hw_mem : w ∈ e \ I := by rw [hw]; exact Finset.mem_singleton_self w
                have hwe : w ∈ e := (Finset.mem_sdiff.mp hw_mem).1
                have hwI : w ∉ I := (Finset.mem_sdiff.mp hw_mem).2
                have herase : e.erase w ⊆ I := by
                  intro x hx
                  have hxe : x ∈ e := Finset.mem_of_mem_erase hx
                  have hxw : x ≠ w := Finset.ne_of_mem_erase hx
                  by_contra hxI
                  have hx_diff : x ∈ e \ I := Finset.mem_sdiff.mpr ⟨hxe, hxI⟩
                  rw [hw, Finset.mem_singleton] at hx_diff
                  exact hxw hx_diff
                rw [Finset.sum_eq_single w]
                · simp [hwe, herase]
                · intro v hv hvw
                  have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
                  have hne : ¬ (v ∈ e ∧ e.erase v ⊆ I) := by
                    rintro ⟨hve, _⟩
                    have : v ∈ e \ I := Finset.mem_sdiff.mpr ⟨hve, hvI⟩
                    rw [hw, Finset.mem_singleton] at this
                    exact hvw this
                  simp [hne]
                · intro hwn
                  exfalso
                  exact hwn (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwI⟩)
              · simp only [h2, ite_false]
                refine Finset.sum_eq_zero fun v hv => ?_
                have hvI : v ∉ I := (Finset.mem_sdiff.mp hv).2
                have hne : ¬ (v ∈ e ∧ e.erase v ⊆ I) := by
                  rintro ⟨hve, hsub⟩
                  have heq : e ∩ I = e.erase v := by
                    ext x
                    simp only [Finset.mem_inter, Finset.mem_erase]
                    constructor
                    · rintro ⟨hxe, hxI⟩
                      exact ⟨fun hxv => hvI (hxv ▸ hxI), hxe⟩
                    · rintro ⟨hxv, hxe⟩
                      exact ⟨hxe, hsub (Finset.mem_erase.mpr ⟨hxv, hxe⟩)⟩
                  have hcard2 : (e ∩ I).card = 2 := by
                    rw [heq, Finset.card_erase_of_mem hve, hc]
                  exact h2 hcard2
                simp [hne]
        _ = (shadow2 E I).card := by
              rw [shadow2, Finset.sum_boole, Nat.cast_id]
    have hnatR : (∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
        (if e.erase v ⊆ I then (1 : ℝ) else 0)) =
        ((∑ v ∈ Finset.univ \ I, ∑ e ∈ E.filter (fun e => v ∈ e),
          (if e.erase v ⊆ I then 1 else 0) : ℕ) : ℝ) := by
      simp [Nat.cast_sum]
    rw [hnatR, hnat]
  rw [hterm2]
  have hmul := mul_le_mul_of_nonneg_left hterm1 hδ
  linarith

lemma gibbs_shadow_bound {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (δ : ℝ)
    (h3 : ∀ e ∈ E, e.card = 3) :
    let W := ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ))
    δ * (∑ I ∈ indepSets E,
      (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) * ((shadow2 E I).card : ℝ)) ≤
      Real.log ((indepSets E).card : ℝ) := by
  intro W
  have hemp : ∅ ∈ indepSets E := empty_mem_indepSets E h3
  have hW_ge : 1 ≤ W := by
    have hterm : Real.exp (-δ * ((shadow2 E ∅).card : ℝ)) = 1 := by
      have : shadow2 E ∅ = ∅ := by
        ext e
        simp [shadow2]
      rw [this]
      simp
    calc (1 : ℝ) = Real.exp (-δ * ((shadow2 E ∅).card : ℝ)) := hterm.symm
      _ ≤ W := Finset.single_le_sum (fun I _ => le_of_lt (Real.exp_pos _)) hemp
  have hW_pos : 0 < W := by linarith
  have hK_pos : (0 : ℝ) < ((indepSets E).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, hemp⟩
  have hsum_p : ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W = 1 := by
    rw [← Finset.sum_div, div_self (ne_of_gt hW_pos)]
  have hstep : ∀ I ∈ indepSets E,
      (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) *
        (δ * ((shadow2 E I).card : ℝ) + Real.log W - Real.log ((indepSets E).card : ℝ)) ≤
      1 / ((indepSets E).card : ℝ) - Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W := by
    intro I _
    set pI : ℝ := Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W
    have hpI_pos : 0 < pI := div_pos (Real.exp_pos _) hW_pos
    have hx_pos : 0 < 1 / (pI * ((indepSets E).card : ℝ)) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hx_pos
    have hlog_eq : Real.log (1 / (pI * ((indepSets E).card : ℝ))) =
        δ * ((shadow2 E I).card : ℝ) + Real.log W - Real.log ((indepSets E).card : ℝ) := by
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hpI_pos) (ne_of_gt hK_pos)]
      dsimp [pI]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hW_pos), Real.log_exp]
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpI_pos)
    have hrhs : pI * (1 / (pI * ((indepSets E).card : ℝ)) - 1) =
        1 / ((indepSets E).card : ℝ) - pI := by
      field_simp [ne_of_gt hpI_pos, ne_of_gt hK_pos]
    linarith
  have hsum := Finset.sum_le_sum hstep
  have hlhs : ∑ I ∈ indepSets E, (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) *
      (δ * ((shadow2 E I).card : ℝ) + Real.log W - Real.log ((indepSets E).card : ℝ)) =
      δ * (∑ I ∈ indepSets E,
        (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) * ((shadow2 E I).card : ℝ)) +
      (Real.log W - Real.log ((indepSets E).card : ℝ)) := by
    have h1 : ∀ I ∈ indepSets E,
        (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) *
          (δ * ((shadow2 E I).card : ℝ) + Real.log W - Real.log ((indepSets E).card : ℝ)) =
        δ * ((Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) * ((shadow2 E I).card : ℝ)) +
        (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) *
          (Real.log W - Real.log ((indepSets E).card : ℝ)) := fun I _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_p, one_mul]
  have hrhs : ∑ I ∈ indepSets E,
      (1 / ((indepSets E).card : ℝ) - Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_p, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hK_pos]
    ring
  have hlogW : 0 ≤ Real.log W := Real.log_nonneg hW_ge
  linarith

lemma log_indepSets_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (hd : 2 ≤ d)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hdeg : ∀ v : α, (E.filter (fun e => v ∈ e)).card ≤ d)
    (hN : 2 * Real.sqrt (d : ℝ) ≤ (Fintype.card α : ℝ)) :
    Real.log ((indepSets E).card : ℝ) ≤
      (alphaNum E : ℝ) * (2 + Real.log (d : ℝ) / 2) := by
  set m : ℕ := alphaNum E
  set N : ℕ := Fintype.card α
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hm_lb : (N : ℝ) / (2 * Real.sqrt (d : ℝ)) ≤ (m : ℝ) :=
    alphaNum_alteration_lb E d hd h3 hdeg
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (2 * Real.sqrt (d : ℝ)) :=
      (one_le_div (by positivity)).mpr hN
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_leN : m ≤ N := by
    rcases exists_indep_of_alphaNum E h3 with ⟨I, _, hIm⟩
    have hm_eq : m = I.card := hIm.symm
    rw [hm_eq]
    exact Finset.card_le_univ I
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hm_leN)
  let x : ℝ := (m : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hN_pos
  have hx_le1 : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hm_leN)
  have hcount : ((indepSets E).card : ℝ) ≤ ((N : ℝ) / (m : ℝ)) ^ m * Real.exp (m : ℝ) := by
    have h1 : ((indepSets E).card : ℝ) ≤
        ∑ I ∈ indepSets E, x⁻¹ ^ m * x ^ I.card := by
      have hcard : ((indepSets E).card : ℝ) = ∑ _I ∈ indepSets E, (1 : ℝ) := by
        simp
      rw [hcard]
      refine Finset.sum_le_sum fun I hI => ?_
      have hIm : I.card ≤ m := card_le_alphaNum E hI
      have hpow : x ^ m ≤ x ^ I.card := pow_le_pow_of_le_one (le_of_lt hx_pos) hx_le1 hIm
      have hxm : 0 < x ^ m := pow_pos hx_pos m
      calc (1 : ℝ) = x⁻¹ ^ m * x ^ m := by
            rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hx_pos), one_pow]
        _ ≤ x⁻¹ ^ m * x ^ I.card := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : ∑ I ∈ indepSets E, x⁻¹ ^ m * x ^ I.card ≤
        x⁻¹ ^ m * ∑ I ∈ (Finset.univ : Finset α).powerset, x ^ I.card := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (le_of_lt hx_pos) _)
      intro I _
      exact Finset.mem_powerset.mpr (Finset.subset_univ I)
    have h3s : ∑ I ∈ (Finset.univ : Finset α).powerset, x ^ I.card = (1 + x) ^ N := by
      have hgen : ∀ (U : Finset α), ∑ I ∈ U.powerset, x ^ I.card = (1 + x) ^ U.card := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.sum_image]
            · have hsum : ∑ I ∈ s.powerset, x ^ (insert a I).card =
                  x * ∑ I ∈ s.powerset, x ^ I.card := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun I hI => ?_
                have hna : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
                rw [Finset.card_insert_of_notMem hna, pow_succ]
                ring
              rw [hsum, ih]
              ring
            · intro s1 hs1 s2 hs2 heq
              have h1' : a ∉ s1 := fun h => ha (Finset.mem_powerset.mp hs1 h)
              have h2' : a ∉ s2 := fun h => ha (Finset.mem_powerset.mp hs2 h)
              simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using
                congrArg (fun t => t.erase a) heq
          · rw [Finset.disjoint_left]
            intro S hS1 hS2
            rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
            exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
      simpa [Finset.card_univ] using hgen Finset.univ
    have h4 : (1 + x) ^ N ≤ Real.exp (m : ℝ) := by
      have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (1 + x) ^ N ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by linarith) hexp N
        _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (m : ℝ) := by
            congr 1
            dsimp [x]
            field_simp [ne_of_gt hN_pos]
    have hxinv : x⁻¹ = (N : ℝ) / (m : ℝ) := by
      dsimp [x]
      rw [inv_div]
    calc ((indepSets E).card : ℝ)
        ≤ x⁻¹ ^ m * (1 + x) ^ N := h1.trans (h2.trans_eq (by rw [h3s]))
      _ ≤ ((N : ℝ) / (m : ℝ)) ^ m * Real.exp (m : ℝ) := by
          rw [hxinv]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hK_pos : (0 : ℝ) < ((indepSets E).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨∅, empty_mem_indepSets E h3⟩
  have hlog := Real.log_le_log hK_pos hcount
  rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_pow, Real.log_exp] at hlog
  have hNm : (N : ℝ) / (m : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have := mul_le_mul_of_nonneg_right hm_lb (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (d : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hlogNm : Real.log ((N : ℝ) / (m : ℝ)) ≤ Real.log (2 * Real.sqrt (d : ℝ)) :=
    Real.log_le_log (div_pos hN_pos hm_pos) hNm
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog_rhs : Real.log (2 * Real.sqrt (d : ℝ)) ≤ 1 + Real.log (d : ℝ) / 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hsqd_pos), Real.log_sqrt (le_of_lt hd_pos)]
    linarith
  nlinarith

lemma prod_sum_disjoint_powerset {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α)
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (g : ι → Finset α → ℝ) :
    ∏ i ∈ s, ∑ T ∈ (A i).powerset, g i T =
      ∑ S ∈ (s.biUnion A).powerset, ∏ i ∈ s, g i (S ∩ A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hdisj_t : (t : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.subset_insert a t)
    rw [Finset.prod_insert ha, ih hdisj_t, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hdisj_a : Disjoint (A a) (t.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hbij : ((insert a t).biUnion A).powerset =
        ((A a).powerset ×ˢ (t.biUnion A).powerset).image (fun p => p.1 ∪ p.2) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_product, Finset.biUnion_insert]
      constructor
      · intro hS
        refine ⟨(S ∩ A a, S ∩ t.biUnion A), ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
          ?_⟩
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
      · rintro ⟨⟨T1, T2⟩, ⟨h1, h2⟩, rfl⟩
        exact Finset.union_subset_union h1 h2
    rw [hbij, Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun T1 hT1 => Finset.sum_congr rfl fun T2 hT2 => ?_
      rw [Finset.prod_insert ha]
      have h1 : (T1 ∪ T2) ∩ A a = T1 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT1)]
        have hd : Disjoint T2 (A a) :=
          Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT2) hdisj_a.symm
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty]
      rw [h1]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hdi : Disjoint T1 (A i) :=
        Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT1)
          (hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
            (fun h => ha (h ▸ hi)))
      have h2 : (T1 ∪ T2) ∩ A i = T2 ∩ A i := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdi,
          Finset.empty_union]
      rw [h2]
    · rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at hx hy
      have hdx2 : Disjoint x2 (A a) := Finset.disjoint_of_subset_left hx.2 hdisj_a.symm
      have hdy2 : Disjoint y2 (A a) := Finset.disjoint_of_subset_left hy.2 hdisj_a.symm
      have hdx1 : Disjoint x1 (t.biUnion A) := Finset.disjoint_of_subset_left hx.1 hdisj_a
      have hdy1 : Disjoint y1 (t.biUnion A) := Finset.disjoint_of_subset_left hy.1 hdisj_a
      have e1 : x1 = y1 := by
        have := congrArg (fun S => S ∩ A a) hxy
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx.1,
          Finset.inter_eq_left.mpr hy.1, Finset.disjoint_iff_inter_eq_empty.mp hdx2,
          Finset.disjoint_iff_inter_eq_empty.mp hdy2] using this
      have e2 : x2 = y2 := by
        have := congrArg (fun S => S ∩ t.biUnion A) hxy
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx.2,
          Finset.inter_eq_left.mpr hy.2, Finset.disjoint_iff_inter_eq_empty.mp hdx1,
          Finset.disjoint_iff_inter_eq_empty.mp hdy1] using this
      exact Prod.ext e1 e2

lemma sum_prod_linear_expectation {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α)
    (hdisj : (s : Set ι).PairwiseDisjoint A)
    (g h : ι → Finset α → ℝ)
    (hg : ∀ i ∈ s, 0 < ∑ T ∈ (A i).powerset, g i T) :
    ∑ S ∈ (s.biUnion A).powerset,
      (∏ i ∈ s, g i (S ∩ A i)) * (∑ i ∈ s, h i (S ∩ A i)) =
      (∏ i ∈ s, ∑ T ∈ (A i).powerset, g i T) *
        ∑ i ∈ s, (∑ T ∈ (A i).powerset, g i T * h i T) /
          (∑ T ∈ (A i).powerset, g i T) := by
  have hlhs : ∑ S ∈ (s.biUnion A).powerset,
      (∏ i ∈ s, g i (S ∩ A i)) * (∑ i ∈ s, h i (S ∩ A i)) =
      ∑ j ∈ s, ∑ S ∈ (s.biUnion A).powerset,
        ∏ i ∈ s, (if i = j then g i (S ∩ A i) * h i (S ∩ A i) else g i (S ∩ A i)) := by
    calc ∑ S ∈ (s.biUnion A).powerset,
          (∏ i ∈ s, g i (S ∩ A i)) * (∑ i ∈ s, h i (S ∩ A i))
        = ∑ S ∈ (s.biUnion A).powerset, ∑ j ∈ s,
            (∏ i ∈ s, g i (S ∩ A i)) * h j (S ∩ A j) := by
            refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
      _ = ∑ j ∈ s, ∑ S ∈ (s.biUnion A).powerset,
            (∏ i ∈ s, g i (S ∩ A i)) * h j (S ∩ A j) := Finset.sum_comm
      _ = ∑ j ∈ s, ∑ S ∈ (s.biUnion A).powerset,
            ∏ i ∈ s, (if i = j then g i (S ∩ A i) * h i (S ∩ A i) else g i (S ∩ A i)) := by
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj]
            simp only [ite_true]
            have hrest : ∏ i ∈ s.erase j,
                (if i = j then g i (S ∩ A i) * h i (S ∩ A i) else g i (S ∩ A i)) =
                ∏ i ∈ s.erase j, g i (S ∩ A i) :=
              Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
            rw [hrest]
            ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← prod_sum_disjoint_powerset s A hdisj
    (fun i T => if i = j then g i T * h i T else g i T)]
  rw [← Finset.mul_prod_erase s _ hj, ← Finset.mul_prod_erase s _ hj]
  simp only [ite_true]
  have hrest : ∏ i ∈ s.erase j, ∑ T ∈ (A i).powerset,
      (if i = j then g i T * h i T else g i T) =
      ∏ i ∈ s.erase j, ∑ T ∈ (A i).powerset, g i T :=
    Finset.prod_congr rfl fun i hi =>
      Finset.sum_congr rfl fun T _ => by simp [Finset.ne_of_mem_erase hi]
  rw [hrest]
  have hgj : ∑ T ∈ (A j).powerset, g j T ≠ 0 := ne_of_gt (hg j hj)
  field_simp [hgj]

lemma per_edge_ineq {α : Type*} [DecidableEq α]
    (ω : Finset α) (hω : ω.card ≤ 2) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (dx : α → ℕ) :
    let β := Real.exp (-δ)
    let g : Finset α → ℝ := fun T => (∏ x ∈ T, β ^ dx x) * (if T.card = 2 then β else 1)
    let gP : Finset α → ℝ := fun T => if T.card < 2 then ∏ x ∈ T, β ^ (dx x + 1) else 0
    let h : Finset α → ℝ := fun T => δ * (T.card : ℝ) + if T.card = 2 then 1 else 0
    let W := ∑ T ∈ ω.powerset, g T
    let WP := ∑ T ∈ ω.powerset, gP T
    0 < W ∧ 0 < WP ∧ Real.log (W / WP) / 2 ≤ (∑ T ∈ ω.powerset, g T * h T) / W := by
  intro β g gP h W WP
  have hβ_pos : 0 < β := Real.exp_pos (-δ)
  have hβ_le1 : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hβ_ge_half : 1 / 2 ≤ β := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    linarith
  have h1mβ : 1 - β ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
  have hg_nonneg : ∀ T, 0 ≤ g T := fun T => by
    dsimp [g]
    refine mul_nonneg (Finset.prod_nonneg fun x _ => pow_nonneg (le_of_lt hβ_pos) _) ?_
    split_ifs <;> linarith
  have hgP_nonneg : ∀ T, 0 ≤ gP T := fun T => by
    dsimp [gP]
    split_ifs
    · exact Finset.prod_nonneg fun x _ => pow_nonneg (le_of_lt hβ_pos) _
    · exact le_refl 0
  have hW_pos : 0 < W := by
    have h0 : (1 : ℝ) ≤ W := by
      have : g ∅ = 1 := by simp [g]
      rw [← this]
      exact Finset.single_le_sum (fun T _ => hg_nonneg T) (Finset.empty_mem_powerset ω)
    linarith
  have hWP_pos : 0 < WP := by
    have h0 : (1 : ℝ) ≤ WP := by
      have : gP ∅ = 1 := by simp [gP]
      rw [← this]
      exact Finset.single_le_sum (fun T _ => hgP_nonneg T) (Finset.empty_mem_powerset ω)
    linarith
  refine ⟨hW_pos, hWP_pos, ?_⟩
  have hcore : W ≤ 2 * WP ∧ W - WP ≤ ∑ T ∈ ω.powerset, g T * h T := by
    have hcase : ω.card = 0 ∨ ω.card = 1 ∨ ω.card = 2 := by omega
    rcases hcase with hc0 | hc1 | hc2
    · have hω0 : ω = ∅ := Finset.card_eq_zero.mp hc0
      subst hω0
      dsimp [W, WP, g, gP, h]
      simp
    · rcases Finset.card_eq_one.mp hc1 with ⟨x, rfl⟩
      set a : ℝ := β ^ dx x
      have ha0 : 0 ≤ a := pow_nonneg (le_of_lt hβ_pos) _
      have ha1 : a ≤ 1 := pow_le_one₀ (le_of_lt hβ_pos) hβ_le1
      have hpow : ({x} : Finset α).powerset = {∅, {x}} := by
        ext T
        simp [Finset.subset_singleton_iff]
      have hne : (∅ : Finset α) ≠ {x} := (Finset.singleton_ne_empty x).symm
      have hW_eq : W = 1 + a := by
        dsimp [W]
        rw [hpow, Finset.sum_pair hne]
        simp [g, a]
      have hWP_eq : WP = 1 + β * a := by
        dsimp [WP]
        rw [hpow, Finset.sum_pair hne]
        simp [gP, a, pow_succ, mul_comm]
      have hE_eq : ∑ T ∈ ({x} : Finset α).powerset, g T * h T = δ * a := by
        rw [hpow, Finset.sum_pair hne]
        simp [g, h, a]
        ring
      rw [hW_eq, hWP_eq, hE_eq]
      constructor <;> nlinarith
    · rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, rfl⟩
      set a : ℝ := β ^ dx x
      set b : ℝ := β ^ dx y
      have ha0 : 0 ≤ a := pow_nonneg (le_of_lt hβ_pos) _
      have hb0 : 0 ≤ b := pow_nonneg (le_of_lt hβ_pos) _
      have ha1 : a ≤ 1 := pow_le_one₀ (le_of_lt hβ_pos) hβ_le1
      have hb1 : b ≤ 1 := pow_le_one₀ (le_of_lt hβ_pos) hβ_le1
      have hpow : ({x, y} : Finset α).powerset = {∅, {x}, {y}, {x, y}} := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hT
          by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
          · right; right; right
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hz => by simpa using hT hz, fun hz => hz.elim (· ▸ hx) (· ▸ hy)⟩
          · right; left
            ext z; simp only [Finset.mem_singleton]
            exact ⟨fun hz => (by simpa using hT hz : z = x ∨ z = y).resolve_right
              (fun h => hy (h ▸ hz)), fun hz => hz ▸ hx⟩
          · right; right; left
            ext z; simp only [Finset.mem_singleton]
            exact ⟨fun hz => (by simpa using hT hz : z = x ∨ z = y).resolve_left
              (fun h => hx (h ▸ hz)), fun hz => hz ▸ hy⟩
          · left
            ext z; simp only [Finset.notMem_empty, iff_false]
            intro hz
            rcases (by simpa using hT hz : z = x ∨ z = y) with rfl | rfl
            · exact hx hz
            · exact hy hz
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      have hsum4 : ∀ f : Finset α → ℝ,
          ∑ T ∈ ({x, y} : Finset α).powerset, f T = f ∅ + f {x} + f {y} + f {x, y} := by
        intro f
        rw [hpow]
        have h1 : (∅ : Finset α) ∉ ({({x} : Finset α), {y}, {x, y}} : Finset (Finset α)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(Finset.singleton_ne_empty x).symm, (Finset.singleton_ne_empty y).symm,
            (Finset.insert_ne_empty x {y}).symm⟩
        have h2 : ({x} : Finset α) ∉ ({({y} : Finset α), {x, y}} : Finset (Finset α)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · intro heq
            have : x ∈ ({y} : Finset α) := by rw [← heq]; exact Finset.mem_singleton_self x
            exact hxy (Finset.mem_singleton.mp this)
          · intro heq
            have : y ∈ ({x} : Finset α) := by rw [heq]; simp
            exact hxy (Finset.mem_singleton.mp this).symm
        have h3' : ({y} : Finset α) ∉ ({({x, y} : Finset α)} : Finset (Finset α)) := by
          simp only [Finset.mem_singleton]
          intro heq
          have : x ∈ ({y} : Finset α) := by rw [heq]; simp
          exact hxy (Finset.mem_singleton.mp this)
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3',
          Finset.sum_singleton]
        ring
      have hpair_card : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
      have hW_eq : W = 1 + a + b + β * a * b := by
        dsimp [W]
        rw [hsum4]
        simp [g, hpair_card, Finset.prod_pair hxy, a, b]
        ring
      have hWP_eq : WP = 1 + β * a + β * b := by
        dsimp [WP]
        rw [hsum4]
        simp [gP, hpair_card, a, b, pow_succ]
        ring
      have hE_eq : ∑ T ∈ ({x, y} : Finset α).powerset, g T * h T =
          δ * (a + b) + (2 * δ + 1) * β * a * b := by
        rw [hsum4]
        simp [g, h, hpair_card, Finset.prod_pair hxy, a, b]
        ring
      rw [hW_eq, hWP_eq, hE_eq]
      constructor
      · have hab : a * b ≤ 1 := by nlinarith
        nlinarith
      · have hβab : 0 ≤ β * a * b := by positivity
        nlinarith
  have hlog : Real.log (W / WP) ≤ W / WP - 1 := Real.log_le_sub_one_of_pos (div_pos hW_pos hWP_pos)
  have hfrac : (W / WP - 1) / 2 ≤ (W - WP) / W := by
    have h1 : W / WP - 1 = (W - WP) / WP := by field_simp [ne_of_gt hWP_pos]
    rw [h1]
    have hWP_le : WP ≤ W := by
      refine Finset.sum_le_sum fun T _ => ?_
      dsimp [gP, g]
      split_ifs with hlt heq
      · omega
      · rw [mul_one]
        have hprod : ∀ U : Finset α, ∏ x ∈ U, β ^ (dx x + 1) ≤ ∏ x ∈ U, β ^ dx x := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, pow_succ]
            have h1 : β ^ dx a * β ≤ β ^ dx a := by nlinarith [pow_nonneg (le_of_lt hβ_pos) (dx a)]
            have h2 : 0 ≤ ∏ x ∈ s, β ^ (dx x + 1) :=
              Finset.prod_nonneg fun x _ => pow_nonneg (le_of_lt hβ_pos) _
            have h3' : 0 ≤ β ^ dx a := pow_nonneg (le_of_lt hβ_pos) _
            nlinarith
        exact hprod T
      · exact mul_nonneg (Finset.prod_nonneg fun x _ => pow_nonneg (le_of_lt hβ_pos) _)
          (le_of_lt hβ_pos)
      · exact mul_nonneg (Finset.prod_nonneg fun x _ => pow_nonneg (le_of_lt hβ_pos) _)
          (by norm_num)
    have h2 : (W - WP) / WP / 2 = (W - WP) / (2 * WP) := by ring
    rw [h2]
    exact div_le_div_of_nonneg_left (by linarith) hW_pos hcore.1
  have hfinal : (W - WP) / W ≤ (∑ T ∈ ω.powerset, g T * h T) / W :=
    div_le_div_of_nonneg_right hcore.2 (le_of_lt hW_pos)
  linarith

lemma p_tradeoff_bound (d : ℕ) (hd : 4096 ≤ d) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (d : ℝ) / 16 ≤
      p * Real.sqrt (d : ℝ) + (1 - p) * Real.log ((1 - p) / p) / 2 := by
  have hd_real : (4096 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsqd : (64 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h : (64 : ℝ) ^ 2 ≤ (d : ℝ) := by linarith
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)] at this
  have hqqd : (8 : ℝ) ≤ Real.sqrt (Real.sqrt (d : ℝ)) := by
    have h : (8 : ℝ) ^ 2 ≤ Real.sqrt (d : ℝ) := by linarith
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at this
  have hlogd_eq : Real.log (d : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (d : ℝ))) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (le_of_lt hd_pos)]
    ring
  have hlogd_le_qq : Real.log (d : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (d : ℝ)) := by
    rw [hlogd_eq]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.sqrt (Real.sqrt (d : ℝ)))
    linarith
  have hlogd_le_half_sq : Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) / 2 := by
    have hsq_eq : Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (d : ℝ)) =
        Real.sqrt (d : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    nlinarith
  by_cases hp_hi : (1 / 2 : ℝ) ≤ p
  · have ht_pos : 0 < 1 - p := by linarith
    have hlog_inv : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hneg : -(1 : ℝ) ≤ (1 - p) * Real.log (1 - p) := by
      have h1 : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by rw [one_div, Real.log_inv]
      rw [h1] at hlog_inv
      have h2 := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt ht_pos)
      have h3 : (1 - p) * (1 / (1 - p) - 1) = p := by
        field_simp [ne_of_gt ht_pos]
        ring
      linarith
    have hmon : Real.log (1 - p) ≤ Real.log ((1 - p) / p) := by
      refine Real.log_le_log ht_pos ?_
      rw [le_div_iff₀ hp0]
      nlinarith
    have hterm2 : -(1 / 2 : ℝ) ≤ (1 - p) * Real.log ((1 - p) / p) / 2 := by
      have := mul_le_mul_of_nonneg_left hmon (le_of_lt ht_pos)
      linarith
    nlinarith
  · push Not at hp_hi
    by_cases hp_mid : Real.log (d : ℝ) / (8 * Real.sqrt (d : ℝ)) ≤ p
    · have hratio : 1 ≤ (1 - p) / p := by
        rw [one_le_div hp0]
        linarith
      have hlog_nn : 0 ≤ Real.log ((1 - p) / p) := Real.log_nonneg hratio
      have hterm2 : 0 ≤ (1 - p) * Real.log ((1 - p) / p) / 2 := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      have hterm1 : Real.log (d : ℝ) / 8 ≤ p * Real.sqrt (d : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hp_mid (by linarith : (0 : ℝ) ≤ Real.sqrt (d : ℝ))
        have hsimp : Real.log (d : ℝ) / (8 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) =
            Real.log (d : ℝ) / 8 := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < Real.sqrt (d : ℝ))]
        linarith
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
      linarith
    · push Not at hp_mid
      have hp_small : p ≤ 1 / 16 := by
        have : Real.log (d : ℝ) / (8 * Real.sqrt (d : ℝ)) ≤ 1 / 16 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * Real.sqrt (d : ℝ))]
          linarith
        linarith
      have h1mp : (1 / 2 : ℝ) ≤ 1 - p := by linarith
      have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
      have hratio : Real.sqrt (Real.sqrt (d : ℝ)) ≤ (1 - p) / p := by
        rw [le_div_iff₀ hp0]
        have h1 : p * Real.sqrt (Real.sqrt (d : ℝ)) ≤
            (Real.log (d : ℝ) / (8 * Real.sqrt (d : ℝ))) * Real.sqrt (Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hp_mid) (Real.sqrt_nonneg _)
        have hsq_eq : Real.sqrt (Real.sqrt (d : ℝ)) * Real.sqrt (Real.sqrt (d : ℝ)) =
            Real.sqrt (d : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have h2 : (Real.log (d : ℝ) / (8 * Real.sqrt (d : ℝ))) *
            Real.sqrt (Real.sqrt (d : ℝ)) ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 8 * Real.sqrt (d : ℝ))]
          nlinarith
        linarith
      have hlog_r : Real.log (d : ℝ) / 4 ≤ Real.log ((1 - p) / p) := by
        have h1 := Real.log_le_log (by linarith : (0 : ℝ) < Real.sqrt (Real.sqrt (d : ℝ))) hratio
        linarith
      have hterm1 : 0 ≤ p * Real.sqrt (d : ℝ) := by positivity
      have hterm2 : Real.log (d : ℝ) / 16 ≤ (1 - p) * Real.log ((1 - p) / p) / 2 := by
        nlinarith
      linarith

lemma expected_Xv_lb {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (hd : 4096 ≤ d) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (hloc : ∀ v : α, ∀ e₁ ∈ E, ∀ e₂ ∈ E, v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ →
      ∀ f ∈ E, ∀ a ∈ e₁.erase v, ∀ b ∈ e₂.erase v, a ∈ f → b ∈ f → False)
    (v : α) :
    let W := ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ))
    (Real.log (d : ℝ) / 16) * W ≤
      ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I := by
  intro W
  let Ev : Finset (Finset α) := E.filter (fun e => v ∈ e)
  let Nv : Finset α := Ev.biUnion (fun e => e.erase v)
  let Mv : Finset α := insert v Nv
  let proj : Finset α → Finset α := fun I => I \ Mv
  let baseSet : Finset (Finset α) := (indepSets E).filter (fun J => Disjoint J Mv)
  have hproj_mem : ∀ I ∈ indepSets E, proj I ∈ baseSet := by
    intro I hI
    simp only [baseSet, Finset.mem_filter, indepSets, Finset.mem_univ, true_and]
    refine ⟨?_, Finset.sdiff_disjoint⟩
    intro e he hsub
    exact (Finset.mem_filter.mp hI).2 e he (hsub.trans Finset.sdiff_subset)
  have hW_fib : W = ∑ J ∈ baseSet,
      ∑ I ∈ (indepSets E).filter (fun I => proj I = J),
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) :=
    (Finset.sum_fiberwise_of_maps_to hproj_mem _).symm
  have hX_fib : ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I =
      ∑ J ∈ baseSet, ∑ I ∈ (indepSets E).filter (fun I => proj I = J),
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I :=
    (Finset.sum_fiberwise_of_maps_to hproj_mem _).symm
  rw [hW_fib, hX_fib, Finset.mul_sum]
  refine Finset.sum_le_sum fun J hJ => ?_
  have hJind : IsIndep E J := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2
  have hJdisj : Disjoint J Mv := (Finset.mem_filter.mp hJ).2
  have hvJ : v ∉ J := fun hv => Finset.disjoint_left.mp hJdisj hv (Finset.mem_insert_self v Nv)
  have hJdisjNv : Disjoint J Nv :=
    Finset.disjoint_of_subset_right (Finset.subset_insert v Nv) hJdisj
  let ω : Finset α → Finset α := fun e => (e.erase v).filter (fun x => IsIndep E (insert x J))
  let Ω : Finset α := Ev.biUnion ω
  have hEv_disj : (Ev : Set (Finset α)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_filter.mp he1
    have h2 := Finset.mem_filter.mp he2
    have hsub : ({v, x} : Finset α) ⊆ e1 ∩ e2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx1, Finset.mem_of_mem_erase hx2⟩
    have hvx : v ≠ x := (Finset.ne_of_mem_erase hx1).symm
    have hcard : 2 ≤ (e1 ∩ e2).card := by
      rw [← Finset.card_pair hvx]
      exact Finset.card_le_card hsub
    have hle := hlin e1 h1.1 e2 h2.1 hne
    omega
  have hω_disj : (Ev : Set (Finset α)).PairwiseDisjoint ω := by
    intro e1 he1 e2 he2 hne
    exact (hEv_disj he1 he2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hΩ_sub_Nv : Ω ⊆ Nv := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.filter_subset _ _ hxe⟩
  have hvΩ : v ∉ Ω := by
    intro hv
    rcases Finset.mem_biUnion.mp hv with ⟨e, _, hve⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hve).1).1 rfl
  have hJdisjΩ : Disjoint J Ω := Finset.disjoint_of_subset_right hΩ_sub_Nv hJdisjNv
  have hJS_ind : ∀ S ⊆ Ω, IsIndep E (J ∪ S) := by
    intro S hS f hf hsub
    have hcard_inter : (f ∩ S).card + (f ∩ J).card = 3 := by
      have hd : Disjoint (f ∩ S) (f ∩ J) :=
        (Finset.disjoint_of_subset_left hS hJdisjΩ.symm).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have hu : (f ∩ S) ∪ (f ∩ J) = f := by
        rw [← Finset.inter_union_distrib_left, Finset.union_comm]
        exact Finset.inter_eq_left.mpr hsub
      rw [← Finset.card_union_of_disjoint hd, hu, h3 f hf]
    by_cases h0 : (f ∩ S).card = 0
    · have hfJ : f ⊆ J := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with hxJ | hxS
        · exact hxJ
        · exfalso
          have hmem : x ∈ f ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty x hmem
      exact hJind f hf hfJ
    · by_cases h1 : (f ∩ S).card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
        have hx_in : x ∈ f ∩ S := by rw [hx]; exact Finset.mem_singleton_self x
        have hxS : x ∈ S := (Finset.mem_inter.mp hx_in).2
        rcases Finset.mem_biUnion.mp (hS hxS) with ⟨e, _, hxe⟩
        have hxind : IsIndep E (insert x J) := (Finset.mem_filter.mp hxe).2
        have hfxJ : f ⊆ insert x J := by
          intro z hz
          rcases Finset.mem_union.mp (hsub hz) with hzJ | hzS
          · exact Finset.mem_insert_of_mem hzJ
          · have hmem : z ∈ f ∩ S := Finset.mem_inter.mpr ⟨hz, hzS⟩
            rw [hx, Finset.mem_singleton] at hmem
            rw [hmem]
            exact Finset.mem_insert_self x J
        exact hxind f hf hfxJ
      · have hge2 : 2 ≤ (f ∩ S).card := by omega
        rcases Finset.one_lt_card.mp (by omega : 1 < (f ∩ S).card) with ⟨a, ha, b, hb, hab⟩
        have haS : a ∈ S := (Finset.mem_inter.mp ha).2
        have hbS : b ∈ S := (Finset.mem_inter.mp hb).2
        have haf : a ∈ f := (Finset.mem_inter.mp ha).1
        have hbf : b ∈ f := (Finset.mem_inter.mp hb).1
        rcases Finset.mem_biUnion.mp (hS haS) with ⟨e1, he1, hae1⟩
        rcases Finset.mem_biUnion.mp (hS hbS) with ⟨e2, he2, hbe2⟩
        have ha1 : a ∈ e1.erase v := (Finset.mem_filter.mp hae1).1
        have hb2 : b ∈ e2.erase v := (Finset.mem_filter.mp hbe2).1
        by_cases heq : e1 = e2
        · subst heq
          have hsub_ab : ({a, b} : Finset α) ⊆ f ∩ e1 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨haf, Finset.mem_of_mem_erase ha1⟩
            · exact Finset.mem_inter.mpr ⟨hbf, Finset.mem_of_mem_erase hb2⟩
          have hc2 : 2 ≤ (f ∩ e1).card := by
            rw [← Finset.card_pair hab]
            exact Finset.card_le_card hsub_ab
          have hfe1 : f = e1 := by
            by_contra hne
            have := hlin f hf e1 (Finset.mem_filter.mp he1).1 hne
            omega
          subst hfe1
          have hvf : v ∈ f := (Finset.mem_filter.mp he1).2
          rcases Finset.mem_union.mp (hsub hvf) with hvJ' | hvS'
          · exact hvJ hvJ'
          · exact hvΩ (hS hvS')
        · exact hloc v e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1
            (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 heq f hf a ha1 b hb2 haf hbf
  have hvJS_ind : ∀ S ⊆ Ω, IsIndep E (insert v (J ∪ S)) ↔
      ∀ e ∈ Ev, (S ∩ ω e).card < 2 := by
    intro S hS
    constructor
    · intro hind e he
      by_contra hge
      push Not at hge
      have hsub_ω : ω e ⊆ e.erase v := Finset.filter_subset _ _
      have hcard_ev : (e.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          h3 e (Finset.mem_filter.mp he).1]
      have hsub_e : S ∩ ω e ⊆ e.erase v := Finset.inter_subset_right.trans hsub_ω
      have heq_ev : S ∩ ω e = e.erase v :=
        Finset.eq_of_subset_of_card_le hsub_e (by omega)
      have he_sub : e ⊆ insert v (J ∪ S) := by
        intro x hx
        by_cases hxv : x = v
        · rw [hxv]; exact Finset.mem_insert_self v _
        · have hxev : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          rw [← heq_ev] at hxev
          exact Finset.mem_insert_of_mem (Finset.mem_union_right J (Finset.mem_inter.mp hxev).1)
      exact hind e (Finset.mem_filter.mp he).1 he_sub
    · intro hlt f hf hsub
      by_cases hvf : v ∈ f
      · have hfEv : f ∈ Ev := Finset.mem_filter.mpr ⟨hf, hvf⟩
        have hfe_sub : f.erase v ⊆ S := by
          intro x hx
          have hxf : x ∈ f := Finset.mem_of_mem_erase hx
          have hxv : x ≠ v := Finset.ne_of_mem_erase hx
          have hxJS : x ∈ J ∪ S :=
            (Finset.mem_insert.mp (hsub hxf)).resolve_left hxv
          rcases Finset.mem_union.mp hxJS with hxJ | hxS
          · exfalso
            have hxNv : x ∈ Nv := Finset.mem_biUnion.mpr ⟨f, hfEv, hx⟩
            exact Finset.disjoint_left.mp hJdisjNv hxJ hxNv
          · exact hxS
        have hfe_ω : f.erase v ⊆ ω f := by
          intro x hx
          have hxS : x ∈ S := hfe_sub hx
          rcases Finset.mem_biUnion.mp (hS hxS) with ⟨e', he', hxe'⟩
          have hxind : IsIndep E (insert x J) := (Finset.mem_filter.mp hxe').2
          exact Finset.mem_filter.mpr ⟨hx, hxind⟩
        have hfe_int : f.erase v ⊆ S ∩ ω f := Finset.subset_inter hfe_sub hfe_ω
        have hcard_ev : (f.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, h3 f hf]
        have hle := Finset.card_le_card hfe_int
        have := hlt f hfEv
        omega
      · have hf_sub : f ⊆ J ∪ S := by
          intro x hx
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => hvf (h ▸ hx))
        exact hJS_ind S hS f hf hf_sub
  let dx : α → ℕ := fun x => (E.filter (fun f => x ∈ f ∧ (f.erase x ∩ J).card = 1)).card
  have hshadow_out : ∀ S ⊆ Ω,
      (shadow2 E (J ∪ S)).card = (shadow2 E J).card +
        ∑ e ∈ Ev, ((∑ x ∈ S ∩ ω e, dx x) + if (S ∩ ω e).card = 2 then 1 else 0) := by
    intro S hS
    let ShJ := shadow2 E J
    let ShMix := fun x => E.filter (fun f => x ∈ f ∧ (f.erase x ∩ J).card = 1)
    let ShEv := Ev.filter (fun e => (S ∩ ω e).card = 2)
    have hdisj_mix : (S : Set α).PairwiseDisjoint ShMix := by
      intro x hx y hy hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro f hfx hfy
      have h1 := Finset.mem_filter.mp hfx
      have h2 := Finset.mem_filter.mp hfy
      rcases Finset.mem_biUnion.mp (hS hx) with ⟨e1, he1, hxe1⟩
      rcases Finset.mem_biUnion.mp (hS hy) with ⟨e2, he2, hye2⟩
      have hx1 : x ∈ e1.erase v := (Finset.mem_filter.mp hxe1).1
      have hy2 : y ∈ e2.erase v := (Finset.mem_filter.mp hye2).1
      by_cases heq : e1 = e2
      · subst heq
        have hsub_xy : ({x, y} : Finset α) ⊆ f ∩ e1 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h1.2.1, Finset.mem_of_mem_erase hx1⟩
          · exact Finset.mem_inter.mpr ⟨h2.2.1, Finset.mem_of_mem_erase hy2⟩
        have hc2 : 2 ≤ (f ∩ e1).card := by
          rw [← Finset.card_pair hxy]
          exact Finset.card_le_card hsub_xy
        have hfe1 : f = e1 := by
          by_contra hne
          have := hlin f h1.1 e1 (Finset.mem_filter.mp he1).1 hne
          omega
        subst hfe1
        rcases Finset.card_eq_one.mp h1.2.2 with ⟨w, hw⟩
        have hw_mem : w ∈ f.erase x ∩ J := by rw [hw]; exact Finset.mem_singleton_self w
        have hwf : w ∈ f := Finset.mem_of_mem_erase (Finset.mem_inter.mp hw_mem).1
        have hwJ : w ∈ J := (Finset.mem_inter.mp hw_mem).2
        by_cases hwv : w = v
        · exact hvJ (hwv ▸ hwJ)
        · have hwNv : w ∈ Nv := Finset.mem_biUnion.mpr ⟨f, he1, Finset.mem_erase.mpr ⟨hwv, hwf⟩⟩
          exact Finset.disjoint_left.mp hJdisjNv hwJ hwNv
      · exact hloc v e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1
          (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 heq f h1.1
          x hx1 y hy2 h1.2.1 h2.2.1
    have hsh_eq : shadow2 E (J ∪ S) = ShJ ∪ (S.biUnion ShMix) ∪ ShEv := by
      ext f
      simp only [shadow2, ShJ, ShMix, ShEv, Finset.mem_union, Finset.mem_filter,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨hf, hc2⟩
        have hd_int : Disjoint (f ∩ J) (f ∩ S) :=
          (Finset.disjoint_of_subset_right hS hJdisjΩ).mono
            Finset.inter_subset_right Finset.inter_subset_right
        have hu_int : f ∩ (J ∪ S) = (f ∩ J) ∪ (f ∩ S) := Finset.inter_union_distrib_left f J S
        have hsum_c : (f ∩ J).card + (f ∩ S).card = 2 := by
          rw [← Finset.card_union_of_disjoint hd_int, ← hu_int, hc2]
        have hcase : (f ∩ S).card = 0 ∨ (f ∩ S).card = 1 ∨ (f ∩ S).card = 2 := by omega
        rcases hcase with h0 | h1 | h2
        · left; left
          exact ⟨hf, by omega⟩
        · left; right
          rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
          have hx_in : x ∈ f ∩ S := by rw [hx]; exact Finset.mem_singleton_self x
          have hxf : x ∈ f := (Finset.mem_inter.mp hx_in).1
          have hxS : x ∈ S := (Finset.mem_inter.mp hx_in).2
          refine ⟨x, hxS, hf, hxf, ?_⟩
          have hxJ : x ∉ J := Finset.disjoint_right.mp hJdisjΩ (hS hxS)
          have heq_er : f.erase x ∩ J = f ∩ J := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hzf⟩, hzJ⟩ => ⟨hzf, hzJ⟩,
              fun ⟨hzf, hzJ⟩ => ⟨⟨fun hzx => hxJ (hzx ▸ hzJ), hzf⟩, hzJ⟩⟩
          rw [heq_er]
          omega
        · right
          rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hab_eq⟩
          have ha_in : a ∈ f ∩ S := by rw [hab_eq]; simp
          have hb_in : b ∈ f ∩ S := by rw [hab_eq]; simp
          have haf : a ∈ f := (Finset.mem_inter.mp ha_in).1
          have haS : a ∈ S := (Finset.mem_inter.mp ha_in).2
          have hbf : b ∈ f := (Finset.mem_inter.mp hb_in).1
          have hbS : b ∈ S := (Finset.mem_inter.mp hb_in).2
          rcases Finset.mem_biUnion.mp (hS haS) with ⟨e1, he1, hae1⟩
          rcases Finset.mem_biUnion.mp (hS hbS) with ⟨e2, he2, hbe2⟩
          have ha1 : a ∈ e1.erase v := (Finset.mem_filter.mp hae1).1
          have hb2 : b ∈ e2.erase v := (Finset.mem_filter.mp hbe2).1
          have he12 : e1 = e2 := by
            by_contra hne
            exact hloc v e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1
              (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 hne f hf a ha1 b hb2 haf hbf
          subst he12
          have hsub_ab : ({a, b} : Finset α) ⊆ f ∩ e1 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨haf, Finset.mem_of_mem_erase ha1⟩
            · exact Finset.mem_inter.mpr ⟨hbf, Finset.mem_of_mem_erase hb2⟩
          have hc2' : 2 ≤ (f ∩ e1).card := by
            rw [← Finset.card_pair hab]
            exact Finset.card_le_card hsub_ab
          have hfe1 : f = e1 := by
            by_contra hne
            have := hlin f hf e1 (Finset.mem_filter.mp he1).1 hne
            omega
          subst hfe1
          refine ⟨he1, ?_⟩
          have hsub_ω : ({a, b} : Finset α) ⊆ S ∩ ω f := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨haS, hae1⟩
            · exact Finset.mem_inter.mpr ⟨hbS, hbe2⟩
          have hge2 : 2 ≤ (S ∩ ω f).card := by
            rw [← Finset.card_pair hab]
            exact Finset.card_le_card hsub_ω
          have hle2 : (S ∩ ω f).card ≤ 2 := by
            calc (S ∩ ω f).card ≤ (ω f).card := Finset.card_le_card Finset.inter_subset_right
              _ ≤ (f.erase v).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he1).2, h3 f hf]
          omega
      · rintro ((⟨hf, hc2⟩ | ⟨x, hxS, hf, hxf, hc1⟩) | ⟨hfEv, hc2⟩)
        · refine ⟨hf, ?_⟩
          have hle2 : (f ∩ (J ∪ S)).card ≤ 2 := by
            by_contra hgt
            have h3' : (f ∩ (J ∪ S)).card = 3 := by
              have := Finset.card_le_card (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S))
              have := h3 f hf
              omega
            have hfsub : f ⊆ J ∪ S := by
              have heq := Finset.eq_of_subset_of_card_le
                (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S)) (by rw [h3', h3 f hf])
              rw [← heq]
              exact Finset.inter_subset_right
            exact hJS_ind S hS f hf hfsub
          have hge2 : 2 ≤ (f ∩ (J ∪ S)).card := by
            rw [← hc2]
            exact Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)
          omega
        · refine ⟨hf, ?_⟩
          have hxJ : x ∉ J := Finset.disjoint_right.mp hJdisjΩ (hS hxS)
          have hsub : insert x (f.erase x ∩ J) ⊆ f ∩ (J ∪ S) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨hxf, Finset.mem_union_right J hxS⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hz').1,
                Finset.mem_union_left S (Finset.mem_inter.mp hz').2⟩
          have hxnot : x ∉ f.erase x ∩ J := fun h => hxJ (Finset.mem_inter.mp h).2
          have hge2 : 2 ≤ (f ∩ (J ∪ S)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hxnot, hc1] at this
            exact this
          have hle2 : (f ∩ (J ∪ S)).card ≤ 2 := by
            by_contra hgt
            have h3' : (f ∩ (J ∪ S)).card = 3 := by
              have := Finset.card_le_card (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S))
              have := h3 f hf
              omega
            have hfsub : f ⊆ J ∪ S := by
              have heq := Finset.eq_of_subset_of_card_le
                (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S)) (by rw [h3', h3 f hf])
              rw [← heq]
              exact Finset.inter_subset_right
            exact hJS_ind S hS f hf hfsub
          omega
        · have hf : f ∈ E := (Finset.mem_filter.mp hfEv).1
          refine ⟨hf, ?_⟩
          have hsub : S ∩ ω f ⊆ f ∩ (J ∪ S) := by
            intro z hz
            have hzS := (Finset.mem_inter.mp hz).1
            have hzω := (Finset.mem_inter.mp hz).2
            exact Finset.mem_inter.mpr
              ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hzω).1,
               Finset.mem_union_right J hzS⟩
          have hge2 : 2 ≤ (f ∩ (J ∪ S)).card := by
            rw [← hc2]
            exact Finset.card_le_card hsub
          have hle2 : (f ∩ (J ∪ S)).card ≤ 2 := by
            by_contra hgt
            have h3' : (f ∩ (J ∪ S)).card = 3 := by
              have := Finset.card_le_card (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S))
              have := h3 f hf
              omega
            have hfsub : f ⊆ J ∪ S := by
              have heq := Finset.eq_of_subset_of_card_le
                (Finset.inter_subset_left (s₁ := f) (s₂ := J ∪ S)) (by rw [h3', h3 f hf])
              rw [← heq]
              exact Finset.inter_subset_right
            exact hJS_ind S hS f hf hfsub
          omega
    have hd1 : Disjoint ShJ (S.biUnion ShMix) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have h1 := (Finset.mem_filter.mp hf1).2
      rcases Finset.mem_biUnion.mp hf2 with ⟨x, hxS, hfx⟩
      have h2 := Finset.mem_filter.mp hfx
      have hxJ : x ∉ J := Finset.disjoint_right.mp hJdisjΩ (hS hxS)
      have heq_er : f.erase x ∩ J = f ∩ J := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hzf⟩, hzJ⟩ => ⟨hzf, hzJ⟩,
          fun ⟨hzf, hzJ⟩ => ⟨⟨fun hzx => hxJ (hzx ▸ hzJ), hzf⟩, hzJ⟩⟩
      rw [heq_er, h1] at h2
      omega
    have hd2 : Disjoint (ShJ ∪ S.biUnion ShMix) ShEv := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have hfEv : f ∈ Ev := (Finset.mem_filter.mp hf2).1
      have hfv : v ∈ f := (Finset.mem_filter.mp hfEv).2
      have hfJ_empty : f ∩ J = ∅ := by
        ext z
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hzf hzJ
        by_cases hzv : z = v
        · exact hvJ (hzv ▸ hzJ)
        · have hzNv : z ∈ Nv := Finset.mem_biUnion.mpr ⟨f, hfEv, Finset.mem_erase.mpr ⟨hzv, hzf⟩⟩
          exact Finset.disjoint_left.mp hJdisjNv hzJ hzNv
      rcases Finset.mem_union.mp hf1 with hfJ | hfM
      · have h1 := (Finset.mem_filter.mp hfJ).2
        rw [hfJ_empty] at h1
        simp at h1
      · rcases Finset.mem_biUnion.mp hfM with ⟨x, _, hfx⟩
        have h2 := (Finset.mem_filter.mp hfx).2.2
        have hsub : f.erase x ∩ J ⊆ f ∩ J :=
          Finset.inter_subset_inter_right (Finset.erase_subset _ _)
        rw [hfJ_empty] at hsub
        rw [Finset.subset_empty.mp hsub] at h2
        simp at h2
    rw [hsh_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_biUnion hdisj_mix]
    have hS_part : ∑ x ∈ S, (ShMix x).card = ∑ e ∈ Ev, ∑ x ∈ S ∩ ω e, dx x := by
      have hSeq : S = Ev.biUnion (fun e => S ∩ ω e) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hxS
          rcases Finset.mem_biUnion.mp (hS hxS) with ⟨e, he, hxe⟩
          exact ⟨e, he, hxS, hxe⟩
        · rintro ⟨_, _, hxS, _⟩
          exact hxS
      have hdisjS : (Ev : Set (Finset α)).PairwiseDisjoint (fun e => S ∩ ω e) :=
        fun e1 he1 e2 he2 hne =>
          (hω_disj he1 he2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
      conv_lhs => rw [hSeq]
      rw [Finset.sum_biUnion hdisjS]
    have hShEv_card : ShEv.card = ∑ e ∈ Ev, if (S ∩ ω e).card = 2 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hS_part, hShEv_card, add_assoc, ← Finset.sum_add_distrib]
  have hshadow_in : ∀ S ⊆ Ω, (∀ e ∈ Ev, (S ∩ ω e).card < 2) →
      (shadow2 E (insert v (J ∪ S))).card = (shadow2 E J).card +
        ∑ e ∈ Ev, ∑ x ∈ S ∩ ω e, (dx x + 1) := by
    intro S hS hlt
    have hShEv_empty : ∀ e ∈ Ev, (if (S ∩ ω e).card = 2 then 1 else 0) = 0 := by
      intro e he
      have hne : (S ∩ ω e).card ≠ 2 := by have := hlt e he; omega
      simp [hne]
    let ShNew := Ev.filter (fun e => (S ∩ ω e).card = 1)
    have hsh_eq : shadow2 E (insert v (J ∪ S)) = shadow2 E (J ∪ S) ∪ ShNew := by
      ext f
      simp only [shadow2, ShNew, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hf, hc2⟩
        by_cases hvf : v ∈ f
        · right
          have hfEv : f ∈ Ev := Finset.mem_filter.mpr ⟨hf, hvf⟩
          refine ⟨hfEv, ?_⟩
          have hfJ_empty : f ∩ J = ∅ := by
            ext z
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hzf hzJ
            by_cases hzv : z = v
            · exact hvJ (hzv ▸ hzJ)
            · exact Finset.disjoint_left.mp hJdisjNv hzJ
                (Finset.mem_biUnion.mpr ⟨f, hfEv, Finset.mem_erase.mpr ⟨hzv, hzf⟩⟩)
          have hinter : f ∩ insert v (J ∪ S) = insert v (S ∩ ω f) := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hzf, rfl | hzJ | hzS⟩
              · left; rfl
              · exfalso
                have : z ∈ f ∩ J := Finset.mem_inter.mpr ⟨hzf, hzJ⟩
                rw [hfJ_empty] at this
                exact Finset.notMem_empty z this
              · right
                have hzv : z ≠ v := fun h => hvΩ (h ▸ hS hzS)
                rcases Finset.mem_biUnion.mp (hS hzS) with ⟨e', _, hze'⟩
                exact ⟨hzS, Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hzv, hzf⟩, (Finset.mem_filter.mp hze').2⟩⟩
            · rintro (rfl | ⟨hzS, hzω⟩)
              · exact ⟨hvf, Or.inl rfl⟩
              · exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hzω).1,
                  Or.inr (Or.inr hzS)⟩
          have hvnot : v ∉ S ∩ ω f := fun h => hvΩ (hS (Finset.mem_inter.mp h).1)
          rw [hinter, Finset.card_insert_of_notMem hvnot] at hc2
          omega
        · left
          refine ⟨hf, ?_⟩
          have heq : f ∩ insert v (J ∪ S) = f ∩ (J ∪ S) := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hzf, hz⟩ => ⟨hzf, hz.resolve_left (fun h => hvf (h ▸ hzf))⟩,
              fun ⟨hzf, hz⟩ => ⟨hzf, Or.inr hz⟩⟩
          rw [← heq, hc2]
      · rintro (⟨hf, hc2⟩ | ⟨hfEv, hc1⟩)
        · have hf_nv : v ∉ f := by
            intro hvf
            have hfEv : f ∈ Ev := Finset.mem_filter.mpr ⟨hf, hvf⟩
            have hsub : f ∩ (J ∪ S) ⊆ S ∩ ω f := by
              intro z hz
              have hzf := (Finset.mem_inter.mp hz).1
              have hzJS := (Finset.mem_inter.mp hz).2
              rcases Finset.mem_union.mp hzJS with hzJ | hzS
              · exfalso
                by_cases hzv : z = v
                · exact hvJ (hzv ▸ hzJ)
                · exact Finset.disjoint_left.mp hJdisjNv hzJ
                    (Finset.mem_biUnion.mpr ⟨f, hfEv, Finset.mem_erase.mpr ⟨hzv, hzf⟩⟩)
              · have hzv : z ≠ v := fun h => hvΩ (h ▸ hS hzS)
                rcases Finset.mem_biUnion.mp (hS hzS) with ⟨e', _, hze'⟩
                exact Finset.mem_inter.mpr ⟨hzS, Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hzv, hzf⟩, (Finset.mem_filter.mp hze').2⟩⟩
            have := Finset.card_le_card hsub
            have := hlt f hfEv
            omega
          refine ⟨hf, ?_⟩
          have heq : f ∩ insert v (J ∪ S) = f ∩ (J ∪ S) := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hzf, hz⟩ => ⟨hzf, hz.resolve_left (fun h => hf_nv (h ▸ hzf))⟩,
              fun ⟨hzf, hz⟩ => ⟨hzf, Or.inr hz⟩⟩
          rw [heq, hc2]
        · have hf : f ∈ E := (Finset.mem_filter.mp hfEv).1
          have hvf : v ∈ f := (Finset.mem_filter.mp hfEv).2
          refine ⟨hf, ?_⟩
          have hfJ_empty : f ∩ J = ∅ := by
            ext z
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hzf hzJ
            by_cases hzv : z = v
            · exact hvJ (hzv ▸ hzJ)
            · exact Finset.disjoint_left.mp hJdisjNv hzJ
                (Finset.mem_biUnion.mpr ⟨f, hfEv, Finset.mem_erase.mpr ⟨hzv, hzf⟩⟩)
          have hinter : f ∩ insert v (J ∪ S) = insert v (S ∩ ω f) := by
            ext z
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hzf, rfl | hzJ | hzS⟩
              · left; rfl
              · exfalso
                have : z ∈ f ∩ J := Finset.mem_inter.mpr ⟨hzf, hzJ⟩
                rw [hfJ_empty] at this
                exact Finset.notMem_empty z this
              · right
                have hzv : z ≠ v := fun h => hvΩ (h ▸ hS hzS)
                rcases Finset.mem_biUnion.mp (hS hzS) with ⟨e', _, hze'⟩
                exact ⟨hzS, Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨hzv, hzf⟩, (Finset.mem_filter.mp hze').2⟩⟩
            · rintro (rfl | ⟨hzS, hzω⟩)
              · exact ⟨hvf, Or.inl rfl⟩
              · exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hzω).1,
                  Or.inr (Or.inr hzS)⟩
          have hvnot : v ∉ S ∩ ω f := fun h => hvΩ (hS (Finset.mem_inter.mp h).1)
          rw [hinter, Finset.card_insert_of_notMem hvnot, hc1]
    have hd_new : Disjoint (shadow2 E (J ∪ S)) ShNew := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have hfEv : f ∈ Ev := (Finset.mem_filter.mp hf2).1
      have hsub : f ∩ (J ∪ S) ⊆ S ∩ ω f := by
        intro z hz
        have hzf := (Finset.mem_inter.mp hz).1
        have hzJS := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_union.mp hzJS with hzJ | hzS
        · exfalso
          by_cases hzv : z = v
          · exact hvJ (hzv ▸ hzJ)
          · exact Finset.disjoint_left.mp hJdisjNv hzJ
              (Finset.mem_biUnion.mpr ⟨f, hfEv, Finset.mem_erase.mpr ⟨hzv, hzf⟩⟩)
        · have hzv : z ≠ v := fun h => hvΩ (h ▸ hS hzS)
          rcases Finset.mem_biUnion.mp (hS hzS) with ⟨e', _, hze'⟩
          exact Finset.mem_inter.mpr ⟨hzS, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hzv, hzf⟩, (Finset.mem_filter.mp hze').2⟩⟩
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      have := Finset.card_le_card hsub
      omega
    rw [hsh_eq, Finset.card_union_of_disjoint hd_new, hshadow_out S hS]
    have hShNew_eq : ShNew.card = ∑ e ∈ Ev, (S ∩ ω e).card := by
      have h1 : ShNew.card = ∑ e ∈ Ev, if (S ∩ ω e).card = 1 then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1]
      refine Finset.sum_congr rfl fun e he => ?_
      have := hlt e he
      have : (S ∩ ω e).card = 0 ∨ (S ∩ ω e).card = 1 := by omega
      rcases this with h0 | h1'
      · simp [h0]
      · simp [h1']
    rw [hShNew_eq, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hShEv_empty e he, add_zero, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  let Fib := (indepSets E).filter (fun I => proj I = J)
  let FibIn := Fib.filter (fun I => v ∈ I)
  let FibOut := Fib.filter (fun I => v ∉ I)
  have hFib_split : Fib = FibIn ∪ FibOut := by
    ext I; simp only [FibIn, FibOut, Finset.mem_union, Finset.mem_filter]; tauto
  have hFib_disj : Disjoint FibIn FibOut := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hFibOut_eq : FibOut = Ω.powerset.image (fun S => J ∪ S) := by
    ext I
    simp only [FibOut, Fib, indepSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hIind, hproj⟩, hvI⟩
      refine ⟨I ∩ Nv, ?_, ?_⟩
      · intro x hx
        have hxI := (Finset.mem_inter.mp hx).1
        have hxNv := (Finset.mem_inter.mp hx).2
        rcases Finset.mem_biUnion.mp hxNv with ⟨e, he, hxe⟩
        refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
        intro f hf hsub
        apply hIind f hf
        intro z hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzJ
        · exact hxI
        · rw [← hproj] at hzJ
          exact (Finset.mem_sdiff.mp hzJ).1
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (hxJ | ⟨hxI, _⟩)
          · rw [← hproj] at hxJ
            exact (Finset.mem_sdiff.mp hxJ).1
          · exact hxI
        · intro hxI
          by_cases hxNv : x ∈ Nv
          · exact Or.inr ⟨hxI, hxNv⟩
          · left
            rw [← hproj]
            refine Finset.mem_sdiff.mpr ⟨hxI, ?_⟩
            simp only [Mv, Finset.mem_insert, not_or]
            exact ⟨fun h => hvI (h ▸ hxI), hxNv⟩
    · rintro ⟨S, hS, rfl⟩
      refine ⟨⟨hJS_ind S hS, ?_⟩, ?_⟩
      · ext x
        simp only [proj, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxJ | hxS, hxM⟩
          · exact hxJ
          · exfalso
            exact hxM (Finset.mem_insert_of_mem (hΩ_sub_Nv (hS hxS)))
        · intro hxJ
          exact ⟨Or.inl hxJ, Finset.disjoint_left.mp hJdisj hxJ⟩
      · simp only [Finset.mem_union, not_or]
        exact ⟨hvJ, fun h => hvΩ (hS h)⟩
  have hFibIn_eq : FibIn =
      (Ω.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card < 2)).image
        (fun S => insert v (J ∪ S)) := by
    ext I
    simp only [FibIn, Fib, indepSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hIind, hproj⟩, hvI⟩
      have hSsub : I ∩ Nv ⊆ Ω := by
        intro x hx
        have hxI := (Finset.mem_inter.mp hx).1
        have hxNv := (Finset.mem_inter.mp hx).2
        rcases Finset.mem_biUnion.mp hxNv with ⟨e, he, hxe⟩
        refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
        intro f hf hsub
        apply hIind f hf
        intro z hz
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzJ
        · exact hxI
        · rw [← hproj] at hzJ
          exact (Finset.mem_sdiff.mp hzJ).1
      have hIeq : insert v (J ∪ (I ∩ Nv)) = I := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (rfl | hxJ | ⟨hxI, _⟩)
          · exact hvI
          · rw [← hproj] at hxJ
            exact (Finset.mem_sdiff.mp hxJ).1
          · exact hxI
        · intro hxI
          by_cases hxv : x = v
          · exact Or.inl hxv
          · by_cases hxNv : x ∈ Nv
            · exact Or.inr (Or.inr ⟨hxI, hxNv⟩)
            · right; left
              rw [← hproj]
              refine Finset.mem_sdiff.mpr ⟨hxI, ?_⟩
              simp [Mv, hxv, hxNv]
      refine ⟨I ∩ Nv, ⟨hSsub, (hvJS_ind (I ∩ Nv) hSsub).mp (hIeq.symm ▸ hIind)⟩, hIeq⟩
    · rintro ⟨S, ⟨hS, hlt⟩, rfl⟩
      refine ⟨⟨(hvJS_ind S hS).mpr hlt, ?_⟩, Finset.mem_insert_self v _⟩
      ext x
      simp only [proj, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hxv | hxJ | hxS, hxM⟩
        · exfalso; exact hxM (hxv ▸ Finset.mem_insert_self v Nv)
        · exact hxJ
        · exfalso; exact hxM (Finset.mem_insert_of_mem (hΩ_sub_Nv (hS hxS)))
      · intro hxJ
        exact ⟨Or.inr (Or.inl hxJ), Finset.disjoint_left.mp hJdisj hxJ⟩
  have hinj_out : Set.InjOn (fun S : Finset α => J ∪ S) (Ω.powerset : Set (Finset α)) := by
    intro S1 hS1 S2 hS2 heq
    have h1 : Disjoint J S1 := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS1) hJdisjΩ
    have h2 : Disjoint J S2 := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS2) hJdisjΩ
    simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using
      congrArg (fun T => T \ J) heq
  have hinj_in : Set.InjOn (fun S : Finset α => insert v (J ∪ S))
      ((Ω.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card < 2)) : Set (Finset α)) := by
    intro S1 hS1 S2 hS2 heq
    have h1 := (Finset.mem_filter.mp hS1).1
    have h2 := (Finset.mem_filter.mp hS2).1
    have hv1 : v ∉ J ∪ S1 := fun h =>
      (Finset.mem_union.mp h).elim hvJ (fun h' => hvΩ (Finset.mem_powerset.mp h1 h'))
    have hv2 : v ∉ J ∪ S2 := fun h =>
      (Finset.mem_union.mp h).elim hvJ (fun h' => hvΩ (Finset.mem_powerset.mp h2 h'))
    have heq' : J ∪ S1 = J ∪ S2 := by
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using
        congrArg (fun T => T.erase v) heq
    exact hinj_out h1 h2 heq'
  let β : ℝ := Real.exp (-δ)
  let g : Finset α → Finset α → ℝ := fun _ T =>
    (∏ x ∈ T, β ^ dx x) * (if T.card = 2 then β else 1)
  let gP : Finset α → Finset α → ℝ := fun _ T =>
    if T.card < 2 then ∏ x ∈ T, β ^ (dx x + 1) else 0
  let hfn : Finset α → Finset α → ℝ := fun _ T =>
    δ * (T.card : ℝ) + if T.card = 2 then 1 else 0
  let wJ : ℝ := Real.exp (-δ * ((shadow2 E J).card : ℝ))
  have hwJ_pos : 0 < wJ := Real.exp_pos _
  have hwt_out : ∀ S ∈ Ω.powerset,
      Real.exp (-δ * ((shadow2 E (J ∪ S)).card : ℝ)) =
        wJ * ∏ e ∈ Ev, g e (S ∩ ω e) := by
    intro S hS
    rw [hshadow_out S (Finset.mem_powerset.mp hS)]
    push_cast
    rw [mul_add, Real.exp_add]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    dsimp [g, β]
    rw [mul_add, Real.exp_add]
    congr 1
    · rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    · split_ifs <;> simp
  have hwt_in : ∀ S ∈ Ω.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card < 2),
      Real.exp (-δ * ((shadow2 E (insert v (J ∪ S))).card : ℝ)) =
        wJ * ∏ e ∈ Ev, gP e (S ∩ ω e) := by
    intro S hS
    have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSlt := (Finset.mem_filter.mp hS).2
    rw [hshadow_in S hSsub hSlt]
    push_cast
    rw [mul_add, Real.exp_add]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e he => ?_
    dsimp [gP, β]
    have hlt_e : (S ∩ ω e).card < 2 := hSlt e he
    simp only [hlt_e, ite_true]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hPout : ∑ I ∈ FibOut, Real.exp (-δ * ((shadow2 E I).card : ℝ)) =
      wJ * ∏ e ∈ Ev, ∑ T ∈ (ω e).powerset, g e T := by
    rw [hFibOut_eq, Finset.sum_image hinj_out]
    calc ∑ S ∈ Ω.powerset, Real.exp (-δ * ((shadow2 E (J ∪ S)).card : ℝ))
        = ∑ S ∈ Ω.powerset, wJ * ∏ e ∈ Ev, g e (S ∩ ω e) :=
            Finset.sum_congr rfl hwt_out
      _ = wJ * ∑ S ∈ Ω.powerset, ∏ e ∈ Ev, g e (S ∩ ω e) := (Finset.mul_sum _ _ _).symm
      _ = wJ * ∏ e ∈ Ev, ∑ T ∈ (ω e).powerset, g e T := by
            rw [prod_sum_disjoint_powerset Ev ω hω_disj g]
  have hPin : ∑ I ∈ FibIn, Real.exp (-δ * ((shadow2 E I).card : ℝ)) =
      wJ * ∏ e ∈ Ev, ∑ T ∈ (ω e).powerset, gP e T := by
    rw [hFibIn_eq, Finset.sum_image hinj_in]
    calc ∑ S ∈ Ω.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card < 2),
          Real.exp (-δ * ((shadow2 E (insert v (J ∪ S))).card : ℝ))
        = ∑ S ∈ Ω.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card < 2),
            wJ * ∏ e ∈ Ev, gP e (S ∩ ω e) := Finset.sum_congr rfl hwt_in
      _ = ∑ S ∈ Ω.powerset, wJ * ∏ e ∈ Ev, gP e (S ∩ ω e) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
            have hex : ∃ e ∈ Ev, ¬ ((S ∩ ω e).card < 2) := by
              simpa [Finset.mem_filter, hS] using hnot
            rcases hex with ⟨e, he, hge⟩
            have h0 : gP e (S ∩ ω e) = 0 := by dsimp [gP]; simp only [hge, ite_false]
            rw [Finset.prod_eq_zero he h0, mul_zero]
      _ = wJ * ∑ S ∈ Ω.powerset, ∏ e ∈ Ev, gP e (S ∩ ω e) := (Finset.mul_sum _ _ _).symm
      _ = wJ * ∏ e ∈ Ev, ∑ T ∈ (ω e).powerset, gP e T := by
            rw [prod_sum_disjoint_powerset Ev ω hω_disj gP]
  have hXv_out : ∀ S ∈ Ω.powerset, Xv E d δ v (J ∪ S) = ∑ e ∈ Ev, hfn e (S ∩ ω e) := by
    intro S hS
    have hSsub := Finset.mem_powerset.mp hS
    have hvnot : v ∉ J ∪ S := fun h =>
      (Finset.mem_union.mp h).elim hvJ (fun h' => hvΩ (hSsub h'))
    unfold Xv
    simp only [hvnot, ite_false]
    refine Finset.sum_congr rfl fun e he => ?_
    have hsub_eq : e.erase v ∩ (J ∪ S) = S ∩ ω e := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxe, hxJ | hxS⟩
        · exfalso
          exact Finset.disjoint_left.mp hJdisjNv hxJ (Finset.mem_biUnion.mpr ⟨e, he, hxe⟩)
        · rcases Finset.mem_biUnion.mp (hSsub hxS) with ⟨e', _, hxe'⟩
          exact ⟨hxS, Finset.mem_filter.mpr ⟨hxe, (Finset.mem_filter.mp hxe').2⟩⟩
      · rintro ⟨hxS, hxω⟩
        exact ⟨(Finset.mem_filter.mp hxω).1, Or.inr hxS⟩
    have hsub_iff : e.erase v ⊆ J ∪ S ↔ (S ∩ ω e).card = 2 := by
      have hc2 : (e.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
          h3 e (Finset.mem_filter.mp he).1]
      constructor
      · intro hsub
        have : e.erase v ∩ (J ∪ S) = e.erase v := Finset.inter_eq_left.mpr hsub
        rw [← hsub_eq, this, hc2]
      · intro hcard
        have hle : e.erase v ∩ (J ∪ S) ⊆ e.erase v := Finset.inter_subset_left
        have heq := Finset.eq_of_subset_of_card_le hle (by rw [hsub_eq, hcard, hc2])
        rw [← heq]
        exact Finset.inter_subset_right
    dsimp [hfn]
    rw [hsub_eq]
    congr 1
    by_cases hc : (S ∩ ω e).card = 2
    · have hsub2 : e.erase v ⊆ J ∪ S := hsub_iff.mpr hc
      simp only [hsub2, hc, ite_true]
    · have hnsub2 : ¬ (e.erase v ⊆ J ∪ S) := fun h => hc (hsub_iff.mp h)
      simp only [hnsub2, hc, ite_false]
  have hper : ∀ e ∈ Ev,
      0 < ∑ T ∈ (ω e).powerset, g e T ∧
      0 < ∑ T ∈ (ω e).powerset, gP e T ∧
      Real.log ((∑ T ∈ (ω e).powerset, g e T) / (∑ T ∈ (ω e).powerset, gP e T)) / 2 ≤
        (∑ T ∈ (ω e).powerset, g e T * hfn e T) / (∑ T ∈ (ω e).powerset, g e T) := by
    intro e he
    have hω_le : (ω e).card ≤ 2 := by
      calc (ω e).card ≤ (e.erase v).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
              h3 e (Finset.mem_filter.mp he).1]
    exact per_edge_ineq (ω e) hω_le δ hδ0 hδ1 dx
  have hXout : ∑ I ∈ FibOut, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I =
      (∑ I ∈ FibOut, Real.exp (-δ * ((shadow2 E I).card : ℝ))) *
        ∑ e ∈ Ev, (∑ T ∈ (ω e).powerset, g e T * hfn e T) /
          (∑ T ∈ (ω e).powerset, g e T) := by
    rw [hPout, hFibOut_eq, Finset.sum_image hinj_out]
    calc ∑ S ∈ Ω.powerset, Real.exp (-δ * ((shadow2 E (J ∪ S)).card : ℝ)) * Xv E d δ v (J ∪ S)
        = wJ * ∑ S ∈ Ω.powerset,
            (∏ e ∈ Ev, g e (S ∩ ω e)) * (∑ e ∈ Ev, hfn e (S ∩ ω e)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hwt_out S hS, hXv_out S hS, mul_assoc]
      _ = wJ * ((∏ e ∈ Ev, ∑ T ∈ (ω e).powerset, g e T) *
            ∑ e ∈ Ev, (∑ T ∈ (ω e).powerset, g e T * hfn e T) /
              (∑ T ∈ (ω e).powerset, g e T)) := by
            rw [sum_prod_linear_expectation Ev ω hω_disj g hfn (fun e he => (hper e he).1)]
      _ = _ := by ring
  have hXin : ∑ I ∈ FibIn, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I =
      (∑ I ∈ FibIn, Real.exp (-δ * ((shadow2 E I).card : ℝ))) * Real.sqrt (d : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    unfold Xv
    have hvI : v ∈ I := (Finset.mem_filter.mp hI).2
    simp only [hvI, ite_true]
  set Pout := ∑ I ∈ FibOut, Real.exp (-δ * ((shadow2 E I).card : ℝ))
  set Pin := ∑ I ∈ FibIn, Real.exp (-δ * ((shadow2 E I).card : ℝ))
  have hPout_pos : 0 < Pout := by
    rw [hPout]
    exact mul_pos hwJ_pos (Finset.prod_pos fun e he => (hper e he).1)
  have hPin_pos : 0 < Pin := by
    rw [hPin]
    exact mul_pos hwJ_pos (Finset.prod_pos fun e he => (hper e he).2.1)
  have hPtot_pos : 0 < Pin + Pout := by linarith
  have hlog_sum : Real.log (Pout / Pin) / 2 ≤
      ∑ e ∈ Ev, (∑ T ∈ (ω e).powerset, g e T * hfn e T) /
        (∑ T ∈ (ω e).powerset, g e T) := by
    have hratio : Pout / Pin =
        ∏ e ∈ Ev, (∑ T ∈ (ω e).powerset, g e T) / (∑ T ∈ (ω e).powerset, gP e T) := by
      rw [hPout, hPin, mul_div_mul_left _ _ (ne_of_gt hwJ_pos), Finset.prod_div_distrib]
    rw [hratio, Real.log_prod (fun e he => ne_of_gt (div_pos (hper e he).1 (hper e he).2.1)),
      Finset.sum_div]
    exact Finset.sum_le_sum fun e he => (hper e he).2.2
  have hfib_W : ∑ I ∈ Fib, Real.exp (-δ * ((shadow2 E I).card : ℝ)) = Pin + Pout := by
    rw [hFib_split, Finset.sum_union hFib_disj]
  have hfib_X : ∑ I ∈ Fib, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I =
      Pin * Real.sqrt (d : ℝ) +
      Pout * ∑ e ∈ Ev, (∑ T ∈ (ω e).powerset, g e T * hfn e T) /
        (∑ T ∈ (ω e).powerset, g e T) := by
    rw [hFib_split, Finset.sum_union hFib_disj, hXin, hXout]
  rw [hfib_W, hfib_X]
  let p : ℝ := Pin / (Pin + Pout)
  have hp0 : 0 < p := div_pos hPin_pos hPtot_pos
  have hp1 : p < 1 := (div_lt_one hPtot_pos).mpr (by linarith)
  have h1mp : 1 - p = Pout / (Pin + Pout) := by
    dsimp [p]
    field_simp [ne_of_gt hPtot_pos]
    ring
  have hratio_p : (1 - p) / p = Pout / Pin := by
    rw [h1mp]
    dsimp [p]
    field_simp [ne_of_gt hPtot_pos, ne_of_gt hPin_pos]
  have htrade := p_tradeoff_bound d hd p hp0 hp1
  rw [hratio_p] at htrade
  have hmul := mul_le_mul_of_nonneg_right htrade (le_of_lt hPtot_pos)
  have hrhs_eq : (p * Real.sqrt (d : ℝ) + (1 - p) * Real.log (Pout / Pin) / 2) * (Pin + Pout) =
      Pin * Real.sqrt (d : ℝ) + Pout * (Real.log (Pout / Pin) / 2) := by
    rw [h1mp]
    dsimp [p]
    field_simp [ne_of_gt hPtot_pos]
  have hstep := mul_le_mul_of_nonneg_left hlog_sum (le_of_lt hPout_pos)
  linarith

theorem verstraete_wilson_r2 {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (d : ℕ) (hd : 4096 ≤ d)
    (h3 : ∀ e ∈ E, e.card = 3)
    (hdeg : ∀ v : α, (E.filter (fun e => v ∈ e)).card ≤ d)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (hloc : ∀ v : α, ∀ e₁ ∈ E, ∀ e₂ ∈ E, v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ →
      ∀ f ∈ E, ∀ a ∈ e₁.erase v, ∀ b ∈ e₂.erase v, a ∈ f → b ∈ f → False)
    (hN : 2 * Real.sqrt (d : ℝ) ≤ (Fintype.card α : ℝ)) :
    (Fintype.card α : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 ≤ (alphaNum E : ℝ) := by
  have hd_real : (4096 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_ge4 : (4 : ℝ) ≤ Real.log (d : ℝ) := by
    have h1 : Real.exp 4 ≤ (d : ℝ) := by
      have hle : Real.exp 1 ≤ 4 := by
        have h := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hsq : Real.exp 1 = (Real.exp (-1 / 2 : ℝ))⁻¹ ^ 2 := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
        have hpos : (0 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
        have hinv_pos : 0 < (Real.exp (-1 / 2 : ℝ))⁻¹ := inv_pos.mpr hpos
        have hinv : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀' hpos]; linarith
        nlinarith
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h34 : (Real.exp 1) ^ 4 ≤ 4 ^ 4 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hle 4
      linarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (Real.exp_pos 4) h1
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith
  let δ : ℝ := Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have hle1 : Real.log (d : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]
      linarith [Real.log_le_sub_one_of_pos hd_pos]
    have hsq1 : Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hle1
    dsimp [δ]
    linarith
  let W : ℝ := ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ))
  have hW_pos : 0 < W := by
    have h1 : (1 : ℝ) ≤ W := by
      have hemp := empty_mem_indepSets E h3
      have hsh : shadow2 E ∅ = ∅ := by ext e; simp [shadow2]
      have h0 : Real.exp (-δ * ((shadow2 E ∅).card : ℝ)) = 1 := by rw [hsh]; simp
      rw [← h0]
      exact Finset.single_le_sum (fun I _ => le_of_lt (Real.exp_pos _)) hemp
    linarith
  have hlb : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) * W ≤
      ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xtot E d δ I := by
    calc (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) * W
        = ∑ _v : α, (Real.log (d : ℝ) / 16) * W := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ v : α, ∑ I ∈ indepSets E,
            Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I :=
            Finset.sum_le_sum fun v _ =>
              expected_Xv_lb E d hd δ hδ0 hδ1 h3 hlin hloc v
      _ = ∑ I ∈ indepSets E, ∑ v : α,
            Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xv E d δ v I := Finset.sum_comm
      _ = ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xtot E d δ I := by
            refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
  have hub1 : ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xtot E d δ I ≤
      (Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ) * W +
      ∑ I ∈ indepSets E,
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ) := by
    have hstep : ∀ I ∈ indepSets E,
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xtot E d δ I ≤
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) *
          ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ) +
            ((shadow2 E I).card : ℝ)) := by
      intro I hI
      have h1 := Xtot_le_claim1 E d δ (le_of_lt hδ0) h3 hdeg I
      have h2 : (I.card : ℝ) ≤ (alphaNum E : ℝ) := by exact_mod_cast card_le_alphaNum E hI
      have hcoeff : 0 ≤ Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ) := by positivity
      have h3' := mul_le_mul_of_nonneg_left h2 hcoeff
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
    calc ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) * Xtot E d δ I
        ≤ ∑ I ∈ indepSets E, Real.exp (-δ * ((shadow2 E I).card : ℝ)) *
            ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ) +
              ((shadow2 E I).card : ℝ)) := Finset.sum_le_sum hstep
      _ = _ := by
            have hsp : ∀ I ∈ indepSets E,
                Real.exp (-δ * ((shadow2 E I).card : ℝ)) *
                  ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ) +
                    ((shadow2 E I).card : ℝ)) =
                Real.exp (-δ * ((shadow2 E I).card : ℝ)) *
                  ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ)) +
                Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ) :=
              fun I _ => by ring
            rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
  have hgibbs := gibbs_shadow_bound E δ h3
  have hlogK := log_indepSets_card_le E d (by omega) h3 hdeg hN
  have hsh_ub : ∑ I ∈ indepSets E,
      Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ) ≤
      ((alphaNum E : ℝ) * (2 + Real.log (d : ℝ) / 2) / δ) * W := by
    have h1 : δ * ((∑ I ∈ indepSets E,
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ)) / W) ≤
        (alphaNum E : ℝ) * (2 + Real.log (d : ℝ) / 2) := by
      have heq : ∑ I ∈ indepSets E,
          (Real.exp (-δ * ((shadow2 E I).card : ℝ)) / W) * ((shadow2 E I).card : ℝ) =
          (∑ I ∈ indepSets E,
            Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ)) / W := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun I _ => by ring
      rw [← heq]
      exact hgibbs.trans hlogK
    have h2 : (∑ I ∈ indepSets E,
        Real.exp (-δ * ((shadow2 E I).card : ℝ)) * ((shadow2 E I).card : ℝ)) / W ≤
        (alphaNum E : ℝ) * (2 + Real.log (d : ℝ) / 2) / δ :=
      (le_div_iff₀' hδ0).mpr h1
    exact (div_le_iff₀ hW_pos).mp h2
  have hcombW : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) * W ≤
      ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ) + (2 + Real.log (d : ℝ) / 2) / δ) *
        (alphaNum E : ℝ)) * W := by
    have hrew : ((Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ) + (2 + Real.log (d : ℝ) / 2) / δ) *
        (alphaNum E : ℝ)) * W =
        (Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ)) * (alphaNum E : ℝ) * W +
        ((alphaNum E : ℝ) * (2 + Real.log (d : ℝ) / 2) / δ) * W := by ring
    linarith
  have hcomb : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) ≤
      (Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ) + (2 + Real.log (d : ℝ) / 2) / δ) *
        (alphaNum E : ℝ) :=
    le_of_mul_le_mul_right hcombW hW_pos
  have hsq_prod : Real.sqrt (d : ℝ) * Real.sqrt (Real.log (d : ℝ)) =
      Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) :=
    (Real.sqrt_mul (le_of_lt hd_pos) _).symm
  have hc1 : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
    rw [← hsq_prod]
    have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log (d : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hc2 : 2 * δ * (d : ℝ) = Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
    dsimp [δ]
    rw [Real.sqrt_div (le_of_lt hlogd_pos)]
    have hsqd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    have hsqd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hd_pos)
    rw [← hsq_prod]
    field_simp [hsqd_ne]
    nlinarith
  have hc3 : (2 + Real.log (d : ℝ) / 2) / δ ≤ 2 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
    have hnum : 2 + Real.log (d : ℝ) / 2 ≤ Real.log (d : ℝ) := by linarith
    calc (2 + Real.log (d : ℝ) / 2) / δ
        ≤ Real.log (d : ℝ) / δ := div_le_div_of_nonneg_right hnum (le_of_lt hδ0)
      _ = 2 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
          dsimp [δ]
          rw [Real.sqrt_div (le_of_lt hlogd_pos), ← hsq_prod]
          have hsqL_ne : Real.sqrt (Real.log (d : ℝ)) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hlogd_pos)
          have hsqd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
          have hsqL_sq : Real.sqrt (Real.log (d : ℝ)) * Real.sqrt (Real.log (d : ℝ)) =
              Real.log (d : ℝ) := Real.mul_self_sqrt (le_of_lt hlogd_pos)
          field_simp [hsqL_ne, hsqd_ne]
          nlinarith
  have hcoeff_ub : Real.sqrt (d : ℝ) + 2 * δ * (d : ℝ) + (2 + Real.log (d : ℝ) / 2) / δ ≤
      4 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
    linarith
  have hcomb2 : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) ≤
      4 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) * (alphaNum E : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoeff_ub (Nat.cast_nonneg (alphaNum E))
    linarith
  have hsq_pos : 0 < 4 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by positivity
  have hdiv : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) /
      (4 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) ≤ (alphaNum E : ℝ) :=
    (div_le_iff₀' hsq_pos).mpr hcomb2
  have hsimp : (Fintype.card α : ℝ) * (Real.log (d : ℝ) / 16) /
      (4 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) =
      (Fintype.card α : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 := by
    rw [Real.sqrt_div (le_of_lt hlogd_pos), ← hsq_prod]
    have hsqL_ne : Real.sqrt (Real.log (d : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hlogd_pos)
    have hsqd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    have hsqL_sq : Real.sqrt (Real.log (d : ℝ)) * Real.sqrt (Real.log (d : ℝ)) =
        Real.log (d : ℝ) := Real.mul_self_sqrt (le_of_lt hlogd_pos)
    field_simp [hsqL_ne, hsqd_ne]
    nlinarith
  linarith

abbrev Grid (M : ℕ) := Fin M × Fin M

def crossInt {M : ℕ} (p q r : Grid M) : ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) -
    ((r.1 : ℤ) - (p.1 : ℤ)) * ((q.2 : ℤ) - (p.2 : ℤ))

lemma natAbs_crossInt_swap23 {M : ℕ} (p q r : Grid M) :
    (crossInt p r q).natAbs = (crossInt p q r).natAbs := by
  have h : crossInt p r q = -crossInt p q r := by unfold crossInt; ring
  rw [h, Int.natAbs_neg]

lemma natAbs_crossInt_swap12 {M : ℕ} (p q r : Grid M) :
    (crossInt q p r).natAbs = (crossInt p q r).natAbs := by
  have h : crossInt q p r = -crossInt p q r := by unfold crossInt; ring
  rw [h, Int.natAbs_neg]

lemma natAbs_crossInt_cycle {M : ℕ} (p q r : Grid M) :
    (crossInt q r p).natAbs = (crossInt p q r).natAbs := by
  rw [natAbs_crossInt_swap23, natAbs_crossInt_swap12]

lemma natAbs_crossInt_swap13 {M : ℕ} (p q r : Grid M) :
    (crossInt r q p).natAbs = (crossInt p q r).natAbs := by
  have h : crossInt r q p = -crossInt p q r := by unfold crossInt; ring
  rw [h, Int.natAbs_neg]

lemma natAbs_crossInt_perm {M : ℕ} {p q r p' q' r' : Grid M}
    (hp : p' = p ∨ p' = q ∨ p' = r) (hq : q' = p ∨ q' = q ∨ q' = r)
    (hr : r' = p ∨ r' = q ∨ r' = r)
    (hpq : p' ≠ q') (hqr : q' ≠ r') (hpr : p' ≠ r') :
    (crossInt p' q' r').natAbs = (crossInt p q r).natAbs := by
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hqr
    | exact absurd rfl hpr
    | rfl
    | exact natAbs_crossInt_swap23 _ _ _
    | exact natAbs_crossInt_swap12 _ _ _
    | exact natAbs_crossInt_swap13 _ _ _
    | exact natAbs_crossInt_cycle _ _ _
    | exact (natAbs_crossInt_cycle _ _ _).symm

def linf {M : ℕ} (p q : Grid M) : ℕ :=
  max ((q.1 : ℤ) - (p.1 : ℤ)).natAbs ((q.2 : ℤ) - (p.2 : ℤ)).natAbs

lemma linf_symm {M : ℕ} (p q : Grid M) : linf p q = linf q p := by
  unfold linf
  have h1 : ((q.1 : ℤ) - (p.1 : ℤ)).natAbs = ((p.1 : ℤ) - (q.1 : ℤ)).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have h2 : ((q.2 : ℤ) - (p.2 : ℤ)).natAbs = ((p.2 : ℤ) - (q.2 : ℤ)).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [h1, h2]

lemma linf_pos_of_ne {M : ℕ} {p q : Grid M} (hne : p ≠ q) : 1 ≤ linf p q := by
  by_contra h
  have h0 : linf p q = 0 := by omega
  unfold linf at h0
  have h1 : ((q.1 : ℤ) - (p.1 : ℤ)).natAbs = 0 := by omega
  have h2 : ((q.2 : ℤ) - (p.2 : ℤ)).natAbs = 0 := by omega
  have hx : q.1 = p.1 := Fin.ext (by omega)
  have hy : q.2 = p.2 := Fin.ext (by omega)
  exact hne (Prod.ext hx.symm hy.symm)

lemma linf_lt {M : ℕ} (p q : Grid M) : linf p q < M := by
  unfold linf
  have h1 : ((q.1 : ℤ) - (p.1 : ℤ)).natAbs < M := by omega
  have h2 : ((q.2 : ℤ) - (p.2 : ℤ)).natAbs < M := by omega
  omega

lemma card_coord_eq_le (M : ℕ) (x0 : Fin M) (m : ℕ) :
    (Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (x0 : ℤ)).natAbs = m)).card ≤ 2 := by
  let S := Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (x0 : ℤ)).natAbs = m)
  let f : Fin M → Bool := fun x => decide ((x0 : ℤ) ≤ (x : ℤ))
  have hinj : Set.InjOn f (S : Set (Fin M)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp [f] at hab
    by_cases h1 : (x0 : ℤ) ≤ (a : ℤ)
    · have h2 : (x0 : ℤ) ≤ (b : ℤ) := by
        have : decide ((x0 : ℤ) ≤ (b : ℤ)) = true := by rw [← hab]; simp [h1]
        exact of_decide_eq_true this
      exact Fin.ext (by omega)
    · have h2 : ¬ ((x0 : ℤ) ≤ (b : ℤ)) := by
        have : decide ((x0 : ℤ) ≤ (b : ℤ)) = false := by rw [← hab]; simp [h1]
        exact of_decide_eq_false this
      exact Fin.ext (by omega)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 := by decide

lemma card_coord_le_le (M : ℕ) (x0 : Fin M) (m : ℕ) :
    (Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (x0 : ℤ)).natAbs ≤ m)).card ≤
      2 * m + 1 := by
  let S := Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (x0 : ℤ)).natAbs ≤ m)
  let f : Fin M → ℕ := fun x => ((x : ℤ) - (x0 : ℤ) + (m : ℤ)).toNat
  have hinj : Set.InjOn f (S : Set (Fin M)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp [f] at hab
    have ha0 : 0 ≤ (a : ℤ) - (x0 : ℤ) + (m : ℤ) := by omega
    have hb0 : 0 ≤ (b : ℤ) - (x0 : ℤ) + (m : ℤ) := by omega
    have hEq : (a : ℤ) - (x0 : ℤ) + (m : ℤ) = (b : ℤ) - (x0 : ℤ) + (m : ℤ) := by
      have := congrArg (fun k : ℕ => (k : ℤ)) hab
      rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at this
      exact this
    exact Fin.ext (by omega)
  have hsub : S.image f ⊆ Finset.range (2 * m + 1) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    have ha' := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_range]
    dsimp [f]
    omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 * m + 1)).card := Finset.card_le_card hsub
    _ = 2 * m + 1 := Finset.card_range _

lemma card_linf_eq_le {M : ℕ} (p : Grid M) (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter (fun q : Grid M => linf p q = m)).card ≤ 12 * m := by
  let A1 := Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (p.1 : ℤ)).natAbs = m)
  let B1 := Finset.univ.filter (fun y : Fin M => ((y : ℤ) - (p.2 : ℤ)).natAbs ≤ m)
  let A2 := Finset.univ.filter (fun x : Fin M => ((x : ℤ) - (p.1 : ℤ)).natAbs ≤ m)
  let B2 := Finset.univ.filter (fun y : Fin M => ((y : ℤ) - (p.2 : ℤ)).natAbs = m)
  have hsub : Finset.univ.filter (fun q : Grid M => linf p q = m) ⊆ (A1 ×ˢ B1) ∪ (A2 ×ˢ B2) := by
    intro q hq
    have h := (Finset.mem_filter.mp hq).2
    unfold linf at h
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    by_cases h1 : ((q.1 : ℤ) - (p.1 : ℤ)).natAbs = m
    · left
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    · right
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have h1 : (A1 ×ˢ B1).card ≤ 2 * (2 * m + 1) := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (card_coord_eq_le M p.1 m) (card_coord_le_le M p.2 m)
  have h2 : (A2 ×ˢ B2).card ≤ (2 * m + 1) * 2 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (card_coord_le_le M p.1 m) (card_coord_eq_le M p.2 m)
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma card_bad_third_le {M : ℕ} (K : ℕ) (hMK : M ≤ K)
    {p q : Grid M} (hpq : p ≠ q) :
    ((Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card : ℝ) ≤
      3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ) := by
  set m : ℕ := linf p q
  have hm1 : 1 ≤ m := linf_pos_of_ne hpq
  have hmM : m < M := linf_lt p q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstrip1d : ∀ (a : ℤ) (ha : a.natAbs = m) (c : ℤ),
      ((Finset.univ.filter (fun y : Fin M => (a * (y : ℤ) - c).natAbs < K)).card : ℝ) ≤
        2 * (K : ℝ) / (m : ℝ) + 1 := by
    intro a ha c
    let S := Finset.univ.filter (fun y : Fin M => (a * (y : ℤ) - c).natAbs < K)
    by_cases hne : S.Nonempty
    · let ymin := S.min' hne
      let ymax := S.max' hne
      have hmin : (a * (ymin : ℤ) - c).natAbs < K :=
        (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hmax : (a * (ymax : ℤ) - c).natAbs < K :=
        (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hle_mm : ymin.val ≤ ymax.val := Finset.min'_le S ymax (Finset.max'_mem S hne)
      have hdiff_mul : m * (ymax.val - ymin.val) < 2 * K := by
        have h1 : (a * ((ymax : ℤ) - (ymin : ℤ))).natAbs < 2 * K := by
          have heq : a * ((ymax : ℤ) - (ymin : ℤ)) =
              (a * (ymax : ℤ) - c) - (a * (ymin : ℤ) - c) := by ring
          rw [heq]
          have htri := Int.natAbs_sub_le (a * (ymax : ℤ) - c) (a * (ymin : ℤ) - c)
          omega
        rw [Int.natAbs_mul, ha] at h1
        have h2 : ((ymax : ℤ) - (ymin : ℤ)).natAbs = ymax.val - ymin.val := by omega
        rwa [h2] at h1
      have hcard_le : S.card ≤ ymax.val - ymin.val + 1 := by
        let g : Fin M → ℕ := fun y => y.val - ymin.val
        have hinj : Set.InjOn g (S : Set (Fin M)) := by
          intro y1 hy1 y2 hy2 hEq
          have h1 : ymin.val ≤ y1.val := Finset.min'_le S y1 hy1
          have h2 : ymin.val ≤ y2.val := Finset.min'_le S y2 hy2
          dsimp [g] at hEq
          exact Fin.ext (by omega)
        have hsub : S.image g ⊆ Finset.range (ymax.val - ymin.val + 1) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          have h1 : ymin.val ≤ y.val := Finset.min'_le S y hy
          have h2 : y.val ≤ ymax.val := Finset.le_max' S y hy
          rw [Finset.mem_range]
          dsimp [g]
          omega
        calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (ymax.val - ymin.val + 1)).card := Finset.card_le_card hsub
          _ = ymax.val - ymin.val + 1 := Finset.card_range _
      have hdiffR : (m : ℝ) * ((ymax.val - ymin.val : ℕ) : ℝ) < 2 * (K : ℝ) := by
        exact_mod_cast hdiff_mul
      have hdiv : ((ymax.val - ymin.val : ℕ) : ℝ) ≤ 2 * (K : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        linarith
      have hcardR : (S.card : ℝ) ≤ ((ymax.val - ymin.val : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change (S.card : ℝ) ≤ 2 * (K : ℝ) / (m : ℝ) + 1
      rw [hSe]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le : ((Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card : ℝ) ≤
      (M : ℝ) * (2 * (K : ℝ) / (m : ℝ) + 1) := by
    by_cases hx : ((q.1 : ℤ) - (p.1 : ℤ)).natAbs = m
    · have hcard_eq : (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card =
          ∑ x : Fin M, (Finset.univ.filter (fun y : Fin M =>
            (((q.1 : ℤ) - (p.1 : ℤ)) * (y : ℤ) -
              (((q.1 : ℤ) - (p.1 : ℤ)) * (p.2 : ℤ) +
                ((x : ℤ) - (p.1 : ℤ)) * ((q.2 : ℤ) - (p.2 : ℤ)))).natAbs < K)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        have heq : crossInt p q (x, y) =
            ((q.1 : ℤ) - (p.1 : ℤ)) * (y : ℤ) -
              (((q.1 : ℤ) - (p.1 : ℤ)) * (p.2 : ℤ) +
                ((x : ℤ) - (p.1 : ℤ)) * ((q.2 : ℤ) - (p.2 : ℤ))) := by
          unfold crossInt; ring
        rw [heq]
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ x : Fin M, ((Finset.univ.filter (fun y : Fin M =>
              (((q.1 : ℤ) - (p.1 : ℤ)) * (y : ℤ) -
                (((q.1 : ℤ) - (p.1 : ℤ)) * (p.2 : ℤ) +
                  ((x : ℤ) - (p.1 : ℤ)) * ((q.2 : ℤ) - (p.2 : ℤ)))).natAbs < K)).card : ℝ)
          ≤ ∑ _x : Fin M, (2 * (K : ℝ) / (m : ℝ) + 1) :=
              Finset.sum_le_sum fun x _ => hstrip1d _ hx _
        _ = (M : ℝ) * (2 * (K : ℝ) / (m : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have hy : ((q.2 : ℤ) - (p.2 : ℤ)).natAbs = m := by
        have hdef : m = max ((q.1 : ℤ) - (p.1 : ℤ)).natAbs ((q.2 : ℤ) - (p.2 : ℤ)).natAbs := rfl
        omega
      have hcard_eq : (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card =
          ∑ y : Fin M, (Finset.univ.filter (fun x : Fin M =>
            (((q.2 : ℤ) - (p.2 : ℤ)) * (x : ℤ) -
              (((q.2 : ℤ) - (p.2 : ℤ)) * (p.1 : ℤ) +
                ((q.1 : ℤ) - (p.1 : ℤ)) * ((y : ℤ) - (p.2 : ℤ)))).natAbs < K)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have heq : -crossInt p q (x, y) =
            ((q.2 : ℤ) - (p.2 : ℤ)) * (x : ℤ) -
              (((q.2 : ℤ) - (p.2 : ℤ)) * (p.1 : ℤ) +
                ((q.1 : ℤ) - (p.1 : ℤ)) * ((y : ℤ) - (p.2 : ℤ))) := by
          unfold crossInt; ring
        rw [← Int.natAbs_neg (crossInt p q (x, y)), heq]
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ y : Fin M, ((Finset.univ.filter (fun x : Fin M =>
              (((q.2 : ℤ) - (p.2 : ℤ)) * (x : ℤ) -
                (((q.2 : ℤ) - (p.2 : ℤ)) * (p.1 : ℤ) +
                  ((q.1 : ℤ) - (p.1 : ℤ)) * ((y : ℤ) - (p.2 : ℤ)))).natAbs < K)).card : ℝ)
          ≤ ∑ _y : Fin M, (2 * (K : ℝ) / (m : ℝ) + 1) :=
              Finset.sum_le_sum fun y _ => hstrip1d _ hy _
        _ = (M : ℝ) * (2 * (K : ℝ) / (m : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_le : (M : ℝ) ≤ (K : ℝ) * (M : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hmM
    have h2 : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast hMK
    nlinarith
  have hrew : (M : ℝ) * (2 * (K : ℝ) / (m : ℝ) + 1) =
      2 * (K : ℝ) * (M : ℝ) / (m : ℝ) + (M : ℝ) := by ring
  have hsum3 : 2 * (K : ℝ) * (M : ℝ) / (m : ℝ) + (K : ℝ) * (M : ℝ) / (m : ℝ) =
      3 * (K : ℝ) * (M : ℝ) / (m : ℝ) := by ring
  change ((Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card : ℝ) ≤
    3 * (K : ℝ) * (M : ℝ) / (m : ℝ)
  linarith

lemma sum_inv_Ico_le_two_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ico 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have hmain : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (m : ℝ) ≤
      1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := by omega
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
        have hih := ih hk1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkp_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hkp_pos)
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hkp_pos)] at hlog
        have hrew : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp [ne_of_gt hkp_pos]; ring
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
  by_cases hM1 : M = 1
  · subst hM1; simp
  · have hM2 : 1 ≤ M - 1 := by omega
    have hsub : Finset.Ico 1 M = Finset.Ico 1 ((M - 1) + 1) := by congr 1; omega
    rw [hsub]
    have h1 := hmain (M - 1) hM2
    have hlog : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < M - 1)) ?_
      exact_mod_cast (by omega : M - 1 ≤ M)
    linarith

def gridEdges (M K : ℕ) : Finset (Finset (Grid M)) :=
  Finset.univ.filter (fun e => e.card = 3 ∧
    ∀ p ∈ e, ∀ q ∈ e, ∀ r ∈ e, p ≠ q → q ≠ r → p ≠ r → (crossInt p q r).natAbs < K)

lemma mem_gridEdges_triple {M K : ℕ} {p q r : Grid M}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    ({p, q, r} : Finset (Grid M)) ∈ gridEdges M K ↔ (crossInt p q r).natAbs < K := by
  simp only [gridEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : ({p, q, r} : Finset (Grid M)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hqr]
    simp [hpq, hpr]
  constructor
  · rintro ⟨_, hall⟩
    exact hall p (by simp) q (by simp) r (by simp) hpq hqr hpr
  · intro hK
    refine ⟨hcard, ?_⟩
    intro a ha b hb c hc hab hbc hac
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rw [natAbs_crossInt_perm ha hb hc hab hbc hac]
    exact hK

lemma card_gridEdges_le (M K : ℕ) (hMK : M ≤ K) :
    ((gridEdges M K).card : ℝ) ≤ 36 * (K : ℝ) * (M : ℝ) ^ 4 := by
  have hsub : gridEdges M K ⊆ (Finset.univ : Finset (Grid M)).biUnion fun p =>
      (Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
        (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).image
          (fun r => ({p, q, r} : Finset (Grid M))) := by
    intro e he
    have hc := (Finset.mem_filter.mp he).2.1
    rcases Finset.card_eq_three.mp hc with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hK := (mem_gridEdges_triple hab hbc hac).mp he
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩,
       Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩⟩⟩
  have hcard_nat : (gridEdges M K).card ≤
      ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
        (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card := by
    calc (gridEdges M K).card
        ≤ ((Finset.univ : Finset (Grid M)).biUnion fun p =>
            (Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
              (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).image
                (fun r => ({p, q, r} : Finset (Grid M)))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Grid M,
            ((Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
              (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).image
                (fun r => ({p, q, r} : Finset (Grid M)))).card := Finset.card_biUnion_le
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            ((Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).image
              (fun r => ({p, q, r} : Finset (Grid M)))).card :=
            Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            (Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.card_image_le
  have hT_R : ((gridEdges M K).card : ℝ) ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
      3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ) := by
    calc ((gridEdges M K).card : ℝ)
        ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            ((Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)).card : ℝ) := by
            exact_mod_cast hcard_nat
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq =>
            card_bad_third_le K hMK (Ne.symm (Finset.mem_filter.mp hq).2)
  have hinner : ∀ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
      3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ) ≤ 36 * (K : ℝ) * (M : ℝ) ^ 2 := by
    intro p
    have hmaps : ∀ q ∈ Finset.univ.filter (fun q => q ≠ p), linf p q ∈ Finset.Ico 1 M := fun q hq =>
      Finset.mem_Ico.mpr ⟨linf_pos_of_ne (Ne.symm (Finset.mem_filter.mp hq).2), linf_lt p q⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ m ∈ Finset.Ico 1 M,
          ∑ q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
            3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)
        = ∑ m ∈ Finset.Ico 1 M,
            (((Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m)).card : ℝ) *
              (3 * (K : ℝ) * (M : ℝ) / (m : ℝ)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hcon : ∑ q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
                3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ) =
                ∑ _q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
                  3 * (K : ℝ) * (M : ℝ) / (m : ℝ) :=
              Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
            rw [hcon, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Ico 1 M, (12 * (m : ℝ)) * (3 * (K : ℝ) * (M : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hcard : (((Finset.univ.filter (fun q => q ≠ p)).filter
                (fun q => linf p q = m)).card : ℝ) ≤ 12 * (m : ℝ) := by
              have hsub2 : (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m) ⊆
                  Finset.univ.filter (fun q => linf p q = m) := fun q hq =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
              exact_mod_cast (Finset.card_le_card hsub2).trans (card_linf_eq_le p m hm1)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _m ∈ Finset.Ico 1 M, 36 * (K : ℝ) * (M : ℝ) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_pos : (m : ℝ) ≠ 0 := by
              exact_mod_cast (by have := (Finset.mem_Ico.mp hm).1; omega : m ≠ 0)
            field_simp [hm_pos]
            ring
      _ ≤ 36 * (K : ℝ) * (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
            have hnn : (0 : ℝ) ≤ 36 * (K : ℝ) * (M : ℝ) := by positivity
            nlinarith
  calc ((gridEdges M K).card : ℝ)
      ≤ ∑ _p : Grid M, 36 * (K : ℝ) * (M : ℝ) ^ 2 :=
          hT_R.trans (Finset.sum_le_sum fun p _ => hinner p)
    _ = 36 * (K : ℝ) * (M : ℝ) ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring

def cycles2 (M K : ℕ) : Finset (Finset (Grid M)) :=
  (((gridEdges M K) ×ˢ (gridEdges M K)).filter
    (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2)).image (fun p => p.1 ∪ p.2)

lemma card_mem_cycles2 {M K : ℕ} {C : Finset (Grid M)} (hC : C ∈ cycles2 M K) : C.card = 4 := by
  rcases Finset.mem_image.mp hC with ⟨⟨e1, e2⟩, hmem, rfl⟩
  have hf := Finset.mem_filter.mp hmem
  have h1 : e1.card = 3 := (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).1).2.1
  have h2 : e2.card = 3 := (Finset.mem_filter.mp (Finset.mem_product.mp hf.1).2).2.1
  have hint : (e1 ∩ e2).card = 2 := hf.2.2
  have hu := Finset.card_union_add_card_inter e1 e2
  dsimp only
  omega

lemma card_cycles2_le (M K : ℕ) (hM : 1 ≤ M) (hMK : M ≤ K) :
    ((cycles2 M K).card : ℝ) ≤ 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 4 * (1 + Real.log (M : ℝ)) := by
  let B : Grid M → Grid M → Finset (Grid M) := fun p q =>
    Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)
  have hsub : cycles2 M K ⊆ (Finset.univ : Finset (Grid M)).biUnion fun p =>
      (Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
        ((B p q) ×ˢ (B p q)).image (fun rs => ({p, q, rs.1, rs.2} : Finset (Grid M))) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨⟨e1, e2⟩, hmem, rfl⟩
    have hf := Finset.mem_filter.mp hmem
    have he1 := (Finset.mem_product.mp hf.1).1
    have he2 := (Finset.mem_product.mp hf.1).2
    have hc1 : e1.card = 3 := (Finset.mem_filter.mp he1).2.1
    have hc2 : e2.card = 3 := (Finset.mem_filter.mp he2).2.1
    rcases Finset.card_eq_two.mp hf.2.2 with ⟨a, b, hab, hab_eq⟩
    have ha1 : a ∈ e1 := (Finset.mem_inter.mp (by rw [hab_eq]; simp)).1
    have hb1 : b ∈ e1 := (Finset.mem_inter.mp (by rw [hab_eq]; simp)).1
    have ha2 : a ∈ e2 := (Finset.mem_inter.mp (by rw [hab_eq]; simp)).2
    have hb2 : b ∈ e2 := (Finset.mem_inter.mp (by rw [hab_eq]; simp)).2
    have hd1 : (e1 \ {a, b}).card = 1 := by
      have hsub1 : ({a, b} : Finset (Grid M)) ⊆ e1 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha1
        · rw [Finset.mem_singleton.mp hx']; exact hb1
      have := Finset.card_sdiff_add_card_eq_card hsub1
      rw [Finset.card_pair hab] at this
      omega
    have hd2 : (e2 \ {a, b}).card = 1 := by
      have hsub2 : ({a, b} : Finset (Grid M)) ⊆ e2 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ha2
        · rw [Finset.mem_singleton.mp hx']; exact hb2
      have := Finset.card_sdiff_add_card_eq_card hsub2
      rw [Finset.card_pair hab] at this
      omega
    rcases Finset.card_eq_one.mp hd1 with ⟨r1, hr1⟩
    rcases Finset.card_eq_one.mp hd2 with ⟨r2, hr2⟩
    have hr1_mem : r1 ∈ e1 \ {a, b} := by rw [hr1]; simp
    have hr2_mem : r2 ∈ e2 \ {a, b} := by rw [hr2]; simp
    have hr1_e1 : r1 ∈ e1 := (Finset.mem_sdiff.mp hr1_mem).1
    have hr1_ne : r1 ≠ a ∧ r1 ≠ b := by
      have := (Finset.mem_sdiff.mp hr1_mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    have hr2_e2 : r2 ∈ e2 := (Finset.mem_sdiff.mp hr2_mem).1
    have hr2_ne : r2 ≠ a ∧ r2 ≠ b := by
      have := (Finset.mem_sdiff.mp hr2_mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    have hK1 : r1 ∈ B a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he1).2.2 a ha1 b hb1 r1 hr1_e1 hab hr1_ne.2.symm hr1_ne.1.symm⟩
    have hK2 : r2 ∈ B a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he2).2.2 a ha2 b hb2 r2 hr2_e2 hab hr2_ne.2.symm hr2_ne.1.symm⟩
    have he1_eq : e1 = {a, b, r1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hc1, Finset.card_insert_of_notMem (by simp [hab, hr1_ne.1.symm]),
          Finset.card_pair hr1_ne.2.symm]
    have he2_eq : e2 = {a, b, r2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hc2, Finset.card_insert_of_notMem (by simp [hab, hr2_ne.1.symm]),
          Finset.card_pair hr2_ne.2.symm]
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩,
       Finset.mem_image.mpr ⟨(r1, r2), Finset.mem_product.mpr ⟨hK1, hK2⟩, ?_⟩⟩⟩
    dsimp only
    rw [he1_eq, he2_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hcard_nat : (cycles2 M K).card ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
      (B p q).card ^ 2 := by
    calc (cycles2 M K).card
        ≤ ((Finset.univ : Finset (Grid M)).biUnion fun p =>
            (Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
              ((B p q) ×ˢ (B p q)).image
                (fun rs => ({p, q, rs.1, rs.2} : Finset (Grid M)))).card := Finset.card_le_card hsub
      _ ≤ ∑ p : Grid M,
            ((Finset.univ.filter (fun q : Grid M => q ≠ p)).biUnion fun q =>
              ((B p q) ×ˢ (B p q)).image
                (fun rs => ({p, q, rs.1, rs.2} : Finset (Grid M)))).card := Finset.card_biUnion_le
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            (((B p q) ×ˢ (B p q)).image
              (fun rs => ({p, q, rs.1, rs.2} : Finset (Grid M)))).card :=
            Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p), (B p q).card ^ 2 := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            calc (((B p q) ×ˢ (B p q)).image _).card
                ≤ ((B p q) ×ˢ (B p q)).card := Finset.card_image_le
              _ = (B p q).card ^ 2 := by rw [Finset.card_product, sq]
  have hstep : ((cycles2 M K).card : ℝ) ≤
      ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
        (3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)) ^ 2 := by
    calc ((cycles2 M K).card : ℝ)
        ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p), ((B p q).card : ℝ) ^ 2 := by
            exact_mod_cast hcard_nat
      _ ≤ ∑ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
            (3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq =>
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (card_bad_third_le K hMK (Ne.symm (Finset.mem_filter.mp hq).2)) 2
  have hinner : ∀ p : Grid M, ∑ q ∈ Finset.univ.filter (fun q => q ≠ p),
      (3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)) ^ 2 ≤
      108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) := by
    intro p
    have hmaps : ∀ q ∈ Finset.univ.filter (fun q => q ≠ p), linf p q ∈ Finset.Ico 1 M := fun q hq =>
      Finset.mem_Ico.mpr ⟨linf_pos_of_ne (Ne.symm (Finset.mem_filter.mp hq).2), linf_lt p q⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ m ∈ Finset.Ico 1 M,
          ∑ q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
            (3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)) ^ 2
        = ∑ m ∈ Finset.Ico 1 M,
            (((Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m)).card : ℝ) *
              (3 * (K : ℝ) * (M : ℝ) / (m : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hc : ∑ q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
                (3 * (K : ℝ) * (M : ℝ) / (linf p q : ℝ)) ^ 2 =
                ∑ _q ∈ (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m),
                  (3 * (K : ℝ) * (M : ℝ) / (m : ℝ)) ^ 2 :=
              Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
            rw [hc, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Ico 1 M, (12 * (m : ℝ)) * (3 * (K : ℝ) * (M : ℝ) / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hcard : (((Finset.univ.filter (fun q => q ≠ p)).filter
                (fun q => linf p q = m)).card : ℝ) ≤ 12 * (m : ℝ) := by
              have hsub2 : (Finset.univ.filter (fun q => q ≠ p)).filter (fun q => linf p q = m) ⊆
                  Finset.univ.filter (fun q => linf p q = m) := fun q hq =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
              exact_mod_cast (Finset.card_le_card hsub2).trans (card_linf_eq_le p m hm1)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * ∑ m ∈ Finset.Ico 1 M, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_pos : (m : ℝ) ≠ 0 := by
              exact_mod_cast (by have := (Finset.mem_Ico.mp hm).1; omega : m ≠ 0)
            field_simp [hm_pos]
            ring
      _ ≤ 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Ico_le_two_add_log M hM) (by positivity)
  calc ((cycles2 M K).card : ℝ)
      ≤ ∑ _p : Grid M, 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 * (1 + Real.log (M : ℝ)) :=
          hstep.trans (Finset.sum_le_sum fun p _ => hinner p)
    _ = 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 4 * (1 + Real.log (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

def cycles3 (M K : ℕ) : Finset (Finset (Grid M)) :=
  (((gridEdges M K) ×ˢ (gridEdges M K) ×ˢ (gridEdges M K)).filter (fun t =>
    (t.1 ∪ t.2.1 ∪ t.2.2).card = 6 ∧
    (t.1 ∩ t.2.1).card = 1 ∧ (t.2.1 ∩ t.2.2).card = 1 ∧ (t.2.2 ∩ t.1).card = 1)).image
    (fun t => t.1 ∪ t.2.1 ∪ t.2.2)

lemma card_mem_cycles3 {M K : ℕ} {C : Finset (Grid M)} (hC : C ∈ cycles3 M K) : C.card = 6 := by
  rcases Finset.mem_image.mp hC with ⟨t, hmem, rfl⟩
  exact (Finset.mem_filter.mp hmem).2.1

lemma sum_inv_triple_linf_le (M : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t : Grid M × Grid M × Grid M =>
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2),
      (1 : ℝ) / ((linf t.1 t.2.1 : ℝ) * (linf t.2.1 t.2.2 : ℝ) * (linf t.2.2 t.1 : ℝ)) ≤
      864 * (M : ℝ) ^ 3 := by
  let U := Finset.univ.filter (fun t : Grid M × Grid M × Grid M =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
  let Ord := U.filter (fun t => linf t.1 t.2.1 ≤ linf t.2.1 t.2.2 ∧
    linf t.2.1 t.2.2 ≤ linf t.2.2 t.1)
  let f : Grid M × Grid M × Grid M → ℝ := fun t =>
    (1 : ℝ) / ((linf t.1 t.2.1 : ℝ) * (linf t.2.1 t.2.2 : ℝ) * (linf t.2.2 t.1 : ℝ))
  have hf_nn : ∀ t, 0 ≤ f t := fun t => by dsimp [f]; positivity
  have hord_bound : ∑ t ∈ Ord, f t ≤ 144 * (M : ℝ) ^ 3 := by
    have h1 : ∑ t ∈ Ord, f t ≤
        ∑ v1 : Grid M, ∑ v2 ∈ Finset.univ.filter (fun q => q ≠ v1),
          ∑ v3 ∈ Finset.univ.filter (fun r => r ≠ v2 ∧ linf v1 v2 ≤ linf v2 r),
            (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) ^ 2) := by
      have hrew : ∑ t ∈ Ord, f t =
          ∑ v1 : Grid M, ∑ v2 : Grid M, ∑ v3 : Grid M,
            if (v1, v2, v3) ∈ Ord then f (v1, v2, v3) else 0 := by
        have hOrd_eq : Ord = Finset.univ.filter (fun t => t ∈ Ord) := by ext t; simp
        conv_lhs => rw [hOrd_eq, Finset.sum_filter]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v1 _ => Fintype.sum_prod_type _
      rw [hrew]
      refine Finset.sum_le_sum fun v1 _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v2 _ => ?_
      by_cases hv21 : v2 = v1
      · subst hv21
        simp only [ne_eq, not_true_eq_false, ite_false]
        refine Finset.sum_nonpos fun v3 _ => ?_
        have hnot : (v2, v2, v3) ∉ Ord := fun h =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 rfl
        simp only [hnot, ite_false, le_refl]
      · simp only [ne_eq, hv21, not_false_eq_true, ite_true]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun v3 _ => ?_
        by_cases hmem : (v1, v2, v3) ∈ Ord
        · have hU := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
          have hO := (Finset.mem_filter.mp hmem).2
          dsimp only at hU hO
          have hcond : v3 ≠ v2 ∧ linf v1 v2 ≤ linf v2 v3 := ⟨Ne.symm hU.2.1, hO.1⟩
          simp only [hmem, hcond, ite_true]
          dsimp [f]
          have ha : (0 : ℝ) < (linf v1 v2 : ℝ) := by
            exact_mod_cast (by have := linf_pos_of_ne hU.1; omega : 0 < linf v1 v2)
          have hb : (0 : ℝ) < (linf v2 v3 : ℝ) := by
            exact_mod_cast (by have := linf_pos_of_ne hU.2.1; omega : 0 < linf v2 v3)
          have hc : (linf v2 v3 : ℝ) ≤ (linf v3 v1 : ℝ) := by exact_mod_cast hO.2
          have hden : (linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) ^ 2 ≤
              (linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) * (linf v3 v1 : ℝ) := by
            rw [sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left hc (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hden
        · simp only [hmem, ite_false]
          split_ifs <;> positivity
    have hinner : ∀ v1 : Grid M, ∑ v2 ∈ Finset.univ.filter (fun q => q ≠ v1),
        ∑ v3 ∈ Finset.univ.filter (fun r => r ≠ v2 ∧ linf v1 v2 ≤ linf v2 r),
          (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) ^ 2) ≤ 144 * (M : ℝ) := by
      intro v1
      have hstep3 : ∀ v2 ∈ Finset.univ.filter (fun q => q ≠ v1),
          ∑ v3 ∈ Finset.univ.filter (fun r => r ≠ v2 ∧ linf v1 v2 ≤ linf v2 r),
            (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) ^ 2) ≤
          (12 / (linf v1 v2 : ℝ)) * ∑ b ∈ Finset.Ico (linf v1 v2) M, (1 : ℝ) / (b : ℝ) := by
        intro v2 hv2
        let S3 := Finset.univ.filter (fun r : Grid M => r ≠ v2 ∧ linf v1 v2 ≤ linf v2 r)
        have hmaps : ∀ r ∈ S3, linf v2 r ∈ Finset.Ico (linf v1 v2) M := fun r hr =>
          Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2.2, linf_lt v2 r⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun b hb => ?_
        have hb1 : 1 ≤ b := le_trans (linf_pos_of_ne (Ne.symm (Finset.mem_filter.mp hv2).2))
          (Finset.mem_Ico.mp hb).1
        have hcon : ∑ r ∈ S3.filter (fun r => linf v2 r = b),
            (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 r : ℝ) ^ 2) =
            ((S3.filter (fun r => linf v2 r = b)).card : ℝ) *
              ((1 : ℝ) / ((linf v1 v2 : ℝ) * (b : ℝ) ^ 2)) := by
          have hc : ∑ r ∈ S3.filter (fun r => linf v2 r = b),
              (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 r : ℝ) ^ 2) =
              ∑ _r ∈ S3.filter (fun r => linf v2 r = b),
                (1 : ℝ) / ((linf v1 v2 : ℝ) * (b : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul]
        rw [hcon]
        have hcard : ((S3.filter (fun r => linf v2 r = b)).card : ℝ) ≤ 12 * (b : ℝ) := by
          have hsub : S3.filter (fun r => linf v2 r = b) ⊆
              Finset.univ.filter (fun r => linf v2 r = b) := fun r hr =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (card_linf_eq_le v2 b hb1)
        have hmul := mul_le_mul_of_nonneg_right hcard
          (by positivity : (0 : ℝ) ≤ 1 / ((linf v1 v2 : ℝ) * (b : ℝ) ^ 2))
        have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have ha_ne : (linf v1 v2 : ℝ) ≠ 0 := by
          exact_mod_cast (by have := linf_pos_of_ne (Ne.symm (Finset.mem_filter.mp hv2).2); omega :
            linf v1 v2 ≠ 0)
        have heq : 12 * (b : ℝ) * (1 / ((linf v1 v2 : ℝ) * (b : ℝ) ^ 2)) =
            12 / (linf v1 v2 : ℝ) * (1 / (b : ℝ)) := by
          field_simp [hb_ne, ha_ne]
        linarith
      have hmaps2 : ∀ v2 ∈ Finset.univ.filter (fun q => q ≠ v1), linf v1 v2 ∈ Finset.Ico 1 M :=
        fun v2 hv2 => Finset.mem_Ico.mpr ⟨linf_pos_of_ne (Ne.symm (Finset.mem_filter.mp hv2).2),
          linf_lt v1 v2⟩
      calc ∑ v2 ∈ Finset.univ.filter (fun q => q ≠ v1),
            ∑ v3 ∈ Finset.univ.filter (fun r => r ≠ v2 ∧ linf v1 v2 ≤ linf v2 r),
              (1 : ℝ) / ((linf v1 v2 : ℝ) * (linf v2 v3 : ℝ) ^ 2)
          ≤ ∑ v2 ∈ Finset.univ.filter (fun q => q ≠ v1),
              (12 / (linf v1 v2 : ℝ)) * ∑ b ∈ Finset.Ico (linf v1 v2) M, (1 : ℝ) / (b : ℝ) :=
              Finset.sum_le_sum hstep3
        _ = ∑ a ∈ Finset.Ico 1 M,
              ∑ v2 ∈ (Finset.univ.filter (fun q => q ≠ v1)).filter (fun q => linf v1 q = a),
                (12 / (linf v1 v2 : ℝ)) * ∑ b ∈ Finset.Ico (linf v1 v2) M, (1 : ℝ) / (b : ℝ) :=
              (Finset.sum_fiberwise_of_maps_to hmaps2 _).symm
        _ ≤ ∑ a ∈ Finset.Ico 1 M, (12 * (a : ℝ)) *
              ((12 / (a : ℝ)) * ∑ b ∈ Finset.Ico a M, (1 : ℝ) / (b : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
              let Sa := (Finset.univ.filter (fun q => q ≠ v1)).filter (fun q => linf v1 q = a)
              have hcon : ∑ v2 ∈ Sa,
                  (12 / (linf v1 v2 : ℝ)) * ∑ b ∈ Finset.Ico (linf v1 v2) M, (1 : ℝ) / (b : ℝ) =
                  (Sa.card : ℝ) *
                    ((12 / (a : ℝ)) * ∑ b ∈ Finset.Ico a M, (1 : ℝ) / (b : ℝ)) := by
                have hc : ∑ v2 ∈ Sa,
                    (12 / (linf v1 v2 : ℝ)) * ∑ b ∈ Finset.Ico (linf v1 v2) M, (1 : ℝ) / (b : ℝ) =
                    ∑ _v2 ∈ Sa,
                      (12 / (a : ℝ)) * ∑ b ∈ Finset.Ico a M, (1 : ℝ) / (b : ℝ) :=
                  Finset.sum_congr rfl fun v2 hv2 => by rw [(Finset.mem_filter.mp hv2).2]
                rw [hc, Finset.sum_const, nsmul_eq_mul]
              rw [hcon]
              have hcard : (Sa.card : ℝ) ≤ 12 * (a : ℝ) := by
                have hsub : Sa ⊆ Finset.univ.filter (fun q => linf v1 q = a) := fun q hq =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
                exact_mod_cast (Finset.card_le_card hsub).trans (card_linf_eq_le v1 a ha1)
              exact mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => by positivity))
        _ = 144 * ∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico a M, (1 : ℝ) / (b : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha_ne : (a : ℝ) ≠ 0 := by
                exact_mod_cast (by have := (Finset.mem_Ico.mp ha).1; omega : a ≠ 0)
              have : 12 * (a : ℝ) * (12 / (a : ℝ)) = 144 := by field_simp [ha_ne]; ring
              rw [← mul_assoc, this]
        _ = 144 * ∑ b ∈ Finset.Ico 1 M, ∑ a ∈ Finset.Ico 1 (b + 1), (1 : ℝ) / (b : ℝ) := by
              congr 1
              calc ∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico a M, (1 : ℝ) / (b : ℝ)
                  = ∑ a ∈ Finset.Ico 1 M, ∑ b ∈ Finset.Ico 1 M,
                      if a ≤ b then (1 : ℝ) / (b : ℝ) else 0 := by
                      refine Finset.sum_congr rfl fun a ha => ?_
                      rw [← Finset.sum_filter]
                      refine Finset.sum_congr ?_ (fun _ _ => rfl)
                      ext b
                      simp only [Finset.mem_Ico, Finset.mem_filter]
                      have := (Finset.mem_Ico.mp ha).1
                      omega
                _ = ∑ b ∈ Finset.Ico 1 M, ∑ a ∈ Finset.Ico 1 M,
                      if a ≤ b then (1 : ℝ) / (b : ℝ) else 0 := Finset.sum_comm
                _ = ∑ b ∈ Finset.Ico 1 M, ∑ a ∈ Finset.Ico 1 (b + 1), (1 : ℝ) / (b : ℝ) := by
                      refine Finset.sum_congr rfl fun b hb => ?_
                      rw [← Finset.sum_filter]
                      refine Finset.sum_congr ?_ (fun _ _ => rfl)
                      ext a
                      simp only [Finset.mem_Ico, Finset.mem_filter]
                      have := (Finset.mem_Ico.mp hb).2
                      omega
        _ ≤ 144 * (M : ℝ) := by
              have hsum : ∑ b ∈ Finset.Ico 1 M, ∑ _a ∈ Finset.Ico 1 (b + 1), (1 : ℝ) / (b : ℝ) =
                  ((M - 1 : ℕ) : ℝ) := by
                have h1 : ∀ b ∈ Finset.Ico 1 M,
                    ∑ _a ∈ Finset.Ico 1 (b + 1), (1 : ℝ) / (b : ℝ) = 1 := by
                  intro b hb
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                  have hb_ne : (b : ℝ) ≠ 0 := by
                    exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega : b ≠ 0)
                  have hsub : b + 1 - 1 = b := by omega
                  rw [hsub]
                  field_simp [hb_ne]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
              rw [hsum]
              have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
              linarith
    calc ∑ t ∈ Ord, f t
        ≤ ∑ _v1 : Grid M, 144 * (M : ℝ) := h1.trans (Finset.sum_le_sum fun v1 _ => hinner v1)
      _ = 144 * (M : ℝ) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
  let p1 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.1, t.2.1, t.2.2)
  let p2 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.1, t.2.2, t.2.1)
  let p3 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.2.1, t.1, t.2.2)
  let p4 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.2.1, t.2.2, t.1)
  let p5 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.2.2, t.1, t.2.1)
  let p6 : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M := fun t => (t.2.2, t.2.1, t.1)
  have hcover : U ⊆ Ord.image p1 ∪ Ord.image p2 ∪ Ord.image p3 ∪
      Ord.image p4 ∪ Ord.image p5 ∪ Ord.image p6 := by
    intro ⟨a, b, c⟩ ht
    have hne := (Finset.mem_filter.mp ht).2
    have h12 : linf a b = linf b a := linf_symm a b
    have h23 : linf b c = linf c b := linf_symm b c
    have h31 : linf c a = linf a c := linf_symm c a
    simp only [Finset.mem_union, Finset.mem_image, Ord, U, Finset.mem_filter, Finset.mem_univ,
      true_and, p1, p2, p3, p4, p5, p6]
    by_cases h1 : linf a b ≤ linf b c ∧ linf b c ≤ linf c a
    · left; left; left; left; left
      exact ⟨(a, b, c), ⟨hne, h1⟩, rfl⟩
    · by_cases h2 : linf a c ≤ linf c b ∧ linf c b ≤ linf b a
      · left; left; left; left; right
        exact ⟨(a, c, b), ⟨⟨hne.2.2, hne.2.1.symm, hne.1⟩, h2⟩, rfl⟩
      · by_cases h3 : linf b a ≤ linf a c ∧ linf a c ≤ linf c b
        · left; left; left; right
          exact ⟨(b, a, c), ⟨⟨hne.1.symm, hne.2.2, hne.2.1⟩, h3⟩, rfl⟩
        · by_cases h4 : linf c a ≤ linf a b ∧ linf a b ≤ linf b c
          · left; left; right
            exact ⟨(c, a, b), ⟨⟨hne.2.2.symm, hne.1, hne.2.1.symm⟩, h4⟩, rfl⟩
          · by_cases h5 : linf b c ≤ linf c a ∧ linf c a ≤ linf a b
            · left; right
              exact ⟨(b, c, a), ⟨⟨hne.2.1, hne.2.2.symm, hne.1.symm⟩, h5⟩, rfl⟩
            · right
              refine ⟨(c, b, a), ⟨⟨hne.2.1.symm, hne.1.symm, hne.2.2.symm⟩, ?_⟩, rfl⟩
              dsimp only
              rw [h12, h23, h31] at h1 h4 h5
              omega
  have himg_sum : ∀ g : Grid M × Grid M × Grid M → Grid M × Grid M × Grid M,
      (∀ t, f (g t) = f t) → ∑ t ∈ Ord.image g, f t ≤ ∑ t ∈ Ord, f t := by
    intro g hfg
    calc ∑ t ∈ Ord.image g, f t
        ≤ ∑ t ∈ Ord, f (g t) := Finset.sum_image_le_of_nonneg (fun t _ => hf_nn t)
      _ = ∑ t ∈ Ord, f t := Finset.sum_congr rfl fun t _ => hfg t
  have hf_p : (∀ t, f (p1 t) = f t) ∧ (∀ t, f (p2 t) = f t) ∧ (∀ t, f (p3 t) = f t) ∧
      (∀ t, f (p4 t) = f t) ∧ (∀ t, f (p5 t) = f t) ∧ (∀ t, f (p6 t) = f t) := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨a, b, c⟩; dsimp [f, p2]; rw [linf_symm a c, linf_symm c b, linf_symm b a]; ring
    · intro ⟨a, b, c⟩; dsimp [f, p3]; rw [linf_symm b a, linf_symm a c, linf_symm c b]; ring
    · intro ⟨a, b, c⟩; dsimp [f, p4]; ring
    · intro ⟨a, b, c⟩; dsimp [f, p5]; ring
    · intro ⟨a, b, c⟩; dsimp [f, p6]; rw [linf_symm c b, linf_symm b a, linf_symm a c]; ring
  have hU_le : ∑ t ∈ U, f t ≤
      ∑ t ∈ Ord.image p1, f t + ∑ t ∈ Ord.image p2, f t + ∑ t ∈ Ord.image p3, f t +
      ∑ t ∈ Ord.image p4, f t + ∑ t ∈ Ord.image p5, f t + ∑ t ∈ Ord.image p6, f t := by
    calc ∑ t ∈ U, f t
        ≤ ∑ t ∈ Ord.image p1 ∪ Ord.image p2 ∪ Ord.image p3 ∪
            Ord.image p4 ∪ Ord.image p5 ∪ Ord.image p6, f t :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun t _ _ => hf_nn t)
      _ ≤ _ := by
            have u1 := sum_union_le_of_nonneg hf_nn
              (s := Ord.image p1 ∪ Ord.image p2 ∪ Ord.image p3 ∪ Ord.image p4 ∪ Ord.image p5)
              (t := Ord.image p6)
            have u2 := sum_union_le_of_nonneg hf_nn
              (s := Ord.image p1 ∪ Ord.image p2 ∪ Ord.image p3 ∪ Ord.image p4)
              (t := Ord.image p5)
            have u3 := sum_union_le_of_nonneg hf_nn
              (s := Ord.image p1 ∪ Ord.image p2 ∪ Ord.image p3)
              (t := Ord.image p4)
            have u4 := sum_union_le_of_nonneg hf_nn
              (s := Ord.image p1 ∪ Ord.image p2)
              (t := Ord.image p3)
            have u5 := sum_union_le_of_nonneg hf_nn
              (s := Ord.image p1) (t := Ord.image p2)
            linarith
  have s1 := himg_sum p1 hf_p.1
  have s2 := himg_sum p2 hf_p.2.1
  have s3 := himg_sum p3 hf_p.2.2.1
  have s4 := himg_sum p4 hf_p.2.2.2.1
  have s5 := himg_sum p5 hf_p.2.2.2.2.1
  have s6 := himg_sum p6 hf_p.2.2.2.2.2
  linarith

lemma card_cycles3_le (M K : ℕ) (hMK : M ≤ K) :
    ((cycles3 M K).card : ℝ) ≤ 23328 * (K : ℝ) ^ 3 * (M : ℝ) ^ 6 := by
  let U := Finset.univ.filter (fun t : Grid M × Grid M × Grid M =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
  let B : Grid M → Grid M → Finset (Grid M) := fun p q =>
    Finset.univ.filter (fun r : Grid M => (crossInt p q r).natAbs < K)
  have hsub : cycles3 M K ⊆ U.biUnion fun t =>
      ((B t.1 t.2.1) ×ˢ (B t.2.1 t.2.2) ×ˢ (B t.2.2 t.1)).image
        (fun u => ({t.1, t.2.1, t.2.2, u.1, u.2.1, u.2.2} : Finset (Grid M))) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨⟨e1, e2, e3⟩, hmem, rfl⟩
    have hf := Finset.mem_filter.mp hmem
    have he1 := (Finset.mem_product.mp hf.1).1
    have he2 := (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).1
    have he3 := (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2
    have hc1 : e1.card = 3 := (Finset.mem_filter.mp he1).2.1
    have hc2 : e2.card = 3 := (Finset.mem_filter.mp he2).2.1
    have hc3 : e3.card = 3 := (Finset.mem_filter.mp he3).2.1
    have hcard6 : (e1 ∪ e2 ∪ e3).card = 6 := hf.2.1
    have h12c : (e1 ∩ e2).card = 1 := hf.2.2.1
    have h23c : (e2 ∩ e3).card = 1 := hf.2.2.2.1
    have h31c : (e3 ∩ e1).card = 1 := hf.2.2.2.2
    rcases Finset.card_eq_one.mp h12c with ⟨v1, hv1_eq⟩
    rcases Finset.card_eq_one.mp h23c with ⟨v2, hv2_eq⟩
    rcases Finset.card_eq_one.mp h31c with ⟨v3, hv3_eq⟩
    have hv1 : v1 ∈ e1 ∩ e2 := by rw [hv1_eq]; exact Finset.mem_singleton_self v1
    have hv2 : v2 ∈ e2 ∩ e3 := by rw [hv2_eq]; exact Finset.mem_singleton_self v2
    have hv3 : v3 ∈ e3 ∩ e1 := by rw [hv3_eq]; exact Finset.mem_singleton_self v3
    have hv1_1 : v1 ∈ e1 := (Finset.mem_inter.mp hv1).1
    have hv1_2 : v1 ∈ e2 := (Finset.mem_inter.mp hv1).2
    have hv2_2 : v2 ∈ e2 := (Finset.mem_inter.mp hv2).1
    have hv2_3 : v2 ∈ e3 := (Finset.mem_inter.mp hv2).2
    have hv3_3 : v3 ∈ e3 := (Finset.mem_inter.mp hv3).1
    have hv3_1 : v3 ∈ e1 := (Finset.mem_inter.mp hv3).2
    have htriple0 : ((e1 ∩ e3) ∩ (e2 ∩ e3)).card = 0 := by
      have h12u := Finset.card_union_add_card_inter e1 e2
      have hu123 := Finset.card_union_add_card_inter (e1 ∪ e2) e3
      have hdist : (e1 ∪ e2) ∩ e3 = (e1 ∩ e3) ∪ (e2 ∩ e3) :=
        Finset.union_inter_distrib_right _ _ _
      have hinc := Finset.card_union_add_card_inter (e1 ∩ e3) (e2 ∩ e3)
      rw [← hdist] at hinc
      have h13c : (e1 ∩ e3).card = 1 := by rw [Finset.inter_comm]; exact h31c
      omega
    have hv_ne : v1 ≠ v2 ∧ v2 ≠ v3 ∧ v3 ≠ v1 := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq; subst heq
        have hw : v1 ∈ (e1 ∩ e3) ∩ (e2 ∩ e3) :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv1_1, hv2_3⟩,
            Finset.mem_inter.mpr ⟨hv1_2, hv2_3⟩⟩
        have := Finset.card_pos.mpr ⟨v1, hw⟩; omega
      · intro heq; subst heq
        have hw : v2 ∈ (e1 ∩ e3) ∩ (e2 ∩ e3) :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv3_1, hv2_3⟩,
            Finset.mem_inter.mpr ⟨hv2_2, hv2_3⟩⟩
        have := Finset.card_pos.mpr ⟨v2, hw⟩; omega
      · intro heq; subst heq
        have hw : v3 ∈ (e1 ∩ e3) ∩ (e2 ∩ e3) :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv3_1, hv3_3⟩,
            Finset.mem_inter.mpr ⟨hv1_2, hv3_3⟩⟩
        have := Finset.card_pos.mpr ⟨v3, hw⟩; omega
    have hrem : ∀ (e : Finset (Grid M)) (x y : Grid M),
        e.card = 3 → x ∈ e → y ∈ e → x ≠ y → ∃ z ∈ e, z ≠ x ∧ z ≠ y ∧ e = {x, y, z} := by
      intro e x y hc hx hy hxy
      have hsub' : ({x, y} : Finset (Grid M)) ⊆ e := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hx
        · rw [Finset.mem_singleton.mp hw']; exact hy
      have hd : (e \ {x, y}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub'
        rw [Finset.card_pair hxy] at this; omega
      rcases Finset.card_eq_one.mp hd with ⟨z, hz⟩
      have hzm : z ∈ e \ {x, y} := by rw [hz]; simp
      have hze : z ∈ e := (Finset.mem_sdiff.mp hzm).1
      have hzne : z ≠ x ∧ z ≠ y := by
        have := (Finset.mem_sdiff.mp hzm).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
      refine ⟨z, hze, hzne.1, hzne.2, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [hc, Finset.card_insert_of_notMem (by simp [hxy, hzne.1.symm]),
          Finset.card_pair hzne.2.symm]
    rcases hrem e2 v1 v2 hc2 hv1_2 hv2_2 hv_ne.1 with ⟨u1, hu1_e2, hu1_1, hu1_2, he2_eq⟩
    rcases hrem e3 v2 v3 hc3 hv2_3 hv3_3 hv_ne.2.1 with ⟨u2, hu2_e3, hu2_2, hu2_3, he3_eq⟩
    rcases hrem e1 v3 v1 hc1 hv3_1 hv1_1 hv_ne.2.2 with ⟨u3, hu3_e1, hu3_3, hu3_1, he1_eq⟩
    have hK1 : u1 ∈ B v1 v2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he2).2.2 v1 hv1_2 v2 hv2_2 u1 hu1_e2 hv_ne.1 hu1_2.symm hu1_1.symm⟩
    have hK2 : u2 ∈ B v2 v3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he3).2.2 v2 hv2_3 v3 hv3_3 u2 hu2_e3 hv_ne.2.1 hu2_3.symm hu2_2.symm⟩
    have hK3 : u3 ∈ B v3 v1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp he1).2.2 v3 hv3_1 v1 hv1_1 u3 hu3_e1 hv_ne.2.2 hu3_1.symm hu3_3.symm⟩
    refine Finset.mem_biUnion.mpr ⟨(v1, v2, v3),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne.1, hv_ne.2.1, hv_ne.2.2.symm⟩,
      Finset.mem_image.mpr ⟨(u1, u2, u3),
        Finset.mem_product.mpr ⟨hK1, Finset.mem_product.mpr ⟨hK2, hK3⟩⟩, ?_⟩⟩
    dsimp only
    rw [he1_eq, he2_eq, he3_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hcard_nat : (cycles3 M K).card ≤ ∑ t ∈ U,
      (B t.1 t.2.1).card * (B t.2.1 t.2.2).card * (B t.2.2 t.1).card := by
    calc (cycles3 M K).card
        ≤ (U.biUnion fun t =>
            ((B t.1 t.2.1) ×ˢ (B t.2.1 t.2.2) ×ˢ (B t.2.2 t.1)).image
              (fun u => ({t.1, t.2.1, t.2.2, u.1, u.2.1, u.2.2} : Finset (Grid M)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ t ∈ U,
            (((B t.1 t.2.1) ×ˢ (B t.2.1 t.2.2) ×ˢ (B t.2.2 t.1)).image
              (fun u => ({t.1, t.2.1, t.2.2, u.1, u.2.1, u.2.2} : Finset (Grid M)))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ t ∈ U, (B t.1 t.2.1).card * (B t.2.1 t.2.2).card * (B t.2.2 t.1).card := by
            refine Finset.sum_le_sum fun t _ => ?_
            calc (((B t.1 t.2.1) ×ˢ (B t.2.1 t.2.2) ×ˢ (B t.2.2 t.1)).image _).card
                ≤ ((B t.1 t.2.1) ×ˢ (B t.2.1 t.2.2) ×ˢ (B t.2.2 t.1)).card := Finset.card_image_le
              _ = (B t.1 t.2.1).card * (B t.2.1 t.2.2).card * (B t.2.2 t.1).card := by
                  rw [Finset.card_product, Finset.card_product, mul_assoc]
  calc ((cycles3 M K).card : ℝ)
      ≤ ∑ t ∈ U, ((B t.1 t.2.1).card : ℝ) * ((B t.2.1 t.2.2).card : ℝ) *
          ((B t.2.2 t.1).card : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ t ∈ U,
          (3 * (K : ℝ) * (M : ℝ) / (linf t.1 t.2.1 : ℝ)) *
          (3 * (K : ℝ) * (M : ℝ) / (linf t.2.1 t.2.2 : ℝ)) *
          (3 * (K : ℝ) * (M : ℝ) / (linf t.2.2 t.1 : ℝ)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hne := (Finset.mem_filter.mp ht).2
          have b1 := card_bad_third_le K hMK hne.1
          have b2 := card_bad_third_le K hMK hne.2.1
          have b3 := card_bad_third_le K hMK hne.2.2.symm
          have p1 : (0 : ℝ) ≤ 3 * (K : ℝ) * (M : ℝ) / (linf t.1 t.2.1 : ℝ) := by positivity
          have p2 : (0 : ℝ) ≤ 3 * (K : ℝ) * (M : ℝ) / (linf t.2.1 t.2.2 : ℝ) := by positivity
          exact mul_le_mul (mul_le_mul b1 b2 (Nat.cast_nonneg _) p1) b3
            (Nat.cast_nonneg _) (mul_nonneg p1 p2)
    _ = 27 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 *
          ∑ t ∈ U, (1 : ℝ) /
            ((linf t.1 t.2.1 : ℝ) * (linf t.2.1 t.2.2 : ℝ) * (linf t.2.2 t.1 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
    _ ≤ 27 * (K : ℝ) ^ 3 * (M : ℝ) ^ 3 * (864 * (M : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (sum_inv_triple_linf_le M) (by positivity)
    _ = 23328 * (K : ℝ) ^ 3 * (M : ℝ) ^ 6 := by ring

lemma exists_clean_locally_sparse_subset (M K d : ℕ) (hd : 1 ≤ d)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : ℝ)
    (hB : B ≤ p * (M : ℝ) ^ 2 -
      p ^ 4 * ((cycles2 M K).card : ℝ) -
      p ^ 6 * ((cycles3 M K).card : ℝ) -
      (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ)) :
    ∃ S' : Finset (Grid M), B ≤ (S'.card : ℝ) ∧
      (∀ v ∈ S', ((gridEdges M K).filter (fun e => e ⊆ S' ∧ v ∈ e)).card ≤ d) ∧
      (∀ e₁ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
        ∀ e₂ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
          e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) ∧
      (∀ v ∈ S',
        ∀ e₁ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
        ∀ e₂ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
          v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ →
          ∀ f ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
          ∀ a ∈ e₁.erase v, ∀ b ∈ e₂.erase v, a ∈ f → b ∈ f → False) := by
  let U : Finset (Grid M) := Finset.univ
  have hUcard : U.card = M * M := by
    simp [U, Fintype.card_prod, Fintype.card_fin]
  have hExpSub : ∀ (F : Finset (Finset (Grid M))) (k : ℕ), (∀ C ∈ F, C.card = k) →
      ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) *
        ((F.filter (fun C => C ⊆ S)).card : ℝ) = p ^ k * (F.card : ℝ) := by
    intro F k hk
    calc ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) *
          ((F.filter (fun C => C ⊆ S)).card : ℝ)
        = ∑ S ∈ U.powerset, ∑ C ∈ F,
            if C ⊆ S then p ^ S.card * (1 - p) ^ (U.card - S.card) else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun C _ => by split_ifs <;> simp
      _ = ∑ C ∈ F, ∑ S ∈ U.powerset.filter (fun S => C ⊆ S),
            p ^ S.card * (1 - p) ^ (U.card - S.card) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun C _ => (Finset.sum_filter _ _).symm
      _ = ∑ C ∈ F, p ^ C.card := Finset.sum_congr rfl fun C _ =>
            sum_powerset_bernoulli_subset U C (Finset.subset_univ C) p
      _ = ∑ _C ∈ F, p ^ k := Finset.sum_congr rfl fun C hC => by rw [hk C hC]
      _ = p ^ k * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hExpV : ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * (S.card : ℝ) =
      p * (M : ℝ) ^ 2 := by
    have h1 := hExpSub (U.image (fun v => ({v} : Finset (Grid M)))) 1
      (fun C hC => by rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩; simp)
    have hcard_img : (U.image (fun v => ({v} : Finset (Grid M)))).card = M * M := by
      rw [Finset.card_image_of_injective U (fun a b h => Finset.singleton_injective h), hUcard]
    have hcon : ∀ S ∈ U.powerset,
        ((U.image (fun v => ({v} : Finset (Grid M)))).filter (fun C => C ⊆ S)).card = S.card := by
      intro S _
      have heq : (U.image (fun v => ({v} : Finset (Grid M)))).filter (fun C => C ⊆ S) =
          S.image (fun v => ({v} : Finset (Grid M))) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, U]
        constructor
        · rintro ⟨⟨v, rfl⟩, hsub⟩
          exact ⟨v, Finset.singleton_subset_iff.mp hsub, rfl⟩
        · rintro ⟨v, hvS, rfl⟩
          exact ⟨⟨v, rfl⟩, Finset.singleton_subset_iff.mpr hvS⟩
      rw [heq, Finset.card_image_of_injective S (fun a b h => Finset.singleton_injective h)]
    have hsum_eq : ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * (S.card : ℝ) =
        ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) *
          (((U.image (fun v => ({v} : Finset (Grid M)))).filter (fun C => C ⊆ S)).card : ℝ) :=
      Finset.sum_congr rfl fun S hS => by rw [hcon S hS]
    rw [hsum_eq, h1, pow_one, hcard_img]
    push_cast
    ring
  have hExpE := hExpSub (gridEdges M K) 3 (fun e he => (Finset.mem_filter.mp he).2.1)
  have hExpC2 := hExpSub (cycles2 M K) 4 (fun C hC => card_mem_cycles2 hC)
  have hExpC3 := hExpSub (cycles3 M K) 6 (fun C hC => card_mem_cycles3 hC)
  let score : Finset (Grid M) → ℝ := fun S =>
    (S.card : ℝ) -
    (((cycles2 M K).filter (fun C => C ⊆ S)).card : ℝ) -
    (((cycles3 M K).filter (fun C => C ⊆ S)).card : ℝ) -
    (3 / (d : ℝ)) * (((gridEdges M K).filter (fun e => e ⊆ S)).card : ℝ)
  have hEscore : ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * score S =
      p * (M : ℝ) ^ 2 -
      p ^ 4 * ((cycles2 M K).card : ℝ) -
      p ^ 6 * ((cycles3 M K).card : ℝ) -
      (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ) := by
    have hsp : ∀ S ∈ U.powerset,
        p ^ S.card * (1 - p) ^ (U.card - S.card) * score S =
        p ^ S.card * (1 - p) ^ (U.card - S.card) * (S.card : ℝ) -
        p ^ S.card * (1 - p) ^ (U.card - S.card) *
          (((cycles2 M K).filter (fun C => C ⊆ S)).card : ℝ) -
        p ^ S.card * (1 - p) ^ (U.card - S.card) *
          (((cycles3 M K).filter (fun C => C ⊆ S)).card : ℝ) -
        (3 / (d : ℝ)) * (p ^ S.card * (1 - p) ^ (U.card - S.card) *
          (((gridEdges M K).filter (fun e => e ⊆ S)).card : ℝ)) := fun S _ => by dsimp [score]; ring
    rw [Finset.sum_congr rfl hsp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hExpV, hExpC2, hExpC3, hExpE]
    ring
  rcases exists_ge_bernoulli_expectation U p hp0 hp1 score B (hEscore ▸ hB) with ⟨S, _, hS⟩
  let C2S := (cycles2 M K).filter (fun C => C ⊆ S)
  let C3S := (cycles3 M K).filter (fun C => C ⊆ S)
  let ES := (gridEdges M K).filter (fun e => e ⊆ S)
  have hne2 : ∀ C ∈ C2S, ∃ x, x ∈ C := fun C hC =>
    Finset.card_pos.mp (by rw [card_mem_cycles2 (Finset.mem_filter.mp hC).1]; omega)
  have hne3 : ∀ C ∈ C3S, ∃ x, x ∈ C := fun C hC =>
    Finset.card_pos.mp (by rw [card_mem_cycles3 (Finset.mem_filter.mp hC).1]; omega)
  let kill2 : Finset (Grid M) := C2S.attach.image (fun C => (hne2 C.1 C.2).choose)
  let kill3 : Finset (Grid M) := C3S.attach.image (fun C => (hne3 C.1 C.2).choose)
  let killDeg : Finset (Grid M) := S.filter (fun v => d < (ES.filter (fun e => v ∈ e)).card)
  let S' : Finset (Grid M) := S \ (kill2 ∪ kill3 ∪ killDeg)
  have hS'_sub : S' ⊆ S := Finset.sdiff_subset
  have hk2_le : kill2.card ≤ C2S.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hk3_le : kill3.card ≤ C3S.card := Finset.card_image_le.trans (by rw [Finset.card_attach])
  have hkd_le : (killDeg.card : ℝ) ≤ (3 / (d : ℝ)) * (ES.card : ℝ) := by
    have h1 : d * killDeg.card ≤ 3 * ES.card := by
      calc d * killDeg.card
          = ∑ _v ∈ killDeg, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ killDeg, (ES.filter (fun e => v ∈ e)).card :=
              Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Grid M, (ES.filter (fun e => v ∈ e)).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ e ∈ ES, e.card := by
              calc ∑ v : Grid M, (ES.filter (fun e => v ∈ e)).card
                  = ∑ v : Grid M, ∑ e ∈ ES, if v ∈ e then 1 else 0 := by
                      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole, Nat.cast_id]
                _ = ∑ e ∈ ES, ∑ v : Grid M, if v ∈ e then 1 else 0 := Finset.sum_comm
                _ = ∑ e ∈ ES, e.card := by
                      refine Finset.sum_congr rfl fun e _ => by simp [Finset.sum_ite_mem]
        _ = 3 * ES.card := by
              have h3e : ∀ e ∈ ES, e.card = 3 := fun e he =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
              rw [Finset.sum_congr rfl h3e, Finset.sum_const, smul_eq_mul, mul_comm]
    have h1R : (d : ℝ) * (killDeg.card : ℝ) ≤ 3 * (ES.card : ℝ) := by exact_mod_cast h1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [show (3 / (d : ℝ)) * (ES.card : ℝ) = (3 * (ES.card : ℝ)) / (d : ℝ) by ring,
      le_div_iff₀ hd_pos]
    linarith
  have hS'_card : B ≤ (S'.card : ℝ) := by
    have hsub : S ⊆ S' ∪ (kill2 ∪ kill3 ∪ killDeg) := by
      intro x hx
      by_cases hx' : x ∈ kill2 ∪ kill3 ∪ killDeg
      · exact Finset.mem_union_right _ hx'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le (kill2 ∪ kill3) killDeg
    have hc3 := Finset.card_union_le kill2 kill3
    have hcR : (S.card : ℝ) ≤ (S'.card : ℝ) + (C2S.card : ℝ) + (C3S.card : ℝ) +
        (killDeg.card : ℝ) := by
      exact_mod_cast (by omega : S.card ≤ S'.card + C2S.card + C3S.card + killDeg.card)
    dsimp [score] at hS
    linarith
  have hdeg' : ∀ v ∈ S', ((gridEdges M K).filter (fun e => e ⊆ S' ∧ v ∈ e)).card ≤ d := by
    intro v hv
    have hvS : v ∈ S := hS'_sub hv
    have hvnot : v ∉ killDeg := fun h =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ h)
    have hle : (ES.filter (fun e => v ∈ e)).card ≤ d := by
      by_contra hgt
      push Not at hgt
      exact hvnot (Finset.mem_filter.mpr ⟨hvS, hgt⟩)
    have hsub : (gridEdges M K).filter (fun e => e ⊆ S' ∧ v ∈ e) ⊆ ES.filter (fun e => v ∈ e) := by
      intro e he
      have h := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1, h.2.1.trans hS'_sub⟩, h.2.2⟩
    exact (Finset.card_le_card hsub).trans hle
  have hlin' : ∀ e₁ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
      ∀ e₂ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
        e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    by_contra hgt
    have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
    have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
    have hle2 : (e₁ ∩ e₂).card ≤ 2 := by
      by_contra h3'
      have h3eq : (e₁ ∩ e₂).card = 3 := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := e₁) (s₂ := e₂)); omega
      have h1e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := e₁) (s₂ := e₂))
        (by rw [h3eq, hc1])
      have h2e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := e₁) (s₂ := e₂))
        (by rw [h3eq, hc2])
      exact hne (h1e.symm.trans h2e)
    have hint2 : (e₁ ∩ e₂).card = 2 := by omega
    have hC_mem : e₁ ∪ e₂ ∈ cycles2 M K :=
      Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he₁).1, (Finset.mem_filter.mp he₂).1⟩,
          hne, hint2⟩, rfl⟩
    have hC_S' : e₁ ∪ e₂ ⊆ S' :=
      Finset.union_subset (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    have hC_C2S : e₁ ∪ e₂ ∈ C2S := Finset.mem_filter.mpr ⟨hC_mem, hC_S'.trans hS'_sub⟩
    let x := (hne2 (e₁ ∪ e₂) hC_C2S).choose
    have hx_in : x ∈ e₁ ∪ e₂ := (hne2 (e₁ ∪ e₂) hC_C2S).choose_spec
    have hx_k2 : x ∈ kill2 := Finset.mem_image.mpr ⟨⟨e₁ ∪ e₂, hC_C2S⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hC_S' hx_in)).2
      (Finset.mem_union_left _ (Finset.mem_union_left _ hx_k2))
  have hloc' : ∀ v ∈ S',
      ∀ e₁ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
      ∀ e₂ ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
        v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ →
        ∀ f ∈ (gridEdges M K).filter (fun e => e ⊆ S'),
        ∀ a ∈ e₁.erase v, ∀ b ∈ e₂.erase v, a ∈ f → b ∈ f → False := by
    intro v _ e₁ he₁ e₂ he₂ hv1 hv2 h12 f hf a ha b hb haf hbf
    have ha1 : a ∈ e₁ := Finset.mem_of_mem_erase ha
    have hav : a ≠ v := Finset.ne_of_mem_erase ha
    have hb2 : b ∈ e₂ := Finset.mem_of_mem_erase hb
    have hbv : b ≠ v := Finset.ne_of_mem_erase hb
    have hfe1 : f ≠ e₁ := by
      intro hEq; subst hEq
      have hsub : ({v, b} : Finset (Grid M)) ⊆ f ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
        · exact Finset.mem_inter.mpr ⟨hbf, hb2⟩
      have := (Finset.card_pair hbv.symm).symm.le.trans (Finset.card_le_card hsub)
      have := hlin' f he₁ e₂ he₂ h12
      omega
    have hfe2 : f ≠ e₂ := by
      intro hEq; subst hEq
      have hsub : ({v, a} : Finset (Grid M)) ⊆ e₁ ∩ f := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
        · exact Finset.mem_inter.mpr ⟨ha1, haf⟩
      have := (Finset.card_pair hav.symm).symm.le.trans (Finset.card_le_card hsub)
      have := hlin' e₁ he₁ f he₂ h12
      omega
    have hab : a ≠ b := by
      intro hEq; subst hEq
      have hsub : ({v, a} : Finset (Grid M)) ⊆ e₁ ∩ e₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
        · exact Finset.mem_inter.mpr ⟨ha1, hb2⟩
      have := (Finset.card_pair hav.symm).symm.le.trans (Finset.card_le_card hsub)
      have := hlin' e₁ he₁ e₂ he₂ h12
      omega
    have hi12 : e₁ ∩ e₂ = {v} := by
      have h1 : 1 ≤ (e₁ ∩ e₂).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
      have h2 := hlin' e₁ he₁ e₂ he₂ h12
      rcases Finset.card_eq_one.mp (by omega : (e₁ ∩ e₂).card = 1) with ⟨w, hw⟩
      have : v ∈ ({w} : Finset (Grid M)) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      rw [Finset.mem_singleton.mp this]; exact hw
    have hi2f : e₂ ∩ f = {b} := by
      have h1 : 1 ≤ (e₂ ∩ f).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb2, hbf⟩⟩
      have h2 := hlin' e₂ he₂ f hf hfe2.symm
      rcases Finset.card_eq_one.mp (by omega : (e₂ ∩ f).card = 1) with ⟨w, hw⟩
      have : b ∈ ({w} : Finset (Grid M)) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hb2, hbf⟩
      rw [Finset.mem_singleton.mp this]; exact hw
    have hif1 : f ∩ e₁ = {a} := by
      have h1 : 1 ≤ (f ∩ e₁).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haf, ha1⟩⟩
      have h2 := hlin' f hf e₁ he₁ hfe1
      rcases Finset.card_eq_one.mp (by omega : (f ∩ e₁).card = 1) with ⟨w, hw⟩
      have : a ∈ ({w} : Finset (Grid M)) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨haf, ha1⟩
      rw [Finset.mem_singleton.mp this]; exact hw
    have hcard6 : (e₁ ∪ e₂ ∪ f).card = 6 := by
      have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
      have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2.1
      have hcf := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
      have hu12 := Finset.card_union_add_card_inter e₁ e₂
      have hu12f := Finset.card_union_add_card_inter (e₁ ∪ e₂) f
      have hint_eq : (e₁ ∪ e₂) ∩ f = {a, b} := by
        rw [Finset.union_inter_distrib_right, Finset.inter_comm e₁ f, hif1, hi2f]
        ext z; simp
      rw [hi12, Finset.card_singleton] at hu12
      rw [hint_eq, Finset.card_pair hab] at hu12f
      omega
    have hC_mem : e₁ ∪ e₂ ∪ f ∈ cycles3 M K :=
      Finset.mem_image.mpr ⟨(e₁, e₂, f), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he₁).1,
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he₂).1, (Finset.mem_filter.mp hf).1⟩⟩,
          hcard6, by rw [hi12]; exact Finset.card_singleton v,
          by rw [hi2f]; exact Finset.card_singleton b,
          by rw [hif1]; exact Finset.card_singleton a⟩, rfl⟩
    have hC_S' : e₁ ∪ e₂ ∪ f ⊆ S' :=
      Finset.union_subset (Finset.union_subset (Finset.mem_filter.mp he₁).2
        (Finset.mem_filter.mp he₂).2) (Finset.mem_filter.mp hf).2
    have hC_C3S : e₁ ∪ e₂ ∪ f ∈ C3S := Finset.mem_filter.mpr ⟨hC_mem, hC_S'.trans hS'_sub⟩
    let x := (hne3 (e₁ ∪ e₂ ∪ f) hC_C3S).choose
    have hx_in : x ∈ e₁ ∪ e₂ ∪ f := (hne3 (e₁ ∪ e₂ ∪ f) hC_C3S).choose_spec
    have hx_k3 : x ∈ kill3 :=
      Finset.mem_image.mpr ⟨⟨e₁ ∪ e₂ ∪ f, hC_C3S⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hC_S' hx_in)).2
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx_k3))
  exact ⟨S', hS'_card, hdeg', hlin', hloc'⟩

lemma log_div_le_self_sqrt (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))
  linarith

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-1 / 2 : ℝ)
  have hsq : Real.exp 1 = (Real.exp (-1 / 2 : ℝ))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  have hpos : (0 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
  have hinv_pos : 0 < (Real.exp (-1 / 2 : ℝ))⁻¹ := inv_pos.mpr hpos
  have hinv : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]; linarith
  nlinarith

lemma heilbronn_param_exists (n : ℕ) (hn : 10 ^ 13 ≤ n) :
    let A : ℝ := ((1 : ℝ) / 10 ^ 10) * Real.log (n : ℝ) / (n : ℝ) ^ 2
    ∃ (M K d : ℕ) (p N0 : ℝ),
      1 ≤ M ∧ 2 * A * (M : ℝ) ^ 2 ≤ (K : ℝ) ∧
      0 ≤ p ∧ p ≤ 1 ∧ 4096 ≤ d ∧ 2 * Real.sqrt (d : ℝ) ≤ N0 / 2 ∧
      N0 / 2 ≤ p * (M : ℝ) ^ 2 -
        p ^ 4 * ((cycles2 M K).card : ℝ) -
        p ^ 6 * ((cycles3 M K).card : ℝ) -
        (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ) ∧
      (n : ℝ) ≤ (N0 / 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 := by
  intro A
  have hn_real : (10 ^ 13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hle4 : Real.exp 1 ≤ 4 := exp_one_le_four
  have hlogn_ge20 : (20 : ℝ) ≤ Real.log (n : ℝ) := by
    have he20 : Real.exp 20 ≤ (n : ℝ) := by
      have h1 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 20 ≤ 4 ^ 20 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hle4 20
      have h420 : (4 : ℝ) ^ 20 ≤ (10 ^ 13 : ℝ) := by norm_num
      linarith
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 20) he20
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let u : ℝ := (1 / A) ^ ((1 : ℝ) / 5)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu5 : u ^ 5 = 1 / A := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h1A_eq : 1 / A = 10 ^ 10 * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    dsimp [A]
    field_simp [ne_of_gt hn_pos, ne_of_gt hlogn_pos]
  have h1A_ge : 10 ^ 10 * (n : ℝ) ≤ 1 / A := by
    rw [h1A_eq, le_div_iff₀ hlogn_pos]
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    nlinarith
  have hu_ge : (25000 : ℝ) ≤ u := by
    have hpow : (25000 : ℝ) ^ 5 ≤ u ^ 5 := by
      rw [hu5]
      have h1 : (25000 : ℝ) ^ 5 ≤ 10 ^ 10 * (10 ^ 13 : ℝ) := by norm_num
      nlinarith
    by_contra hlt
    push Not at hlt
    have : u ^ 5 < (25000 : ℝ) ^ 5 := pow_lt_pow_left₀ hlt (le_of_lt hu_pos) (by norm_num)
    linarith
  let M : ℕ := Nat.ceil (2 / A)
  let K : ℕ := Nat.ceil (2 * A * (M : ℝ) ^ 2)
  let N0 : ℝ := u ^ 3 / 40
  let p : ℝ := N0 / (M : ℝ) ^ 2
  let d : ℕ := Nat.ceil u
  have hM_ge : 2 / A ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 / A + 1 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / A); linarith
  have hM_ge1 : 1 ≤ M := by
    have h2 : 2 / A = 2 * (1 / A) := by ring
    have h3 : (10 ^ 10 : ℝ) * (10 ^ 13 : ℝ) ≤ 1 / A := by nlinarith
    have h4 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h4
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hAM_ge2 : (2 : ℝ) ≤ A * (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM_ge (le_of_lt hA_pos)
    have h2 : A * (2 / A) = 2 := by field_simp [ne_of_gt hA_pos]
    linarith
  have hK_ge : 2 * A * (M : ℝ) ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 3 * A * (M : ℝ) ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * A * (M : ℝ) ^ 2)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    have h2 : (1 : ℝ) ≤ A * (M : ℝ) ^ 2 := by nlinarith
    linarith
  have hMK : M ≤ K := by
    have : (M : ℝ) ≤ (K : ℝ) := by nlinarith
    exact_mod_cast this
  have hN0_pos : 0 < N0 := by dsimp [N0]; positivity
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p, N0]
    rw [div_le_one (by positivity)]
    have hM_u5 : 2 * u ^ 5 ≤ (M : ℝ) := by
      have : 2 * u ^ 5 = 2 / A := by rw [hu5]; ring
      linarith
    have hu3_le : u ^ 3 ≤ u ^ 5 := by
      have h1 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
      have h2 : 0 ≤ u ^ 3 := pow_nonneg (le_of_lt hu_pos) 3
      have h3 : u ^ 5 = u ^ 3 * u ^ 2 := by ring
      nlinarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    nlinarith
  have hd_ge : u ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le : (d : ℝ) ≤ 2 * u := by
    have h1 := Nat.ceil_lt_add_one (le_of_lt hu_pos)
    linarith
  have hd_4096 : 4096 ≤ d := by
    have : (4096 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hA_u5 : A = 1 / u ^ 5 := by
    have h1 : A * u ^ 5 = 1 := by rw [hu5]; field_simp [ne_of_gt hA_pos]
    field_simp [ne_of_gt (pow_pos hu_pos 5)]
    linarith
  have hpM2 : p * (M : ℝ) ^ 2 = N0 := by
    dsimp [p]; field_simp [ne_of_gt hM_pos]
  have hlogM_le : 1 + Real.log (M : ℝ) ≤ 10 * Real.log u := by
    have hM_le3 : (M : ℝ) ≤ 3 * u ^ 5 := by
      have h1 : 2 / A = 2 * u ^ 5 := by rw [hu5]; ring
      have h2 : (1 : ℝ) ≤ u ^ 5 := one_le_pow₀ (by linarith)
      linarith
    have hlogM := Real.log_le_log hM_pos hM_le3
    rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hu_pos 5)), Real.log_pow] at hlogM
    have hlogu_ge2 : (2 : ℝ) ≤ Real.log u := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2le : (Real.exp 1) ^ 2 ≤ 4 ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hle4 2
      have h1 : Real.exp 2 ≤ u := by linarith
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 2) h1
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast at hlogM
    linarith
  have hterm_c2 : p ^ 4 * ((cycles2 M K).card : ℝ) ≤ N0 / 10 := by
    have hc2 := card_cycles2_le M K hM_ge1 hMK
    have hK2 : (K : ℝ) ^ 2 ≤ (3 * A * (M : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    have hlog_nn : 0 ≤ 1 + Real.log (M : ℝ) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_ge1)
      linarith
    have hA_mul : 108 * (K : ℝ) ^ 2 * (M : ℝ) ^ 4 ≤
        108 * (3 * A * (M : ℝ) ^ 2) ^ 2 * (M : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK2 (by norm_num)) (by positivity)
    have h2 : p ^ 4 * ((cycles2 M K).card : ℝ) ≤
        p ^ 4 * (108 * (3 * A * (M : ℝ) ^ 2) ^ 2 * (M : ℝ) ^ 4 * (10 * Real.log u)) :=
      mul_le_mul_of_nonneg_left
        (hc2.trans (mul_le_mul hA_mul hlogM_le hlog_nn (by positivity)))
        (pow_nonneg hp0 4)
    have hsimp : p ^ 4 * (108 * (3 * A * (M : ℝ) ^ 2) ^ 2 * (M : ℝ) ^ 4 * (10 * Real.log u)) =
        (9720 / 2560000) * u ^ 2 * Real.log u := by
      have hp4 : p ^ 4 * (M : ℝ) ^ 8 = N0 ^ 4 := by
        calc p ^ 4 * (M : ℝ) ^ 8 = (p * (M : ℝ) ^ 2) ^ 4 := by ring
          _ = N0 ^ 4 := by rw [hpM2]
      have hrew : p ^ 4 * (108 * (3 * A * (M : ℝ) ^ 2) ^ 2 * (M : ℝ) ^ 4 * (10 * Real.log u)) =
          9720 * A ^ 2 * (p ^ 4 * (M : ℝ) ^ 8) * Real.log u := by ring
      rw [hrew, hp4, hA_u5]
      dsimp [N0]
      field_simp [ne_of_gt hu_pos]
      ring
    have hlogu_le : Real.log u ≤ 2 * Real.sqrt u := log_div_le_self_sqrt u (by linarith)
    have hsqu : (100 : ℝ) ≤ Real.sqrt u := by
      have h1 : (100 : ℝ) ^ 2 ≤ u := by linarith
      have h2' := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)] at h2'
    have hsqu_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
    have hlogu_u : Real.log u ≤ u / 50 := by nlinarith only [hlogu_le, hsqu, hsqu_sq]
    have h3 : (9720 / 2560000) * u ^ 2 * Real.log u ≤ (9720 / 2560000) * u ^ 2 * (u / 50) :=
      mul_le_mul_of_nonneg_left hlogu_u (by positivity)
    have h4 : (9720 / 2560000) * u ^ 2 * (u / 50) ≤ N0 / 10 := by
      have hc : (9720 / 2560000 : ℝ) / 50 ≤ 1 / 400 := by norm_num
      have h5 : (9720 / 2560000) * u ^ 2 * (u / 50) = ((9720 / 2560000) / 50) * u ^ 3 := by ring
      have h6 : N0 / 10 = (1 / 400) * u ^ 3 := by dsimp [N0]; ring
      rw [h5, h6]
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hu_pos) 3)
    exact (h2.trans_eq hsimp).trans (h3.trans h4)
  have hterm_c3 : p ^ 6 * ((cycles3 M K).card : ℝ) ≤ N0 / 10 := by
    have hc3 := card_cycles3_le M K hMK
    have hK3 : (K : ℝ) ^ 3 ≤ (3 * A * (M : ℝ) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 3
    have h2 : p ^ 6 * ((cycles3 M K).card : ℝ) ≤
        p ^ 6 * (23328 * (3 * A * (M : ℝ) ^ 2) ^ 3 * (M : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left
        (hc3.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK3 (by norm_num)) (by positivity)))
        (pow_nonneg hp0 6)
    have hsimp : p ^ 6 * (23328 * (3 * A * (M : ℝ) ^ 2) ^ 3 * (M : ℝ) ^ 6) =
        (629856 / 102400000) * N0 := by
      have hp6 : p ^ 6 * (M : ℝ) ^ 12 = N0 ^ 6 := by
        calc p ^ 6 * (M : ℝ) ^ 12 = (p * (M : ℝ) ^ 2) ^ 6 := by ring
          _ = N0 ^ 6 := by rw [hpM2]
      have hrew : p ^ 6 * (23328 * (3 * A * (M : ℝ) ^ 2) ^ 3 * (M : ℝ) ^ 6) =
          629856 * A ^ 3 * (p ^ 6 * (M : ℝ) ^ 12) := by ring
      rw [hrew, hp6, hA_u5]
      dsimp [N0]
      field_simp [ne_of_gt hu_pos]
      ring
    have h4 : (629856 / 102400000) * N0 ≤ N0 / 10 := by
      have hc : (629856 / 102400000 : ℝ) ≤ 1 / 10 := by norm_num
      have h5 : N0 / 10 = (1 / 10) * N0 := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right hc (le_of_lt hN0_pos)
    exact (h2.trans_eq hsimp).trans h4
  have hterm_deg : (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ) ≤ N0 / 4 := by
    have he := card_gridEdges_le M K hMK
    have hd_inv : 3 / (d : ℝ) ≤ 3 / u :=
      div_le_div_of_nonneg_left (by norm_num) hu_pos hd_ge
    have hK_mul : 36 * (K : ℝ) * (M : ℝ) ^ 4 ≤ 36 * (3 * A * (M : ℝ) ^ 2) * (M : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (by positivity)
    have h2 : (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ) ≤
        (3 / u) * p ^ 3 * (36 * (3 * A * (M : ℝ) ^ 2) * (M : ℝ) ^ 4) :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hd_inv (pow_nonneg hp0 3)) hK_mul
          (by positivity) (by positivity))
    have hsimp : (3 / u) * p ^ 3 * (36 * (3 * A * (M : ℝ) ^ 2) * (M : ℝ) ^ 4) =
        (324 / 1600) * N0 := by
      have hp3 : p ^ 3 * (M : ℝ) ^ 6 = N0 ^ 3 := by
        calc p ^ 3 * (M : ℝ) ^ 6 = (p * (M : ℝ) ^ 2) ^ 3 := by ring
          _ = N0 ^ 3 := by rw [hpM2]
      have hrew : (3 / u) * p ^ 3 * (36 * (3 * A * (M : ℝ) ^ 2) * (M : ℝ) ^ 4) =
          (324 / u) * A * (p ^ 3 * (M : ℝ) ^ 6) := by field_simp [ne_of_gt hu_pos]; ring
      rw [hrew, hp3, hA_u5]
      dsimp [N0]
      field_simp [ne_of_gt hu_pos]
      ring
    have h4 : (324 / 1600) * N0 ≤ N0 / 4 := by
      have hc : (324 / 1600 : ℝ) ≤ 1 / 4 := by norm_num
      have h5 : N0 / 4 = (1 / 4) * N0 := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right hc (le_of_lt hN0_pos)
    exact (h2.trans_eq hsimp).trans h4
  have hB_ok : N0 / 2 ≤ p * (M : ℝ) ^ 2 -
      p ^ 4 * ((cycles2 M K).card : ℝ) -
      p ^ 6 * ((cycles3 M K).card : ℝ) -
      (3 / (d : ℝ)) * p ^ 3 * ((gridEdges M K).card : ℝ) := by
    rw [hpM2]
    linarith [hterm_c2, hterm_c3, hterm_deg, hN0_pos]
  have hsq_N : 2 * Real.sqrt (d : ℝ) ≤ N0 / 2 := by
    have hsqd : Real.sqrt (d : ℝ) ≤ u := by
      have h1 : (d : ℝ) ≤ u ^ 2 := by nlinarith only [hd_le, hu_ge]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (le_of_lt hu_pos)] at h2
    have hN : N0 / 2 = u ^ 3 / 80 := by dsimp [N0]; ring
    rw [hN]
    have h1 : (160 : ℝ) ≤ u ^ 2 := by nlinarith only [hu_ge]
    have h2 : 2 * u ≤ u ^ 3 / 80 := by nlinarith only [h1, hu_pos]
    linarith only [hsqd, h2]
  have hn_lb : (n : ℝ) ≤ (N0 / 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 := by
    have hlogd_ge : Real.log (n : ℝ) / 5 ≤ Real.log (d : ℝ) := by
      have hlog_u : Real.log u ≤ Real.log (d : ℝ) := Real.log_le_log hu_pos hd_ge
      have hlog_u5 : Real.log (1 / A) = 5 * Real.log u := by
        rw [← hu5, Real.log_pow]; push_cast; ring
      have hlog1A_ge : Real.log (n : ℝ) ≤ Real.log (1 / A) :=
        Real.log_le_log hn_pos (by linarith)
      linarith
    have hfrac : Real.log (n : ℝ) / (10 * u) ≤ Real.log (d : ℝ) / (d : ℝ) := by
      calc Real.log (n : ℝ) / (10 * u)
          = (Real.log (n : ℝ) / 5) / (2 * u) := by ring
        _ ≤ Real.log (d : ℝ) / (2 * u) := div_le_div_of_nonneg_right hlogd_ge (by positivity)
        _ ≤ Real.log (d : ℝ) / (d : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hd_pos hd_le
    have hsq1 : Real.sqrt (Real.log (n : ℝ) / (10 * u)) ≤
        Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := Real.sqrt_le_sqrt hfrac
    have hN0_half : N0 / 2 = u ^ 3 / 80 := by dsimp [N0]; ring
    rw [hN0_half]
    have hsq_sq : (5120 * (n : ℝ)) ^ 2 ≤
        (u ^ 3 * Real.sqrt (Real.log (n : ℝ) / (10 * u))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hrew : (u ^ 3) ^ 2 * (Real.log (n : ℝ) / (10 * u)) =
          u ^ 5 * Real.log (n : ℝ) / 10 := by
        field_simp [ne_of_gt hu_pos]
      rw [hrew, hu5, h1A_eq]
      have hsimp : 10 ^ 10 * (n : ℝ) ^ 2 / Real.log (n : ℝ) * Real.log (n : ℝ) / 10 =
          10 ^ 9 * (n : ℝ) ^ 2 := by
        field_simp [ne_of_gt hlogn_pos]
      rw [hsimp]
      have hc : (5120 : ℝ) ^ 2 ≤ 10 ^ 9 := by norm_num
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    have h1 : 5120 * (n : ℝ) ≤ u ^ 3 * Real.sqrt (Real.log (n : ℝ) / (10 * u)) := by
      have hpos2 : 0 ≤ u ^ 3 * Real.sqrt (Real.log (n : ℝ) / (10 * u)) := by positivity
      nlinarith only [hsq_sq, hpos2]
    have hprod : (u ^ 3 / 80) * Real.sqrt (Real.log (n : ℝ) / (10 * u)) / 64 ≤
        (u ^ 3 / 80) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 := by
      have hmul := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ u ^ 3 / 80)
      linarith only [hmul]
    linarith only [h1, hprod]
  exact ⟨M, K, d, p, N0, hM_ge1, hK_ge, hp0, hp1, hd_4096, hsq_N, hB_ok, hn_lb⟩

theorem heilbronn_lower_main :
    Boundless.Problems.Curated.HeilbronnTriangleExponent.Lower := by
  refine ⟨(1 : ℝ) / 10 ^ 10, by positivity, 10 ^ 13, ?_⟩
  intro n hn
  let c : ℝ := (1 : ℝ) / 10 ^ 10
  let A : ℝ := c * Real.log (n : ℝ) / (n : ℝ) ^ 2
  rcases heilbronn_param_exists n hn with
    ⟨M, K, d, p, N0, hM_ge1, hK_ge, hp0, hp1, hd_4096, hsq_N, hB_ok, hn_lb⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rcases exists_clean_locally_sparse_subset M K d (by omega) p hp0 hp1 (N0 / 2) hB_ok with
    ⟨S', hS'_card, hdeg', hlin', hloc'⟩
  let α := { v : Grid M // v ∈ S' }
  let lift : Finset (Grid M) → Finset α := fun e =>
    Finset.univ.filter (fun v : α => v.1 ∈ e)
  let H : Finset (Finset α) :=
    ((gridEdges M K).filter (fun e => e ⊆ S')).image lift
  have hlift_card : ∀ e ⊆ S', (lift e).card = e.card := by
    intro e he
    have hbij : (lift e).image Subtype.val = e := by
      ext x
      simp only [Finset.mem_image, lift, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, hEq⟩ => hEq ▸ hv, fun hx => ⟨⟨x, he hx⟩, hx, rfl⟩⟩
    conv_rhs => rw [← hbij]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  have hH3 : ∀ e ∈ H, e.card = 3 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    rw [hlift_card e0 (Finset.mem_filter.mp he0).2]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2.1
  have hHdeg : ∀ v : α, (H.filter (fun e => v ∈ e)).card ≤ d := by
    intro v
    have hsub : H.filter (fun e => v ∈ e) ⊆
        ((gridEdges M K).filter (fun e => e ⊆ S' ∧ v.1 ∈ e)).image lift := by
      intro e he
      rcases Finset.mem_image.mp (Finset.mem_filter.mp he).1 with ⟨e0, he0, rfl⟩
      have hv : v.1 ∈ e0 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
      exact Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp he0).1, (Finset.mem_filter.mp he0).2, hv⟩, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hdeg' v.1 v.2)
  have hHlin : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a2, ha2, rfl⟩
    have ha12 : a1 ≠ a2 := fun h => hne (h ▸ rfl)
    have hinter : lift a1 ∩ lift a2 = lift (a1 ∩ a2) := by ext v; simp [lift]
    rw [hinter, hlift_card (a1 ∩ a2) (Finset.inter_subset_left.trans (Finset.mem_filter.mp ha1).2)]
    exact hlin' a1 ha1 a2 ha2 ha12
  have hHloc : ∀ v : α, ∀ e₁ ∈ H, ∀ e₂ ∈ H, v ∈ e₁ → v ∈ e₂ → e₁ ≠ e₂ →
      ∀ f ∈ H, ∀ a ∈ e₁.erase v, ∀ b ∈ e₂.erase v, a ∈ f → b ∈ f → False := by
    intro v e₁ he₁ e₂ he₂ hv1 hv2 h12 f hf a ha b hb haf hbf
    rcases Finset.mem_image.mp he₁ with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨af, haf0, rfl⟩
    have h12' : a1 ≠ a2 := fun h => h12 (h ▸ rfl)
    have hv1' : v.1 ∈ a1 := (Finset.mem_filter.mp hv1).2
    have hv2' : v.1 ∈ a2 := (Finset.mem_filter.mp hv2).2
    have ha' : a.1 ∈ a1.erase v.1 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.ne_of_mem_erase ha) (Subtype.ext h),
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2⟩
    have hb' : b.1 ∈ a2.erase v.1 := Finset.mem_erase.mpr
      ⟨fun h => (Finset.ne_of_mem_erase hb) (Subtype.ext h),
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩
    exact hloc' v.1 v.2 a1 ha1 a2 ha2 hv1' hv2' h12' af haf0 a.1 ha' b.1 hb'
      (Finset.mem_filter.mp haf).2 (Finset.mem_filter.mp hbf).2
  have hcard_α : (Fintype.card α : ℝ) = (S'.card : ℝ) := by simp [α]
  have hN_ge : 2 * Real.sqrt (d : ℝ) ≤ (Fintype.card α : ℝ) := by
    rw [hcard_α]; linarith
  have hVW := verstraete_wilson_r2 H d hd_4096 hH3 hHdeg hHlin hHloc hN_ge
  have halpha_ge_n : n ≤ alphaNum H := by
    have h1 : (N0 / 2) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 ≤
        (Fintype.card α : ℝ) * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) / 64 := by
      rw [hcard_α]
      have h2 := mul_le_mul_of_nonneg_right hS'_card
        (Real.sqrt_nonneg (Real.log (d : ℝ) / (d : ℝ)))
      linarith only [h2]
    have hR : (n : ℝ) ≤ (alphaNum H : ℝ) := (hn_lb.trans h1).trans hVW
    exact_mod_cast hR
  rcases exists_indep_of_alphaNum H hH3 with ⟨I, hI_mem, hI_card⟩
  have hI_ind : IsIndep H I := (Finset.mem_filter.mp hI_mem).2
  have hn_le_I : n ≤ I.card := hI_card.symm ▸ halpha_ge_n
  let eFin : Fin I.card ≃ { x : α // x ∈ I } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let pick : Fin n → Grid M := fun i => (eFin (Fin.castLE hn_le_I i)).1.1
  let P : Fin n → ℝ × ℝ := fun i => (((pick i).1 : ℝ) / (M : ℝ), ((pick i).2 : ℝ) / (M : ℝ))
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    have h1 : (eFin (Fin.castLE hn_le_I i)).1 = (eFin (Fin.castLE hn_le_I j)).1 := Subtype.ext hij
    have h2 : eFin (Fin.castLE hn_le_I i) = eFin (Fin.castLE hn_le_I j) := Subtype.ext h1
    have h3 : Fin.castLE hn_le_I i = Fin.castLE hn_le_I j := eFin.injective h2
    exact Fin.ext (by simpa using congrArg Fin.val h3)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [P] at hij
    have hx := congrArg Prod.fst hij
    have hy := congrArg Prod.snd hij
    have hx' : ((pick i).1 : ℝ) = ((pick j).1 : ℝ) := by
      have := congrArg (· * (M : ℝ)) hx
      simpa [div_mul_cancel₀ _ (ne_of_gt hM_pos)] using this
    have hy' : ((pick i).2 : ℝ) = ((pick j).2 : ℝ) := by
      have := congrArg (· * (M : ℝ)) hy
      simpa [div_mul_cancel₀ _ (ne_of_gt hM_pos)] using this
    have h1 : (pick i).1 = (pick j).1 := Fin.ext (by exact_mod_cast hx')
    have h2 : (pick i).2 = (pick j).2 := Fin.ext (by exact_mod_cast hy')
    exact hpick_inj (Prod.ext h1 h2)
  · intro i
    dsimp [P, Boundless.Problems.Curated.HeilbronnTriangleExponent.InUnitSquare]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · exact (div_le_one hM_pos).mpr (by exact_mod_cast le_of_lt (pick i).1.isLt)
    · exact (div_le_one hM_pos).mpr (by exact_mod_cast le_of_lt (pick i).2.isLt)
  · intro i j k hij hjk hik
    have hpq : pick i ≠ pick j := fun h => hij (hpick_inj h)
    have hqr : pick j ≠ pick k := fun h => hjk (hpick_inj h)
    have hpr : pick i ≠ pick k := fun h => hik (hpick_inj h)
    have hK_ge_cross : K ≤ (crossInt (pick i) (pick j) (pick k)).natAbs := by
      by_contra hlt
      push Not at hlt
      let e0 : Finset (Grid M) := {pick i, pick j, pick k}
      have he0_mem : e0 ∈ gridEdges M K := (mem_gridEdges_triple hpq hqr hpr).mpr hlt
      have he0_sub : e0 ⊆ S' := by
        intro x hx
        simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (eFin (Fin.castLE hn_le_I i)).1.2
        · exact (eFin (Fin.castLE hn_le_I j)).1.2
        · exact (eFin (Fin.castLE hn_le_I k)).1.2
      have hlift_H : lift e0 ∈ H :=
        Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0_mem, he0_sub⟩, rfl⟩
      have hlift_sub : lift e0 ⊆ I := by
        intro v hv
        have hv0 : v.1 ∈ e0 := (Finset.mem_filter.mp hv).2
        simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hv0
        rcases hv0 with hv' | hv' | hv'
        · have : v = (eFin (Fin.castLE hn_le_I i)).1 := Subtype.ext hv'
          rw [this]; exact (eFin (Fin.castLE hn_le_I i)).2
        · have : v = (eFin (Fin.castLE hn_le_I j)).1 := Subtype.ext hv'
          rw [this]; exact (eFin (Fin.castLE hn_le_I j)).2
        · have : v = (eFin (Fin.castLE hn_le_I k)).1 := Subtype.ext hv'
          rw [this]; exact (eFin (Fin.castLE hn_le_I k)).2
      exact hI_ind (lift e0) hlift_H hlift_sub
    have harea_eq : Boundless.Problems.Curated.HeilbronnTriangleExponent.area (P i) (P j) (P k) =
        ((crossInt (pick i) (pick j) (pick k)).natAbs : ℝ) / (2 * (M : ℝ) ^ 2) := by
      unfold Boundless.Problems.Curated.HeilbronnTriangleExponent.area
      dsimp [P]
      have hnum : (((pick j).1 : ℝ) / (M : ℝ) - ((pick i).1 : ℝ) / (M : ℝ)) *
          (((pick k).2 : ℝ) / (M : ℝ) - ((pick i).2 : ℝ) / (M : ℝ)) -
          (((pick k).1 : ℝ) / (M : ℝ) - ((pick i).1 : ℝ) / (M : ℝ)) *
          (((pick j).2 : ℝ) / (M : ℝ) - ((pick i).2 : ℝ) / (M : ℝ)) =
          ((crossInt (pick i) (pick j) (pick k) : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
        unfold crossInt
        push_cast
        field_simp [ne_of_gt hM_pos]
      rw [hnum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)]
      have habs : |((crossInt (pick i) (pick j) (pick k) : ℤ) : ℝ)| =
          ((crossInt (pick i) (pick j) (pick k)).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      ring
    rw [harea_eq]
    have hKR : (2 * A * (M : ℝ) ^ 2) ≤ ((crossInt (pick i) (pick j) (pick k)).natAbs : ℝ) := by
      have : (K : ℝ) ≤ ((crossInt (pick i) (pick j) (pick k)).natAbs : ℝ) := by
        exact_mod_cast hK_ge_cross
      dsimp only [A, c]
      linarith
    have hfinal : A ≤ ((crossInt (pick i) (pick j) (pick k)).natAbs : ℝ) / (2 * (M : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    simpa [A, c] using hfinal

end HeilbronnLowerProof

theorem BR.solution : Boundless.Problems.Curated.HeilbronnTriangleExponent.Lower :=
  HeilbronnLowerProof.heilbronn_lower_main
