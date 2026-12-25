import Boundless.Problems.Curated.PermanentDeterminantalComplexity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

namespace PermDetComplexityProof

open Boundless.Problems.Curated.PermanentDeterminantalComplexity
open MvPolynomial

def weight {σ : Type*} (s : σ →₀ ℕ) : ℕ :=
  s.sum fun _ e => e

lemma weight_zero {σ : Type*} : weight (0 : σ →₀ ℕ) = 0 := by
  simp [weight]

lemma weight_add {σ : Type*} (s t : σ →₀ ℕ) :
    weight (s + t) = weight s + weight t :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma weight_single {σ : Type*} (a : σ) (k : ℕ) :
    weight (Finsupp.single a k) = k := by
  simp [weight]

lemma eq_zero_of_weight_eq_zero {σ : Type*} {s : σ →₀ ℕ} (hs : weight s = 0) :
    s = 0 := by
  ext a
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra ha
  have hle : s a ≤ weight s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
  omega

lemma eq_single_of_weight_eq_one {σ : Type*} {s : σ →₀ ℕ} (hs : weight s = 1) :
    ∃ a : σ, s = Finsupp.single a 1 := by
  classical
  have hne : s ≠ 0 := fun h => by subst h; simp [weight] at hs
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have ha_pos : 0 < s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have ha_le : s a ≤ weight s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
  have ha_eq : s a = 1 := by omega
  refine ⟨a, ?_⟩
  ext b
  by_cases hab : b = a
  · subst hab
    simp [ha_eq]
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hab)]
    by_contra hb
    have hb_mem : b ∈ s.support := Finsupp.mem_support_iff.mpr hb
    have hb_pos : 0 < s b := Nat.pos_of_ne_zero hb
    have hsum : s a + s b ≤ weight s := by
      have hsub : ({a, b} : Finset σ) ⊆ s.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hb_erase : b ∈ s.support.erase a := Finset.mem_erase.mpr ⟨hab, hb_mem⟩
      have hb_le : s b ≤ ∑ x ∈ s.support.erase a, s x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb_erase
      have h_eq : s a + ∑ x ∈ s.support.erase a, s x = weight s :=
        Finset.add_sum_erase s.support (fun x => s x) ha
      omega
    omega

lemma finsupp_sum_eval {σ ι : Type*} (t : Finset ι) (f : ι → σ →₀ ℕ) (x : σ) :
    (∑ j ∈ t, f j) x = ∑ j ∈ t, (f j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma coeff_add_apply {σ : Type*} (p q : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := by
  simp

lemma coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := by
  simp

def HasMinDeg {σ : Type*} (k : ℕ) (p : MvPolynomial σ ℂ) : Prop :=
  ∀ s ∈ p.support, k ≤ weight s

lemma hasMinDeg_zero {σ : Type*} (k : ℕ) : HasMinDeg k (0 : MvPolynomial σ ℂ) := by
  intro s hs
  simp at hs

lemma hasMinDeg_add {σ : Type*} {k : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : HasMinDeg k p) (hq : HasMinDeg k q) : HasMinDeg k (p + q) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

lemma hasMinDeg_neg {σ : Type*} {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : HasMinDeg k p) : HasMinDeg k (-p) := by
  intro s hs
  rw [MvPolynomial.support_neg] at hs
  exact hp s hs

lemma hasMinDeg_sub {σ : Type*} {k : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : HasMinDeg k p) (hq : HasMinDeg k q) : HasMinDeg k (p - q) := by
  rw [sub_eq_add_neg]
  exact hasMinDeg_add hp (hasMinDeg_neg hq)

lemma hasMinDeg_smul {σ : Type*} {k : ℕ} (c : ℂ) {p : MvPolynomial σ ℂ}
    (hp : HasMinDeg k p) : HasMinDeg k (c • p) := by
  intro s hs
  exact hp s (MvPolynomial.support_smul hs)

lemma hasMinDeg_sum {σ ι : Type*} {k : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ t, HasMinDeg k (f i)) : HasMinDeg k (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hasMinDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasMinDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasMinDeg_mul {σ : Type*} {a b : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : HasMinDeg a p) (hq : HasMinDeg b q) : HasMinDeg (a + b) (p * q) := by
  classical
  intro s hs
  obtain ⟨s1, hs1, s2, hs2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  rw [weight_add]
  exact Nat.add_le_add (hp s1 hs1) (hq s2 hs2)

lemma hasMinDeg_mono {σ : Type*} {a b : ℕ} {p : MvPolynomial σ ℂ}
    (hab : a ≤ b) (hp : HasMinDeg b p) : HasMinDeg a p :=
  fun s hs => le_trans hab (hp s hs)

lemma hasMinDeg_one_of_coeff_zero {σ : Type*} {p : MvPolynomial σ ℂ}
    (hp : p.coeff 0 = 0) : HasMinDeg 1 p := by
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    exact (MvPolynomial.mem_support_iff.mp hs) hp
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hs0
  have ha_pos : 1 ≤ s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  exact le_trans ha_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)

lemma hasMinDeg_prod_one {σ ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ t, HasMinDeg 1 (f i)) : HasMinDeg t.card (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Finset.prod_empty]
    intro s _
    exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, add_comm]
    exact hasMinDeg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasMinDeg_prod_one_add_sub {σ ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ t, HasMinDeg 1 (f i)) :
    HasMinDeg 2 (∏ i ∈ t, (1 + f i) - (1 + ∑ i ∈ t, f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [hasMinDeg_zero]
  | insert a s ha ih =>
    have hf_s : ∀ i ∈ s, HasMinDeg 1 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : HasMinDeg 1 (f a) := hf a (Finset.mem_insert_self a s)
    have hsum : HasMinDeg 1 (∑ i ∈ s, f i) := hasMinDeg_sum s f hf_s
    have hQ := ih hf_s
    set P : MvPolynomial σ ℂ := ∏ i ∈ s, (1 + f i)
    set L : MvPolynomial σ ℂ := ∑ i ∈ s, f i
    set Q : MvPolynomial σ ℂ := P - (1 + L)
    have hP_eq : P = 1 + L + Q := by simp [Q]
    have h_id : (1 + f a) * P - (1 + (f a + L)) = f a * L + Q + f a * Q := by
      rw [hP_eq]
      ring
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h_id]
    have hfaQ : HasMinDeg 2 (f a * Q) :=
        hasMinDeg_mono (by omega : 2 ≤ 1 + 2) (hasMinDeg_mul hfa hQ)
    exact hasMinDeg_add (hasMinDeg_add (hasMinDeg_mul hfa hsum) hQ) hfaQ

lemma hasMinDeg_prod_one_add_sub_one {σ ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (hf : ∀ i ∈ t, HasMinDeg 1 (f i)) :
    HasMinDeg 1 (∏ i ∈ t, (1 + f i) - 1) := by
  have h2 := hasMinDeg_mono (by omega : 1 ≤ 2) (hasMinDeg_prod_one_add_sub t f hf)
  have hL := hasMinDeg_sum t f hf
  have h_eq : ∏ i ∈ t, (1 + f i) - 1 =
      (∏ i ∈ t, (1 + f i) - (1 + ∑ i ∈ t, f i)) + ∑ i ∈ t, f i := by ring
  rw [h_eq]
  exact hasMinDeg_add h2 hL

lemma coeff_eq_zero_of_hasMinDeg {σ : Type*} {k : ℕ} {p : MvPolynomial σ ℂ}
    (hp : HasMinDeg k p) {s : σ →₀ ℕ} (hs : weight s < k) : p.coeff s = 0 := by
  by_contra h
  have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr h
  exact absurd (hp s hmem) (Nat.not_le_of_lt hs)

lemma totalDegree_finset_sum_le {σ ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ ℂ)
    (k : ℕ) (hf : ∀ i ∈ t, (f i).totalDegree ≤ k) :
    (∑ i ∈ t, f i).totalDegree ≤ k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma X_eq_monomial {σ : Type*} (a : σ) :
    (X a : MvPolynomial σ ℂ) = monomial (Finsupp.single a 1) 1 := by
  simpa using MvPolynomial.C_mul_X_eq_monomial (R := ℂ) (s := a) (a := 1)

lemma poly_deg_le_one_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℂ)
    (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ e : σ, C (p.coeff (Finsupp.single e 1)) * X e := by
  ext s
  rw [coeff_add_apply, coeff_C]
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases hs0 : weight s = 0
  · obtain rfl := eq_zero_of_weight_eq_zero hs0
    simp only [↓reduceIte]
    have hsum : ∑ e : σ, p.coeff (Finsupp.single e 1) *
        (if Finsupp.single e 1 = (0 : σ →₀ ℕ) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : Finsupp.single e 1 ≠ (0 : σ →₀ ℕ) := by
        intro h
        have hv := congr_arg (fun f : σ →₀ ℕ => f e) h
        simp at hv
      simp [hne]
    rw [hsum, add_zero]
  · by_cases hs1 : weight s = 1
    · obtain ⟨e0, rfl⟩ := eq_single_of_weight_eq_one hs1
      have h0 : (0 : σ →₀ ℕ) ≠ Finsupp.single e0 1 := by
        intro h
        have hv := congr_arg (fun f : σ →₀ ℕ => f e0) h
        simp at hv
      simp only [h0, ↓reduceIte, zero_add]
      have hsum : ∑ e : σ, p.coeff (Finsupp.single e 1) *
          (if Finsupp.single e 1 = Finsupp.single e0 1 then (1 : ℂ) else 0) =
          p.coeff (Finsupp.single e0 1) := by
        rw [Finset.sum_eq_single e0]
        · simp
        · intro e _ he
          have hne : Finsupp.single e 1 ≠ Finsupp.single e0 1 := by
            intro h
            have hv := congr_arg (fun f : σ →₀ ℕ => f e) h
            simp [Ne.symm he] at hv
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ e0) h
      exact hsum.symm
    · have hs_not : s ∉ p.support := by
        intro hmem
        have hle : weight s ≤ p.totalDegree := MvPolynomial.le_totalDegree hmem
        omega
      have hp0 : p.coeff s = 0 := by
        by_contra hc
        exact hs_not (MvPolynomial.mem_support_iff.mpr hc)
      have h0 : (0 : σ →₀ ℕ) ≠ s := by
        intro h
        rw [← h, weight_zero] at hs0
        exact hs0 rfl
      have hsum : ∑ e : σ, p.coeff (Finsupp.single e 1) *
          (if Finsupp.single e 1 = s then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        have hne : Finsupp.single e 1 ≠ s := by
          intro h
          rw [← h, weight_single] at hs1
          exact hs1 rfl
        simp [hne]
      rw [hp0, hsum, add_zero]
      symm
      exact ite_eq_right (fun h => absurd h h0)

lemma lin_coeff2 {σ : Type*} [Fintype σ] [DecidableEq σ] (f g : σ → ℂ) (e1 e2 : σ) :
    ((∑ e : σ, C (f e) * X e) * (∑ e' : σ, C (g e') * X e')).coeff
        (Finsupp.single e1 1 + Finsupp.single e2 1) =
      if e1 = e2 then f e1 * g e1 else f e1 * g e2 + f e2 * g e1 := by
  have hprod : (∑ e : σ, C (f e) * X e) * (∑ e' : σ, C (g e') * X e') =
      ∑ e : σ, ∑ e' : σ, C (f e * g e') * (X e * X e') := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [map_mul]
    ring
  rw [hprod]
  simp only [coeff_sum, coeff_C_mul]
  have h_term : ∀ e e' : σ,
      ((X e : MvPolynomial σ ℂ) * X e').coeff (Finsupp.single e1 1 + Finsupp.single e2 1) =
        if (e = e1 ∧ e' = e2) ∨ (e = e2 ∧ e' = e1) then 1 else 0 := by
    intro e e'
    have hmul : (X e : MvPolynomial σ ℂ) * X e' =
        monomial (Finsupp.single e 1 + Finsupp.single e' 1) 1 := by
      rw [X_eq_monomial, X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, coeff_monomial]
    by_cases hcond : (e = e1 ∧ e' = e2) ∨ (e = e2 ∧ e' = e1)
    · simp only [hcond, ↓reduceIte]
      have heq : Finsupp.single e 1 + Finsupp.single e' 1 =
          Finsupp.single e1 1 + Finsupp.single e2 1 := by
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
      simp [heq]
    · simp only [hcond, ↓reduceIte]
      have hne : Finsupp.single e 1 + Finsupp.single e' 1 ≠
          Finsupp.single e1 1 + Finsupp.single e2 1 := by
        intro heq
        apply hcond
        have heq_e : e = e1 ∨ e = e2 := by
          have hv := congr_arg (fun z : σ →₀ ℕ => z e) heq
          by_contra hneg
          simp only [not_or] at hneg
          have hne1 : e1 ≠ e := fun h => hneg.1 h.symm
          have hne2 : e2 ≠ e := fun h => hneg.2 h.symm
          have hl : 1 ≤ (Finsupp.single e 1 + Finsupp.single e' 1 : σ →₀ ℕ) e := by
            simp [Finsupp.single_apply]
          have hr : (Finsupp.single e1 1 + Finsupp.single e2 1 : σ →₀ ℕ) e = 0 := by
            simp [hne1, hne2]
          omega
        rcases heq_e with rfl | rfl
        · left
          refine ⟨rfl, ?_⟩
          have hcanc : Finsupp.single e' 1 = Finsupp.single e2 1 := add_left_cancel heq
          have hv := congr_arg (fun z : σ →₀ ℕ => z e') hcanc
          by_contra hne
          simp [Ne.symm hne] at hv
        · right
          refine ⟨rfl, ?_⟩
          rw [add_comm (Finsupp.single e1 1)] at heq
          have hcanc : Finsupp.single e' 1 = Finsupp.single e1 1 := add_left_cancel heq
          have hv := congr_arg (fun z : σ →₀ ℕ => z e') hcanc
          by_contra hne
          simp [Ne.symm hne] at hv
      simp [hne]
  simp_rw [h_term]
  by_cases h12 : e1 = e2
  · subst h12
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single e1]
    · rw [Finset.sum_eq_single e1]
      · simp
      · intro e' _ he'
        simp [he']
      · intro h; exact absurd (Finset.mem_univ e1) h
    · intro e _ he
      refine Finset.sum_eq_zero fun e' _ => ?_
      simp [he]
    · intro h; exact absurd (Finset.mem_univ e1) h
  · simp only [h12, ↓reduceIte]
    have hsplit : ∑ e : σ, ∑ e' : σ, f e * g e' *
        (if (e = e1 ∧ e' = e2) ∨ (e = e2 ∧ e' = e1) then (1 : ℂ) else 0) =
        (∑ e' : σ, f e1 * g e' *
          (if (e1 = e1 ∧ e' = e2) ∨ (e1 = e2 ∧ e' = e1) then (1 : ℂ) else 0)) +
        (∑ e' : σ, f e2 * g e' *
          (if (e2 = e1 ∧ e' = e2) ∨ (e2 = e2 ∧ e' = e1) then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_add_sum_compl {e1, e2}]
      have hrest : ∑ x ∈ ({e1, e2} : Finset σ)ᶜ, ∑ e' : σ, f x * g e' *
          (if (x = e1 ∧ e' = e2) ∨ (x = e2 ∧ e' = e1) then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun e' _ => ?_
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2]
      rw [hrest, add_zero, Finset.sum_pair h12]
    rw [hsplit]
    have hs1 : ∑ e' : σ, f e1 * g e' *
        (if (e1 = e1 ∧ e' = e2) ∨ (e1 = e2 ∧ e' = e1) then (1 : ℂ) else 0) = f e1 * g e2 := by
      rw [Finset.sum_eq_single e2]
      · simp
      · intro e' _ he'
        simp [he', h12]
      · intro h; exact absurd (Finset.mem_univ e2) h
    have hs2 : ∑ e' : σ, f e2 * g e' *
        (if (e2 = e1 ∧ e' = e2) ∨ (e2 = e2 ∧ e' = e1) then (1 : ℂ) else 0) = f e2 * g e1 := by
      rw [Finset.sum_eq_single e1]
      · simp
      · intro e' _ he'
        simp [he', Ne.symm h12]
      · intro h; exact absurd (Finset.mem_univ e1) h
    rw [hs1, hs2]

noncomputable def coeff2 {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℂ) (e1 e2 : σ) : ℂ :=
  if e1 = e2 then 2 * p.coeff (Finsupp.single e1 1 + Finsupp.single e2 1)
  else p.coeff (Finsupp.single e1 1 + Finsupp.single e2 1)

lemma coeff2_smul {σ : Type*} [DecidableEq σ] (c : ℂ) (p : MvPolynomial σ ℂ) (e1 e2 : σ) :
    coeff2 (C c * p) e1 e2 = c * coeff2 p e1 e2 := by
  by_cases h : e1 = e2 <;> simp only [coeff2, h, ↓reduceIte, coeff_C_mul]
  · ring

lemma coeff2_lin_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (f g : σ → ℂ) (e1 e2 : σ) :
    coeff2 ((∑ e : σ, C (f e) * X e) * (∑ e' : σ, C (g e') * X e')) e1 e2 =
      f e1 * g e2 + f e2 * g e1 := by
  rw [coeff2, lin_coeff2]
  by_cases h : e1 = e2
  · subst h
    simp
    ring
  · simp [h]

lemma coeff2_eq_zero_of_hasMinDeg3 {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ}
    (hp : HasMinDeg 3 p) (e1 e2 : σ) : coeff2 p e1 e2 = 0 := by
  have hw : weight (Finsupp.single e1 1 + Finsupp.single e2 1) = 2 := by
    rw [weight_add, weight_single, weight_single]
  have hc := coeff_eq_zero_of_hasMinDeg hp (s := Finsupp.single e1 1 + Finsupp.single e2 1)
    (by rw [hw]; decide)
  by_cases h : e1 = e2
  · subst h; simp only [coeff2, ↓reduceIte, hc, mul_zero]
  · simp only [coeff2, h, ↓reduceIte, hc]

lemma coeff2_lin_zero {σ : Type*} [Fintype σ] [DecidableEq σ] (f : σ → ℂ) (e1 e2 : σ) :
    coeff2 (∑ e : σ, C (f e) * X e) e1 e2 = 0 := by
  have hc : (∑ e : σ, C (f e) * X e).coeff (Finsupp.single e1 1 + Finsupp.single e2 1) = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single e 1 ≠ Finsupp.single e1 1 + Finsupp.single e2 1 := by
      intro h
      have hw := congr_arg weight h
      rw [weight_single, weight_add, weight_single, weight_single] at hw
      omega
    simp [hne]
  by_cases h : e1 = e2
  · subst h; simp only [coeff2, ↓reduceIte, hc, mul_zero]
  · simp only [coeff2, h, ↓reduceIte, hc]

lemma coeff2_congr {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ ℂ}
    (hpq : HasMinDeg 3 (p - q)) (e1 e2 : σ) : coeff2 p e1 e2 = coeff2 q e1 e2 := by
  have h := coeff2_eq_zero_of_hasMinDeg3 hpq e1 e2
  by_cases h12 : e1 = e2
  · simp only [coeff2, h12, ↓reduceIte, coeff_sub_apply] at h ⊢
    linear_combination h
  · simp only [coeff2, h12, ↓reduceIte, coeff_sub_apply] at h ⊢
    exact sub_eq_zero.mp h

lemma card_filter_fiber_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : Finset (Equiv.Perm α)) (vals : Finset β) (f : Equiv.Perm α → β)
    (hvals : ∀ σ ∈ T, f σ ∈ vals)
    (act : β → β → Equiv.Perm α → Equiv.Perm α)
    (hact_inv : ∀ a b, a ∈ vals → b ∈ vals → ∀ σ, act b a (act a b σ) = σ)
    (hact_mem : ∀ a b, a ∈ vals → b ∈ vals → ∀ σ ∈ T, act a b σ ∈ T)
    (hact_f : ∀ a b, a ∈ vals → b ∈ vals → ∀ σ ∈ T, f σ = a → f (act a b σ) = b)
    (a0 : β) (ha0 : a0 ∈ vals) :
    T.card = vals.card * (T.filter fun σ => f σ = a0).card := by
  have h_eq : ∀ b ∈ vals, (T.filter fun σ => f σ = b).card =
      (T.filter fun σ => f σ = a0).card := by
    intro b hb
    refine Finset.card_bij (fun σ _ => act b a0 σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨hact_mem b a0 hb ha0 σ hσ.1, hact_f b a0 hb ha0 σ hσ.1 hσ.2⟩
    · intro σ1 _ σ2 _ heq
      have h' := congr_arg (act a0 b) heq
      simpa [hact_inv b a0 hb ha0 σ1, hact_inv b a0 hb ha0 σ2] using h'
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨act a0 b τ, ?_, hact_inv a0 b ha0 hb τ⟩
      rw [Finset.mem_filter]
      exact ⟨hact_mem a0 b ha0 hb τ hτ.1, hact_f a0 b ha0 hb τ hτ.1 hτ.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := vals) hvals]
  rw [Finset.sum_congr rfl h_eq, Finset.sum_const, smul_eq_mul]

lemma card_perm_fix1 {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ a = b).card = (m - 1).factorial := by
  have h_eq := card_filter_fiber_eq (T := Finset.univ) (vals := Finset.univ)
    (f := fun σ : Equiv.Perm (Fin m) => σ a)
    (fun _ _ => Finset.mem_univ _)
    (fun x y σ => Equiv.swap x y * σ)
    (fun x y _ _ σ => by simp [← mul_assoc, Equiv.swap_comm y x])
    (fun _ _ _ _ _ _ => Finset.mem_univ _)
    (fun x y _ _ σ _ hσ => by simp [hσ])
    b (Finset.mem_univ b)
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h_eq
  have hmul : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (Nat.ne_of_gt hm)
  rw [← hmul] at h_eq
  exact Nat.mul_left_cancel hm h_eq.symm

lemma card_perm_fix2 {m : ℕ} (hm : 2 ≤ m) {i1 i2 j1 j2 : Fin m}
    (hi : i1 ≠ i2) (hj : j1 ≠ j2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2).card =
      (m - 2).factorial := by
  let T := Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1
  let vals := Finset.univ.erase i1
  have hi2_mem : i2 ∈ vals := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i2⟩
  have h_eq := card_filter_fiber_eq (T := T) (vals := vals)
    (f := fun σ => σ j2)
    (fun σ hσ => by
      rw [Finset.mem_filter] at hσ
      rw [Finset.mem_erase]
      refine ⟨fun h => hj (σ.injective (hσ.2.trans h.symm)), Finset.mem_univ _⟩)
    (fun x y σ => Equiv.swap x y * σ)
    (fun x y _ _ σ => by simp [← mul_assoc, Equiv.swap_comm y x])
    (fun x y hx hy σ hσ => by
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, hσ.2]
      exact Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hx).symm
        (Finset.ne_of_mem_erase hy).symm)
    (fun x y _ _ σ _ hσ => by simp [hσ])
    i2 hi2_mem
  have hT : T.card = (m - 1).factorial := card_perm_fix1 (by omega) j1 i1
  have hvals : vals.card = m - 1 := by simp [vals]
  have hfilt : T.filter (fun σ => σ j2 = i2) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2 := by
    ext σ
    simp [T]
  rw [hT, hvals, hfilt] at h_eq
  have hmul : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
    have h := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
    rwa [show m - 1 - 1 = m - 2 from by omega] at h
  rw [← hmul] at h_eq
  exact Nat.mul_left_cancel (by omega : 0 < m - 1) h_eq.symm

lemma card_perm_fix3 {m : ℕ} (hm : 3 ≤ m) {i1 i2 i3 j1 j2 j3 : Fin m}
    (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi23 : i2 ≠ i3)
    (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3) (hj12 : j1 ≠ j2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        σ j1 = i1 ∧ σ j2 = i2 ∧ σ j3 = i3).card = (m - 3).factorial := by
  let T := Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2
  let vals := (Finset.univ.erase i1).erase i2
  have hi3_mem : i3 ∈ vals := Finset.mem_erase.mpr
    ⟨hi23.symm, Finset.mem_erase.mpr ⟨hi13.symm, Finset.mem_univ i3⟩⟩
  have h_eq := card_filter_fiber_eq (T := T) (vals := vals)
    (f := fun σ => σ j3)
    (fun σ hσ => by
      rw [Finset.mem_filter] at hσ
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => hj23 (σ.injective (hσ.2.2.trans h.symm)),
        fun h => hj13 (σ.injective (hσ.2.1.trans h.symm)), Finset.mem_univ _⟩)
    (fun x y σ => Equiv.swap x y * σ)
    (fun x y _ _ σ => by simp [← mul_assoc, Equiv.swap_comm y x])
    (fun x y hx hy σ hσ => by
      rw [Finset.mem_filter] at hσ ⊢
      have hx1 : x ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hx2 : x ≠ i2 := Finset.ne_of_mem_erase hx
      have hy1 : y ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hy2 : y ≠ i2 := Finset.ne_of_mem_erase hy
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hσ.2.1]
        exact Equiv.swap_apply_of_ne_of_ne hx1.symm hy1.symm
      · simp only [Equiv.Perm.mul_apply, hσ.2.2]
        exact Equiv.swap_apply_of_ne_of_ne hx2.symm hy2.symm)
    (fun x y _ _ σ _ hσ => by simp [hσ])
    i3 hi3_mem
  have hT : T.card = (m - 2).factorial := card_perm_fix2 (by omega) hi12 hj12
  have hvals : vals.card = m - 2 := by
    have hi2_in : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩
    have hc := Finset.card_erase_of_mem hi2_in
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ,
        Fintype.card_fin] at hc
    change (Finset.univ.erase i1 |>.erase i2).card = m - 2
    rw [hc]
    omega
  have hfilt : T.filter (fun σ => σ j3 = i3) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2 ∧ σ j3 = i3 := by
    ext σ
    simp [T, and_assoc]
  rw [hT, hvals, hfilt] at h_eq
  have hmul : (m - 2) * (m - 3).factorial = (m - 2).factorial := by
    have h := Nat.mul_factorial_pred (by omega : m - 2 ≠ 0)
    rwa [show m - 2 - 1 = m - 3 from by omega] at h
  rw [← hmul] at h_eq
  exact Nat.mul_left_cancel (by omega : 0 < m - 2) h_eq.symm

def testPoint (m : ℕ) [NeZero m] : Fin m × Fin m → ℂ :=
  fun e => if e = (0, 0) then -((m : ℂ) - 1) else 1

noncomputable def shiftPerm (m : ℕ) [NeZero m] : MvPolynomial (Fin m × Fin m) ℂ :=
  MvPolynomial.aeval (fun e => C (testPoint m e) + X e) (perm m)

lemma prod_X_eq_monomial {σ ι : Type*} (S : Finset ι) (f : ι → σ) :
    ∏ j ∈ S, (X (f j) : MvPolynomial σ ℂ) = monomial (∑ j ∈ S, Finsupp.single (f j) 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

lemma shiftPerm_eq (m : ℕ) [NeZero m] :
    shiftPerm m = ∑ σ : Equiv.Perm (Fin m), ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      C (∏ j ∈ Finset.univ \ S, testPoint m (σ j, j)) *
        monomial (∑ j ∈ S, Finsupp.single (σ j, j) 1) 1 := by
  classical
  unfold shiftPerm perm Matrix.permanent
  simp only [Matrix.of_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  have h1 : ∀ j : Fin m, (MvPolynomial.aeval (fun e => C (testPoint m e) + X e))
      (X (σ j, j) : MvPolynomial (Fin m × Fin m) ℂ) = X (σ j, j) + C (testPoint m (σ j, j)) := by
    intro j
    rw [MvPolynomial.aeval_X, add_comm]
  simp_rw [h1]
  have hprod_eq : (∏ j : Fin m, ((X (σ j, j) : MvPolynomial (Fin m × Fin m) ℂ) +
      C (testPoint m (σ j, j)))) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ j ∈ S, (X (σ j, j) : MvPolynomial (Fin m × Fin m) ℂ)) *
          ∏ j ∈ Finset.univ \ S, C (testPoint m (σ j, j)) :=
    Finset.prod_add _ _ _
  rw [hprod_eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [prod_X_eq_monomial, ← map_prod (MvPolynomial.C : ℂ →+* MvPolynomial (Fin m × Fin m) ℂ)]
  ring

lemma mon_eval {m : ℕ} (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    (∑ j ∈ S, Finsupp.single (σ j, j) 1) (a, b) = if b ∈ S ∧ σ b = a then 1 else 0 := by
  rw [finsupp_sum_eval]
  simp only [Finsupp.single_apply]
  by_cases hb : b ∈ S
  · by_cases hσ : σ b = a
    · simp only [hb, hσ, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp [hσ]
      · intro j _ hj
        simp [Prod.ext_iff, hj]
      · intro h; exact absurd hb h
    · have hf : ¬(b ∈ S ∧ σ b = a) := fun h => hσ h.2
      simp only [hf, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjb : j = b
      · subst hjb; simp [Prod.ext_iff, hσ]
      · simp [Prod.ext_iff, hjb]
  · have hf : ¬(b ∈ S ∧ σ b = a) := fun h => hb h.1
    simp only [hf, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j ≠ b := fun h => hb (h ▸ hj)
    simp [Prod.ext_iff, hjb]

lemma mon_eq_zero_iff {m : ℕ} (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    (∑ j ∈ S, Finsupp.single (σ j, j) 1) = 0 ↔ S = ∅ := by
  constructor
  · intro h
    ext b
    simp only [Finset.notMem_empty, iff_false]
    intro hb
    have hv := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z (σ b, b)) h
    rw [mon_eval] at hv
    simp [hb] at hv
  · rintro rfl
    simp

lemma mon_eq_single_iff {m : ℕ} (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (e : Fin m × Fin m) :
    (∑ j ∈ S, Finsupp.single (σ j, j) 1) = Finsupp.single e 1 ↔
      S = {e.2} ∧ σ e.2 = e.1 := by
  constructor
  · intro h
    have he := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z e) h
    rw [mon_eval, Finsupp.single_eq_same] at he
    have hm1 : e.2 ∈ S ∧ σ e.2 = e.1 := by
      by_contra hneg
      rw [ite_eq_right (fun h0 => absurd h0 hneg)] at he
      omega
    refine ⟨?_, hm1.2⟩
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      have hvb := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z (σ b, b)) h
      rw [mon_eval] at hvb
      simp only [hb, and_self, ↓reduceIte, Finsupp.single_apply] at hvb
      by_cases hbe : e = (σ b, b)
      · exact (congr_arg Prod.snd hbe).symm
      · simp [hbe] at hvb
    · rintro rfl
      exact hm1.1
  · rintro ⟨rfl, hσ⟩
    ext x
    rcases x with ⟨a, b⟩
    rw [mon_eval, Finsupp.single_apply]
    by_cases hba : e = (a, b)
    · rcases e with ⟨e1, e2⟩
      have ha : e1 = a := congr_arg Prod.fst hba
      have hb : e2 = b := congr_arg Prod.snd hba
      subst ha; subst hb
      simp [hσ]
    · have hno : ¬(b ∈ ({e.2} : Finset (Fin m)) ∧ σ b = a) := by
        rintro ⟨hb, hσb⟩
        rw [Finset.mem_singleton] at hb
        subst hb
        exact hba (Prod.ext (hσ.symm.trans hσb) rfl)
      rw [ite_eq_right hba, ite_eq_right hno]

lemma mon_eq_pair_iff {m : ℕ} (S : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (e1 e2 : Fin m × Fin m) :
    (∑ j ∈ S, Finsupp.single (σ j, j) 1) = Finsupp.single e1 1 + Finsupp.single e2 1 ↔
      e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 ∧ S = {e1.2, e2.2} ∧ σ e1.2 = e1.1 ∧ σ e2.2 = e2.1 := by
  constructor
  · intro h
    have hval1 : (∑ j ∈ S, Finsupp.single (σ j, j) 1) e1 ≤ 1 := by
      rw [mon_eval]
      by_cases hcond : e1.2 ∈ S ∧ σ e1.2 = e1.1
      · simp [hcond]
      · simp [hcond]
    have hr1 : (Finsupp.single e1 1 + Finsupp.single e2 1 : Fin m × Fin m →₀ ℕ) e1 =
        1 + if e2 = e1 then 1 else 0 := by
      simp [Finsupp.single_apply]
    have hne_e : e1 ≠ e2 := by
      intro heq
      rw [← h, ← heq] at hr1
      simp only [↓reduceIte] at hr1
      omega
    have hm1 : e1.2 ∈ S ∧ σ e1.2 = e1.1 := by
      by_contra hneg
      have hv := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z e1) h
      rw [mon_eval, ite_eq_right (fun h0 => absurd h0 hneg), hr1] at hv
      omega
    have hm2 : e2.2 ∈ S ∧ σ e2.2 = e2.1 := by
      by_contra hneg
      have hv := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z e2) h
      rw [mon_eval, ite_eq_right (fun h0 => absurd h0 hneg)] at hv
      have hr2 : (Finsupp.single e1 1 + Finsupp.single e2 1 : Fin m × Fin m →₀ ℕ) e2 =
          (if e1 = e2 then 1 else 0) + 1 := by
        simp [Finsupp.single_apply]
      rw [hr2] at hv
      omega
    have hne2 : e1.2 ≠ e2.2 := by
      intro hj
      apply hne_e
      exact Prod.ext (hm1.2.symm.trans (hj ▸ hm2.2)) hj
    have hne1 : e1.1 ≠ e2.1 := fun hi => hne2 (σ.injective (hm1.2.trans (hi.trans hm2.2.symm)))
    refine ⟨hne1, hne2, ?_, hm1.2, hm2.2⟩
    ext b
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      have hb1 : (if b ∈ S ∧ σ b = σ b then 1 else 0) = 1 := by simp [hb]
      have hvb := congr_arg (fun z : Fin m × Fin m →₀ ℕ => z (σ b, b)) h
      rw [mon_eval, hb1] at hvb
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hvb
      by_cases hbe1 : e1 = (σ b, b)
      · left; exact (congr_arg Prod.snd hbe1).symm
      · by_cases hbe2 : e2 = (σ b, b)
        · right; exact (congr_arg Prod.snd hbe2).symm
        · simp [hbe1, hbe2] at hvb
    · rintro (rfl | rfl)
      · exact hm1.1
      · exact hm2.1
  · rintro ⟨hne1, hne2, rfl, hσ1, hσ2⟩
    ext x
    rcases x with ⟨a, b⟩
    rw [mon_eval]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases ha1 : (a, b) = e1
    · have h1' : e1 = (a, b) := ha1.symm
      have h2' : e2 ≠ (a, b) := fun h => hne1
        ((congr_arg Prod.fst h1').trans (congr_arg Prod.fst h).symm)
      have hb : b = e1.2 := congr_arg Prod.snd ha1
      have ha : a = e1.1 := congr_arg Prod.fst ha1
      have hcond : (b = e1.2 ∨ b = e2.2) ∧ σ b = a := ⟨Or.inl hb, by rw [hb, hσ1, ha]⟩
      simp [hcond, h1', h2']
    · by_cases ha2 : (a, b) = e2
      · have h2' : e2 = (a, b) := ha2.symm
        have h1' : e1 ≠ (a, b) := fun h => ha1 h.symm
        have hb : b = e2.2 := congr_arg Prod.snd ha2
        have ha : a = e2.1 := congr_arg Prod.fst ha2
        have hcond : (b = e1.2 ∨ b = e2.2) ∧ σ b = a := ⟨Or.inr hb, by rw [hb, hσ2, ha]⟩
        simp [hcond, h1', h2']
      · have hcond : ¬((b = e1.2 ∨ b = e2.2) ∧ σ b = a) := by
          rintro ⟨rfl | rfl, hσ⟩
          · exact ha1 (Prod.ext (hσ.symm.trans hσ1) rfl)
          · exact ha2 (Prod.ext (hσ.symm.trans hσ2) rfl)
        have h1' : e1 ≠ (a, b) := fun h => ha1 h.symm
        have h2' : e2 ≠ (a, b) := fun h => ha2 h.symm
        simp [hcond, h1', h2']

lemma prod_testPoint_eq {m : ℕ} [NeZero m] {S : Finset (Fin m)} (σ : Equiv.Perm (Fin m)) :
    ∏ j ∈ Finset.univ \ S, testPoint m (σ j, j) =
      if (0 : Fin m) ∉ S ∧ σ 0 = 0 then -((m : ℂ) - 1) else 1 := by
  by_cases h0 : (0 : Fin m) ∉ S ∧ σ 0 = 0
  · rw [ite_eq_left h0]
    have h0mem : (0 : Fin m) ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0.1⟩
    rw [← Finset.mul_prod_erase (Finset.univ \ S) _ h0mem]
    have hrest : ∏ j ∈ (Finset.univ \ S).erase 0, testPoint m (σ j, j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      simp [testPoint, hj0]
    have heq0 : ((σ 0, (0 : Fin m)) : Fin m × Fin m) = (0, 0) := Prod.ext h0.2 rfl
    rw [hrest, mul_one, testPoint, ite_eq_left heq0]
  · rw [ite_eq_right h0]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_sdiff] at hj
    have hne : (σ j, j) ≠ ((0 : Fin m), (0 : Fin m)) := by
      intro heq
      apply h0
      have hj0 : j = 0 := congr_arg Prod.snd heq
      subst hj0
      exact ⟨hj.2, congr_arg Prod.fst heq⟩
    simp [testPoint, hne]

lemma coeff_zero_shiftPerm (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (shiftPerm m).coeff 0 = 0 := by
  classical
  rw [shiftPerm_eq m]
  simp only [coeff_sum, coeff_C_mul, coeff_monomial]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ j ∈ Finset.univ \ S, testPoint m (σ j, j)) *
          if ∑ j ∈ S, Finsupp.single (σ j, j) 1 = (0 : Fin m × Fin m →₀ ℕ) then (1 : ℂ) else 0) =
      if σ 0 = 0 then -((m : ℂ) - 1) else 1 := by
    intro σ
    rw [Finset.sum_eq_single ∅]
    · simp only [Finset.sdiff_empty, Finset.sum_empty]
      have h := prod_testPoint_eq (S := (∅ : Finset (Fin m))) σ
      simpa using h
    · intro S _ hS
      have hne := mt (mon_eq_zero_iff S σ).mp hS
      simp [hne]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  simp_rw [hterm]
  rw [Finset.sum_ite]
  have hfix : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ 0 = 0).card =
      (m - 1).factorial := card_perm_fix1 (by omega) 0 0
  have hnofix : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => ¬σ 0 = 0).card =
      m.factorial - (m - 1).factorial := by
    have hcomp_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => ¬σ 0 = 0) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ 0 = 0)ᶜ := by
      ext σ; simp
    rw [hcomp_eq, Finset.card_compl, Fintype.card_perm, Fintype.card_fin, hfix]
  simp only [Finset.sum_const, nsmul_eq_mul, hfix, hnofix, mul_one]
  have hfact : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have hle : (m - 1).factorial ≤ m.factorial := by
    rw [hfact]
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.cast_sub hle, hfact, Nat.cast_mul]
  ring

lemma coeff_single_zero_shiftPerm (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (shiftPerm m).coeff (Finsupp.single (0, 0) 1) =
      ((m - 1).factorial : ℂ) := by
  classical
  rw [shiftPerm_eq m]
  simp only [coeff_sum, coeff_C_mul, coeff_monomial]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ j ∈ Finset.univ \ S, testPoint m (σ j, j)) *
          if ∑ j ∈ S, Finsupp.single (σ j, j) 1 = Finsupp.single ((0 : Fin m), (0 : Fin m)) 1
          then (1 : ℂ) else 0) =
      if σ 0 = 0 then 1 else 0 := by
    intro σ
    by_cases hσ0 : σ 0 = 0
    · simp only [hσ0, ↓reduceIte]
      rw [Finset.sum_eq_single ({0} : Finset (Fin m))]
      · rw [ite_eq_left ((mon_eq_single_iff {0} σ (0, 0)).mpr ⟨rfl, hσ0⟩), mul_one]
        rw [prod_testPoint_eq]
        simp
      · intro S _ hS
        have hne : ∑ j ∈ S, Finsupp.single (σ j, j) 1 ≠
            Finsupp.single ((0 : Fin m), (0 : Fin m)) 1 := by
          rw [ne_eq, mon_eq_single_iff]
          rintro ⟨rfl, _⟩
          exact hS rfl
        rw [ite_eq_right hne, mul_zero]
      · intro h
        exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
    · simp only [hσ0, ↓reduceIte]
      refine Finset.sum_eq_zero fun S _ => ?_
      have hne : ∑ j ∈ S, Finsupp.single (σ j, j) 1 ≠
          Finsupp.single ((0 : Fin m), (0 : Fin m)) 1 := by
        rw [ne_eq, mon_eq_single_iff]
        rintro ⟨_, h0⟩
        exact hσ0 h0
      rw [ite_eq_right hne, mul_zero]
  simp_rw [hterm]
  have hs_boole : (∑ σ : Equiv.Perm (Fin m), if σ 0 = 0 then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ 0 = 0).card : ℂ) := by
    rw [Finset.sum_boole]
  rw [hs_boole, card_perm_fix1 (by omega) 0 0]

def mHess (m : ℕ) [NeZero m] (e1 e2 : Fin m × Fin m) : ℂ :=
  if e1.1 = e2.1 ∨ e1.2 = e2.2 then 0
  else if e1.1 ≠ 0 ∧ e2.1 ≠ 0 ∧ e1.2 ≠ 0 ∧ e2.2 ≠ 0 then -2
  else ((m : ℂ) - 2)

lemma coeff2_shiftPerm (m : ℕ) [NeZero m] (hm : 3 ≤ m) (e1 e2 : Fin m × Fin m) :
    coeff2 (shiftPerm m) e1 e2 =
      ((m - 3).factorial : ℂ) * mHess m e1 e2 := by
  classical
  rcases e1 with ⟨i1, j1⟩
  rcases e2 with ⟨i2, j2⟩
  by_cases hrc : i1 = i2 ∨ j1 = j2
  · have hcoeff : (shiftPerm m).coeff
        (Finsupp.single (i1, j1) 1 + Finsupp.single (i2, j2) 1) = 0 := by
      rw [shiftPerm_eq m]
      simp only [coeff_sum, coeff_C_mul, coeff_monomial]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun S _ => ?_
      have hne : ∑ j ∈ S, Finsupp.single (σ j, j) 1 ≠
          Finsupp.single (i1, j1) 1 + Finsupp.single (i2, j2) 1 := by
        rw [ne_eq, mon_eq_pair_iff]
        rintro ⟨hi, hj, _⟩
        rcases hrc with rfl | rfl <;> contradiction
      rw [ite_eq_right hne, mul_zero]
    rw [mHess, ite_eq_left hrc, mul_zero]
    by_cases he : (i1, j1) = (i2, j2)
    · rcases Prod.ext_iff.mp he with ⟨rfl, rfl⟩
      simp [coeff2, hcoeff]
    · simp [coeff2, he, hcoeff]
  · push Not at hrc
    obtain ⟨hi, hj⟩ := hrc
    have hene : (i1, j1) ≠ (i2, j2) := fun h => hi (congr_arg Prod.fst h)
    rw [coeff2, ite_eq_right hene, mHess, ite_eq_right (not_or.mpr ⟨hi, hj⟩)]
    rw [shiftPerm_eq m]
    simp only [coeff_sum, coeff_C_mul, coeff_monomial]
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∏ j ∈ Finset.univ \ S, testPoint m (σ j, j)) *
            if ∑ j ∈ S, Finsupp.single (σ j, j) 1 =
              Finsupp.single (i1, j1) 1 + Finsupp.single (i2, j2) 1
            then (1 : ℂ) else 0) =
        if σ j1 = i1 ∧ σ j2 = i2 then
          if (0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0 then -((m : ℂ) - 1) else 1
        else 0 := by
      intro σ
      by_cases hσ : σ j1 = i1 ∧ σ j2 = i2
      · rw [ite_eq_left hσ]
        rw [Finset.sum_eq_single ({j1, j2} : Finset (Fin m))]
        · rw [ite_eq_left ((mon_eq_pair_iff {j1, j2} σ (i1, j1) (i2, j2)).mpr
            ⟨hi, hj, rfl, hσ.1, hσ.2⟩), mul_one]
          exact prod_testPoint_eq σ
        · intro S _ hS
          have hne : ∑ j ∈ S, Finsupp.single (σ j, j) 1 ≠
              Finsupp.single (i1, j1) 1 + Finsupp.single (i2, j2) 1 := by
            rw [ne_eq, mon_eq_pair_iff]
            rintro ⟨_, _, rfl, _⟩
            exact hS rfl
          rw [ite_eq_right hne, mul_zero]
        · intro h
          exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
      · rw [ite_eq_right hσ]
        refine Finset.sum_eq_zero fun S _ => ?_
        have hne : ∑ j ∈ S, Finsupp.single (σ j, j) 1 ≠
            Finsupp.single (i1, j1) 1 + Finsupp.single (i2, j2) 1 := by
          rw [ne_eq, mon_eq_pair_iff]
          rintro ⟨_, _, _, h1, h2⟩
          exact hσ ⟨h1, h2⟩
        rw [ite_eq_right hne, mul_zero]
    simp_rw [hterm]
    by_cases hzeros : i1 ≠ 0 ∧ i2 ≠ 0 ∧ j1 ≠ 0 ∧ j2 ≠ 0
    · rw [ite_eq_left hzeros]
      have hsub : ∀ σ : Equiv.Perm (Fin m),
          (if σ j1 = i1 ∧ σ j2 = i2 then
            if (0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0 then -((m : ℂ) - 1) else 1
          else 0) =
          (if σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0 then -((m : ℂ) - 1) else 0) +
            (if (σ j1 = i1 ∧ σ j2 = i2) ∧ ¬(σ 0 = 0) then 1 else 0) := by
        intro σ
        have hj0 : (0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hzeros.2.2.1, Ne.symm hzeros.2.2.2⟩
        by_cases h12 : σ j1 = i1 ∧ σ j2 = i2
        · by_cases h0 : σ 0 = 0
          · have hcond : (0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0 := ⟨hj0, h0⟩
            have hcond2 : σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0 := ⟨h12.1, h12.2, h0⟩
            have hcond3 : ¬((σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0) := fun h => h.2 h0
            rw [ite_eq_left h12, ite_eq_left hcond, ite_eq_left hcond2,
                ite_eq_right hcond3, add_zero]
          · have hcond : ¬((0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0) := fun h => h0 h.2
            have hcond2 : ¬(σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0) := fun h => h0 h.2.2
            have hcond3 : (σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0 := ⟨h12, h0⟩
            rw [ite_eq_left h12, ite_eq_right hcond, ite_eq_right hcond2,
                ite_eq_left hcond3, zero_add]
        · have hcond2 : ¬(σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0) := fun h => h12 ⟨h.1, h.2.1⟩
          have hcond3 : ¬((σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0) := fun h => h12 h.1
          rw [ite_eq_right h12, ite_eq_right hcond2, ite_eq_right hcond3, add_zero]
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2c : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2).card =
          (m - 2).factorial := card_perm_fix2 (by omega) hi hj
      have h3c : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0).card = (m - 3).factorial :=
        card_perm_fix3 hm hi hzeros.1 hzeros.2.1 hzeros.2.2.1 hzeros.2.2.2 hj
      have hcomp : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          (σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0).card =
          (m - 2).factorial - (m - 3).factorial := by
        have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2) =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0) ∪
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              (σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0) := by
          ext σ
          simp [and_assoc]
          tauto
        have hdisj : Disjoint
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => σ j1 = i1 ∧ σ j2 = i2 ∧ σ 0 = 0)
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
              (σ j1 = i1 ∧ σ j2 = i2) ∧ ¬σ 0 = 0) := by
          rw [Finset.disjoint_filter]
          intro σ _ h1 h2
          exact h2.2 h1.2.2
        have hc := congr_arg Finset.card hpart
        rw [Finset.card_union_of_disjoint hdisj, h2c, h3c] at hc
        omega
      rw [h3c, hcomp]
      have hfact : (m - 2).factorial = (m - 2) * (m - 3).factorial :=
        (Nat.mul_factorial_pred (by omega : m - 2 ≠ 0)).symm.trans
            (by rw [show m - 2 - 1 = m - 3 from by omega])
      have hle : (m - 3).factorial ≤ (m - 2).factorial := by
        rw [hfact]
        exact Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.cast_sub hle, hfact, Nat.cast_mul, Nat.cast_sub (by omega)]
      ring
    · rw [ite_eq_right hzeros]
      have hsub : ∀ σ : Equiv.Perm (Fin m),
          (if σ j1 = i1 ∧ σ j2 = i2 then
            if (0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0 then -((m : ℂ) - 1) else 1
          else 0) =
          if σ j1 = i1 ∧ σ j2 = i2 then 1 else 0 := by
        intro σ
        by_cases h12 : σ j1 = i1 ∧ σ j2 = i2
        · rw [ite_eq_left h12, ite_eq_left h12]
          have hfalse : ¬((0 : Fin m) ∉ ({j1, j2} : Finset (Fin m)) ∧ σ 0 = 0) := by
            rintro ⟨hj0, hσ0⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj0
            apply hzeros
            refine ⟨?_, ?_, Ne.symm hj0.1, Ne.symm hj0.2⟩
            · intro hi1; exact hj0.1 (σ.injective (h12.1.trans (hi1.trans hσ0.symm))).symm
            · intro hi2; exact hj0.2 (σ.injective (h12.2.trans (hi2.trans hσ0.symm))).symm
          exact ite_eq_right hfalse
        · rw [ite_eq_right h12, ite_eq_right h12]
      simp_rw [hsub, Finset.sum_boole, card_perm_fix2 (by omega) hi hj]
      have hfact : (m - 2).factorial = (m - 2) * (m - 3).factorial :=
        (Nat.mul_factorial_pred (by omega : m - 2 ≠ 0)).symm.trans
            (by rw [show m - 2 - 1 = m - 3 from by omega])
      rw [hfact, Nat.cast_mul, Nat.cast_sub (by omega)]
      ring

lemma mHess_mulVec_eq_zero (m : ℕ) [NeZero m] (hm : 3 ≤ m) (v : Fin m × Fin m → ℂ)
    (hv : ∀ e1 : Fin m × Fin m, ∑ e2 : Fin m × Fin m, mHess m e1 e2 * v e2 = 0) :
    v = 0 := by
  have hm2 : ((m : ℂ) - 2) ≠ 0 := by
    intro h
    have h1 : (m : ℂ) = ((2 : ℕ) : ℂ) := by linear_combination h
    have := Nat.cast_injective (R := ℂ) h1
    omega
  have hm1 : ((m : ℂ) - 1) ≠ 0 := by
    intro h
    have h1 : (m : ℂ) = ((1 : ℕ) : ℂ) := by linear_combination h
    have := Nat.cast_injective (R := ℂ) h1
    omega
  let R' : Fin m → ℂ := fun i => ∑ b ∈ Finset.univ.erase (0 : Fin m), v (i, b)
  let C' : Fin m → ℂ := fun j => ∑ a ∈ Finset.univ.erase (0 : Fin m), v (a, j)
  let T' : ℂ := ∑ a ∈ Finset.univ.erase (0 : Fin m), ∑ b ∈ Finset.univ.erase (0 : Fin m), v (a, b)
  have h00 : ∑ e2 : Fin m × Fin m, mHess m (0, 0) e2 * v e2 = ((m : ℂ) - 2) * T' := by
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : Fin m, ∑ b : Fin m, mHess m (0, 0) (a, b) * v (a, b) =
        if a = 0 then 0 else ((m : ℂ) - 2) * ∑ b ∈ Finset.univ.erase 0, v (a, b) := by
      intro a
      by_cases ha0 : a = 0
      · subst ha0
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [mHess]
      · simp only [ha0, ↓reduceIte]
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
        have hb0 : mHess m (0, 0) (a, 0) * v (a, 0) = 0 := by simp [mHess]
        rw [hb0, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0' : b ≠ 0 := Finset.ne_of_mem_erase hb
        simp [mHess, Ne.symm ha0, Ne.symm hb0']
    simp_rw [ha, Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun a : Fin m => ¬a = 0) = Finset.univ.erase 0 := by
      ext x; simp
    rw [hfilt]
  have hT' : T' = 0 := by
    have h0 := hv (0, 0)
    rw [h00, mul_eq_zero] at h0
    exact h0.resolve_left hm2
  have h0j : ∀ j : Fin m, j ≠ 0 →
      ∑ e2 : Fin m × Fin m, mHess m (0, j) e2 * v e2 = ((m : ℂ) - 2) * (C' 0 + T' - C' j) := by
    intro j hj
    rw [Fintype.sum_prod_type]
    have ha : ∀ a : Fin m, ∑ b : Fin m, mHess m (0, j) (a, b) * v (a, b) =
        if a = 0 then 0 else ((m : ℂ) - 2) *
            (v (a, 0) + (∑ b ∈ Finset.univ.erase 0, v (a, b)) - v (a, j)) := by
      intro a
      by_cases ha0 : a = 0
      · subst ha0
        simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun b _ => by simp [mHess]
      · simp only [ha0, ↓reduceIte]
        have heq1 : ∑ b : Fin m, mHess m (0, j) (a, b) * v (a, b) =
            ((m : ℂ) - 2) * ∑ b ∈ Finset.univ.erase j, v (a, b) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Finset.mul_sum]
          have hbj : mHess m (0, j) (a, j) * v (a, j) = 0 := by simp [mHess]
          rw [hbj, zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbj' : b ≠ j := Finset.ne_of_mem_erase hb
          simp [mHess, Ne.symm ha0, hbj'.symm]
        rw [heq1]
        congr 1
        have hsum_all : ∑ b : Fin m, v (a, b) = v (a, 0) + ∑ b ∈ Finset.univ.erase 0, v (a, b) :=
          (Finset.add_sum_erase Finset.univ (fun b => v (a, b)) (Finset.mem_univ 0)).symm
        have hsum_j : ∑ b : Fin m, v (a, b) = v (a, j) + ∑ b ∈ Finset.univ.erase j, v (a, b) :=
          (Finset.add_sum_erase Finset.univ (fun b => v (a, b)) (Finset.mem_univ j)).symm
        linear_combination hsum_all - hsum_j
    simp_rw [ha, Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun a : Fin m => ¬a = 0) = Finset.univ.erase 0 := by
      ext x; simp
    rw [hfilt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, C', T']
  have hCj_eq : ∀ j : Fin m, j ≠ 0 → C' j = C' 0 := by
    intro j hj
    have h1 := hv (0, j)
    rw [h0j j hj, hT', add_zero, mul_eq_zero] at h1
    have h2 := h1.resolve_left hm2
    exact (sub_eq_zero.mp h2).symm
  have hC0 : C' 0 = 0 := by
    have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin m), C' j = T' :=
      Finset.sum_comm
    have hconst : ∑ j ∈ Finset.univ.erase (0 : Fin m), C' j = ((m : ℂ) - 1) * C' 0 := by
      rw [Finset.sum_congr rfl (fun j hj => hCj_eq j (Finset.ne_of_mem_erase hj))]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hT', hconst, mul_eq_zero] at hsum
    exact hsum.resolve_left hm1
  have hC' : ∀ j : Fin m, C' j = 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact hC0
    · rw [hCj_eq j hj, hC0]
  have hT'_swap : T' = ∑ b ∈ Finset.univ.erase (0 : Fin m),
      ∑ a ∈ Finset.univ.erase (0 : Fin m), v (a, b) := Finset.sum_comm
  have hi0 : ∀ i : Fin m, i ≠ 0 →
      ∑ e2 : Fin m × Fin m, mHess m (i, 0) e2 * v e2 = ((m : ℂ) - 2) * (R' 0 + T' - R' i) := by
    intro i hi
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hb : ∀ b : Fin m, ∑ a : Fin m, mHess m (i, 0) (a, b) * v (a, b) =
        if b = 0 then 0 else ((m : ℂ) - 2) *
            (v (0, b) + (∑ a ∈ Finset.univ.erase 0, v (a, b)) - v (i, b)) := by
      intro b
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun a _ => by simp [mHess]
      · simp only [hb0, ↓reduceIte]
        have heq1 : ∑ a : Fin m, mHess m (i, 0) (a, b) * v (a, b) =
            ((m : ℂ) - 2) * ∑ a ∈ Finset.univ.erase i, v (a, b) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.mul_sum]
          have hai : mHess m (i, 0) (i, b) * v (i, b) = 0 := by simp [mHess]
          rw [hai, zero_add]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hai' : a ≠ i := Finset.ne_of_mem_erase ha
          simp [mHess, hai'.symm, Ne.symm hb0]
        rw [heq1]
        congr 1
        have hsum_all : ∑ a : Fin m, v (a, b) = v (0, b) + ∑ a ∈ Finset.univ.erase 0, v (a, b) :=
          (Finset.add_sum_erase Finset.univ (fun a => v (a, b)) (Finset.mem_univ 0)).symm
        have hsum_i : ∑ a : Fin m, v (a, b) = v (i, b) + ∑ a ∈ Finset.univ.erase i, v (a, b) :=
          (Finset.add_sum_erase Finset.univ (fun a => v (a, b)) (Finset.mem_univ i)).symm
        linear_combination hsum_all - hsum_i
    simp_rw [hb, Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun b : Fin m => ¬b = 0) = Finset.univ.erase 0 := by
      ext x; simp
    rw [hfilt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change ((m : ℂ) - 2) * (R' 0 + (∑ b ∈ Finset.univ.erase (0 : Fin m),
      ∑ a ∈ Finset.univ.erase (0 : Fin m), v (a, b)) - R' i) = ((m : ℂ) - 2) * (R' 0 + T' - R' i)
    rw [← hT'_swap]
  have hRi_eq : ∀ i : Fin m, i ≠ 0 → R' i = R' 0 := by
    intro i hi
    have h1 := hv (i, 0)
    rw [hi0 i hi, hT', add_zero, mul_eq_zero] at h1
    have h2 := h1.resolve_left hm2
    exact (sub_eq_zero.mp h2).symm
  have hR0 : R' 0 = 0 := by
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin m), R' i = T' := rfl
    have hconst : ∑ i ∈ Finset.univ.erase (0 : Fin m), R' i = ((m : ℂ) - 1) * R' 0 := by
      rw [Finset.sum_congr rfl (fun i hi => hRi_eq i (Finset.ne_of_mem_erase hi))]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hT', hconst, mul_eq_zero] at hsum
    exact hsum.resolve_left hm1
  have hR' : ∀ i : Fin m, R' i = 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact hR0
    · rw [hRi_eq i hi, hR0]
  have hij : ∀ i j : Fin m, i ≠ 0 → j ≠ 0 →
      ((m : ℂ) - 2) * (v (0, 0) - v (0, j) - v (i, 0)) - 2 * v (i, j) = 0 := by
    intro i j hi hj
    have h := hv (i, j)
    rw [Fintype.sum_prod_type] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))] at h
    have ha0 : ∑ b : Fin m, mHess m (i, j) (0, b) * v (0, b) =
        ((m : ℂ) - 2) * (v (0, 0) + R' 0 - v (0, j)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hbj : mHess m (i, j) (0, j) * v (0, j) = 0 := by simp [mHess]
      rw [hbj, zero_add]
      have hrest : ∑ b ∈ Finset.univ.erase j, mHess m (i, j) (0, b) * v (0, b) =
          ((m : ℂ) - 2) * ∑ b ∈ Finset.univ.erase j, v (0, b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbj' : b ≠ j := Finset.ne_of_mem_erase hb
        simp [mHess, hi, hbj'.symm]
      rw [hrest]
      congr 1
      have hsum_all : ∑ b : Fin m, v (0, b) = v (0, 0) + R' 0 :=
        (Finset.add_sum_erase Finset.univ (fun b => v (0, b)) (Finset.mem_univ 0)).symm
      have hsum_j : ∑ b : Fin m, v (0, b) = v (0, j) + ∑ b ∈ Finset.univ.erase j, v (0, b) :=
        (Finset.add_sum_erase Finset.univ (fun b => v (0, b)) (Finset.mem_univ j)).symm
      linear_combination hsum_all - hsum_j
    have ha_nz :
        ∑ a ∈ Finset.univ.erase (0 : Fin m), ∑ b : Fin m, mHess m (i, j) (a, b) * v (a, b) =
        ((m : ℂ) - 2) * (C' 0 - v (i, 0)) +
          (-2) * ∑ a ∈ (Finset.univ.erase (0 : Fin m)).erase i,
            ∑ b ∈ (Finset.univ.erase (0 : Fin m)).erase j, v (a, b) := by
      have hb_each : ∀ a ∈ Finset.univ.erase (0 : Fin m),
          ∑ b : Fin m, mHess m (i, j) (a, b) * v (a, b) =
            (if a = i then 0 else ((m : ℂ) - 2) * v (a, 0)) +
            (if a = i then 0 else (-2) *
                ∑ b ∈ (Finset.univ.erase (0 : Fin m)).erase j, v (a, b)) := by
        intro a ha
        have ha0' : a ≠ 0 := Finset.ne_of_mem_erase ha
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
        by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, add_zero]
          have h0 : mHess m (a, j) (a, 0) * v (a, 0) = 0 := by simp [mHess]
          have hr : ∑ b ∈ Finset.univ.erase 0, mHess m (a, j) (a, b) * v (a, b) = 0 :=
            Finset.sum_eq_zero fun b _ => by simp [mHess]
          rw [h0, hr, zero_add]
        · simp only [hai, ↓reduceIte]
          have h0 : mHess m (i, j) (a, 0) * v (a, 0) = ((m : ℂ) - 2) * v (a, 0) := by
            simp [mHess, Ne.symm hai, hj]
          have hr : ∑ b ∈ Finset.univ.erase 0, mHess m (i, j) (a, b) * v (a, b) =
              (-2) * ∑ b ∈ (Finset.univ.erase (0 : Fin m)).erase j, v (a, b) := by
            have hj_in : j ∈ Finset.univ.erase (0 : Fin m) :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_in, Finset.mul_sum]
            have hbj : mHess m (i, j) (a, j) * v (a, j) = 0 := by simp [mHess]
            rw [hbj, zero_add]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbj' : b ≠ j := Finset.ne_of_mem_erase hb
            have hb0' : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
            simp [mHess, Ne.symm hai, hbj'.symm, hi, ha0', hj, hb0']
          rw [h0, hr]
      rw [Finset.sum_congr rfl hb_each, Finset.sum_add_distrib]
      have hfst : ∑ a ∈ Finset.univ.erase (0 : Fin m),
          (if a = i then (0 : ℂ) else ((m : ℂ) - 2) * v (a, 0)) =
          ((m : ℂ) - 2) * (C' 0 - v (i, 0)) := by
        have hi_in : i ∈ Finset.univ.erase (0 : Fin m) :=
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_in, ite_eq_left rfl, zero_add]
        have hcong : ∑ a ∈ (Finset.univ.erase 0).erase i,
            (if a = i then (0 : ℂ) else ((m : ℂ) - 2) * v (a, 0)) =
            ((m : ℂ) - 2) * ∑ a ∈ (Finset.univ.erase 0).erase i, v (a, 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => by
            simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
        rw [hcong]
        have hsplitC : C' 0 = v (i, 0) + ∑ a ∈ (Finset.univ.erase 0).erase i, v (a, 0) :=
          (Finset.add_sum_erase _ (fun a => v (a, 0)) hi_in).symm
        rw [hsplitC]
        ring
      have hsnd : ∑ a ∈ Finset.univ.erase (0 : Fin m),
          (if a = i then (0 : ℂ) else (-2 : ℂ) * ∑ b ∈ (Finset.univ.erase 0).erase j, v (a, b)) =
          (-2) * ∑ a ∈ (Finset.univ.erase 0).erase i,
            ∑ b ∈ (Finset.univ.erase 0).erase j, v (a, b) := by
        have hi_in : i ∈ Finset.univ.erase (0 : Fin m) :=
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_in, ite_eq_left rfl, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => by
          simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
      rw [hfst, hsnd]
    have hie : ∑ a ∈ (Finset.univ.erase (0 : Fin m)).erase i,
        ∑ b ∈ (Finset.univ.erase (0 : Fin m)).erase j, v (a, b) = v (i, j) := by
      have hi_in : i ∈ Finset.univ.erase (0 : Fin m) := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hj_in : j ∈ Finset.univ.erase (0 : Fin m) := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hb_eq : ∀ a ∈ (Finset.univ.erase (0 : Fin m)).erase i,
          ∑ b ∈ (Finset.univ.erase (0 : Fin m)).erase j, v (a, b) = R' a - v (a, j) := by
        intro a _
        have hs := Finset.add_sum_erase (Finset.univ.erase 0) (fun b => v (a, b)) hj_in
        change v (a, j) + ∑ b ∈ (Finset.univ.erase 0).erase j, v (a, b) = R' a at hs
        linear_combination hs
      rw [Finset.sum_congr rfl hb_eq, Finset.sum_sub_distrib]
      have hsumR : ∑ a ∈ (Finset.univ.erase (0 : Fin m)).erase i, R' a = T' - R' i := by
        have hs := Finset.add_sum_erase (Finset.univ.erase 0) R' hi_in
        change R' i + ∑ a ∈ (Finset.univ.erase 0).erase i, R' a = T' at hs
        linear_combination hs
      have hsumC : ∑ a ∈ (Finset.univ.erase (0 : Fin m)).erase i, v (a, j) = C' j - v (i, j) := by
        have hs := Finset.add_sum_erase (Finset.univ.erase 0) (fun a => v (a, j)) hi_in
        change v (i, j) + ∑ a ∈ (Finset.univ.erase 0).erase i, v (a, j) = C' j at hs
        linear_combination hs
      rw [hsumR, hsumC, hT', hR' i, hC' j]
      ring
    rw [ha0, ha_nz, hie, hR0, hC0] at h
    linear_combination h
  have hvi0 : ∀ i : Fin m, i ≠ 0 → v (i, 0) = v (0, 0) := by
    intro i hi
    have hsum := Finset.sum_eq_zero (f := fun j : Fin m =>
      ((m : ℂ) - 2) * (v (0, 0) - v (0, j) - v (i, 0)) - 2 * v (i, j))
      (s := Finset.univ.erase 0)
      (fun j hj => hij i j hi (Finset.ne_of_mem_erase hj))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hsplit : ∑ j ∈ Finset.univ.erase (0 : Fin m), (v (0, 0) - v (0, j) - v (i, 0)) =
        ((m : ℂ) - 1) * (v (0, 0) - v (i, 0)) - R' 0 := by
      have hs1 : ∑ _j ∈ Finset.univ.erase (0 : Fin m), (v (0, 0) - v (i, 0)) =
          ((m : ℂ) - 1) * (v (0, 0) - v (i, 0)) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hs2 : ∑ j ∈ Finset.univ.erase (0 : Fin m), (v (0, 0) - v (0, j) - v (i, 0)) =
          (∑ _j ∈ Finset.univ.erase (0 : Fin m), (v (0, 0) - v (i, 0))) - R' 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hs2, hs1]
    rw [hsplit, hR0] at hsum
    have hRi_sum : ∑ j ∈ Finset.univ.erase (0 : Fin m), v (i, j) = R' i := rfl
    rw [hRi_sum, hR' i] at hsum
    have hzero : ((m : ℂ) - 2) * ((m : ℂ) - 1) * (v (0, 0) - v (i, 0)) = 0 := by
      linear_combination hsum
    have hdiff : v (0, 0) - v (i, 0) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hm2 hm1)
    exact (sub_eq_zero.mp hdiff).symm
  have hv00 : v (0, 0) = 0 := by
    have hsum := hC0
    have hcong : ∑ i ∈ Finset.univ.erase (0 : Fin m), v (i, 0) = ((m : ℂ) - 1) * v (0, 0) := by
      rw [Finset.sum_congr rfl (fun i hi => hvi0 i (Finset.ne_of_mem_erase hi))]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    change (∑ i ∈ Finset.univ.erase (0 : Fin m), v (i, 0)) = 0 at hsum
    rw [hcong, mul_eq_zero] at hsum
    exact hsum.resolve_left hm1
  have hv0j : ∀ j : Fin m, j ≠ 0 → v (0, j) = 0 := by
    intro j hj
    have hsum := Finset.sum_eq_zero (f := fun i : Fin m =>
      ((m : ℂ) - 2) * (v (0, 0) - v (0, j) - v (i, 0)) - 2 * v (i, j))
      (s := Finset.univ.erase 0)
      (fun i hi => hij i j (Finset.ne_of_mem_erase hi) hj)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hcong : ∑ i ∈ Finset.univ.erase (0 : Fin m), (v (0, 0) - v (0, j) - v (i, 0)) =
        ((m : ℂ) - 1) * (-v (0, j)) := by
      have heach : ∀ i ∈ Finset.univ.erase (0 : Fin m),
          v (0, 0) - v (0, j) - v (i, 0) = -v (0, j) := by
        intro i hi
        rw [hvi0 i (Finset.ne_of_mem_erase hi), hv00]
        ring
      rw [Finset.sum_congr rfl heach, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcong] at hsum
    have hCj_sum : ∑ i ∈ Finset.univ.erase (0 : Fin m), v (i, j) = C' j := rfl
    rw [hCj_sum, hC' j] at hsum
    have hzero : -(((m : ℂ) - 2) * ((m : ℂ) - 1)) * v (0, j) = 0 := by linear_combination hsum
    exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (mul_ne_zero hm2 hm1))
  ext ⟨i, j⟩
  simp only [Pi.zero_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; exact hv00
  · subst hi; exact hv0j j hj
  · subst hj; rw [hvi0 i hi, hv00]
  · have h := hij i j hi hj
    rw [hv00, hv0j j hj, hvi0 i hi, hv00] at h
    have h2 : (-2 : ℂ) * v (i, j) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma m_ge_three_reduced (m n r k : ℕ) [NeZero m] (hm : 3 ≤ m)
    (hk_def : k = n - r) (hr_le : r ≤ n)
    (D : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) (MvPolynomial (Fin m × Fin m) ℂ))
    (u : ℂ) (hu : u ≠ 0) (hD_det : D.det = C u * shiftPerm m)
    (hD_deg : ∀ p q, (D p q).totalDegree ≤ 1)
    (hD0_eq : ∀ p q, (D p q).coeff 0 =
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0) p q) :
    m ^ 2 ≤ 2 * n := by
  classical
  let σ_var := Fin m × Fin m
  let L : Fin r ⊕ Fin k → Fin r ⊕ Fin k → σ_var → ℂ :=
    fun p q e => (D p q).coeff (Finsupp.single e 1)
  have hD_eq : ∀ p q, D p q = C ((D p q).coeff 0) + ∑ e : σ_var, C (L p q e) * X e := by
    intro p q
    exact poly_deg_le_one_eq (D p q) (hD_deg p q)
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    have hsub : IsEmpty (Fin k) := by rw [hk0]; infer_instance
    have hD_const : D.map MvPolynomial.constantCoeff = 1 := by
      ext (i1 | j1) (i2 | j2)
      · simp [MvPolynomial.constantCoeff_eq, hD0_eq, Matrix.one_apply]
      · exact hsub.elim j2
      · exact hsub.elim j1
      · exact hsub.elim j1
    have h0_det : (D.det).coeff 0 = 1 := by
      rw [← MvPolynomial.constantCoeff_eq]
      let cc : MvPolynomial σ_var ℂ →+* ℂ := MvPolynomial.constantCoeff
      change cc (D.det) = 1
      rw [cc.map_det D]
      change (D.map MvPolynomial.constantCoeff).det = 1
      rw [hD_const, Matrix.det_one]
    rw [hD_det, coeff_C_mul, coeff_zero_shiftPerm m (by omega)] at h0_det
    norm_num at h0_det
  have hk_not_ge2 : ¬ (2 ≤ k) := by
    intro hk2
    have hcol_zero : ∀ p : Fin r ⊕ Fin k, ∀ j : Fin k,
        HasMinDeg 1 (D p (Sum.inr j)) := by
      intro p j
      apply hasMinDeg_one_of_coeff_zero
      rw [hD0_eq]
      cases p <;> simp
    have hD_min2 : HasMinDeg 2 D.det := by
      rw [Matrix.det_apply']
      refine hasMinDeg_sum Finset.univ _ fun π _ => ?_
      let colR : Finset (Fin r ⊕ Fin k) := Finset.univ.image Sum.inr
      have hcard : colR.card = k := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hprod_eq : ∏ i : Fin r ⊕ Fin k, D (π i) i =
          (∏ i ∈ colR, D (π i) i) * ∏ i ∈ colRᶜ, D (π i) i :=
        (Finset.prod_mul_prod_compl colR (fun i => D (π i) i)).symm
      have h1_c : HasMinDeg colR.card (∏ x ∈ colR, D (π x) x) := by
        refine hasMinDeg_prod_one colR (fun x => D (π x) x) fun x hx => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hcol_zero (π (Sum.inr j)) j
      have h1 : HasMinDeg k (∏ x ∈ colR, D (π x) x) := by
        rwa [hcard] at h1_c
      have h2 : HasMinDeg 0 (∏ x ∈ colRᶜ, D (π x) x) := fun _ _ => Nat.zero_le _
      have hmul : HasMinDeg k (∏ i : Fin r ⊕ Fin k, D (π i) i) := by
        rw [hprod_eq]
        simpa using hasMinDeg_mul h1 h2
      have hconst0 : HasMinDeg (σ := σ_var) 0 (C (Equiv.Perm.sign π : ℂ)) :=
        fun _ _ => Nat.zero_le _
      have hsmul_eq : (↑↑(Equiv.Perm.sign π) : MvPolynomial σ_var ℂ) *
          ∏ i : Fin r ⊕ Fin k, D (π i) i =
          (C (Equiv.Perm.sign π : ℂ) : MvPolynomial σ_var ℂ) *
            ∏ i : Fin r ⊕ Fin k, D (π i) i := by
        rw [← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial σ_var ℂ)]
      rw [hsmul_eq]
      simpa using hasMinDeg_mul hconst0 (hasMinDeg_mono hk2 hmul)
    have hc1 :=
        coeff_eq_zero_of_hasMinDeg hD_min2 (s := Finsupp.single ((0 : Fin m), (0 : Fin m)) 1)
      (by rw [weight_single]; decide)
    rw [hD_det, coeff_C_mul, coeff_single_zero_shiftPerm m (by omega)] at hc1
    have hfact_ne : ((m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact absurd hc1 (mul_ne_zero hu hfact_ne)
  have hk_eq1 : k = 1 := by omega
  have hr_add1 : r + 1 = n := by omega
  let z : Fin r ⊕ Fin k := Sum.inr ⟨0, by omega⟩
  have hz_uniq : ∀ j : Fin k, Sum.inr j = z := fun j => congr_arg Sum.inr (Fin.ext (by omega))
  let D1 : Fin r ⊕ Fin k → Fin r ⊕ Fin k → MvPolynomial σ_var ℂ :=
    fun p q => ∑ e : σ_var, C (L p q e) * X e
  have hD1_min1 : ∀ p q, HasMinDeg 1 (D1 p q) := by
    intro p q
    refine hasMinDeg_one_of_coeff_zero ?_
    simp only [D1, coeff_sum, coeff_C_mul, coeff_X]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne : Finsupp.single e 1 ≠ (0 : σ_var →₀ ℕ) := by
      intro h
      have hv := congr_arg (fun f : σ_var →₀ ℕ => f e) h
      simp at hv
    simp [hne]
  have hD_diag : ∀ i : Fin r, D (Sum.inl i) (Sum.inl i) = 1 + D1 (Sum.inl i) (Sum.inl i) := by
    intro i
    rw [hD_eq, hD0_eq]
    simp [D1]
  have hD_coeff0_eq0 : ∀ π : Equiv.Perm (Fin r ⊕ Fin k), ∀ x,
      (π x ≠ x ∨ x = z) → HasMinDeg 1 (D (π x) x) := by
    intro π x hx
    apply hasMinDeg_one_of_coeff_zero
    rw [hD0_eq]
    rcases x with i | j
    · rcases hx with hne | hzeq
      · cases hp : π (Sum.inl i) with
        | inl i' =>
          have hii : i' ≠ i := fun h => hne (by rw [hp, h])
          simp [hii]
        | inr j' => simp
      · simp [z] at hzeq
    · cases π (Sum.inr j) <;> simp
  let S_diag : MvPolynomial σ_var ℂ := ∑ i : Fin r, D1 (Sum.inl i) (Sum.inl i)
  let mainPoly : MvPolynomial σ_var ℂ :=
    D1 z z + S_diag * D1 z z - ∑ i : Fin r, D1 z (Sum.inl i) * D1 (Sum.inl i) z
  have h_id_perm : HasMinDeg 3
      ((C (Equiv.Perm.sign (1 : Equiv.Perm (Fin r ⊕ Fin k)) : ℂ) *
        ∏ x, D ((1 : Equiv.Perm (Fin r ⊕ Fin k)) x) x) -
        (D1 z z + S_diag * D1 z z)) := by
    simp only [Units.val_one, Int.cast_one, map_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [Fintype.prod_sum_type]
    have hz_prod : ∏ j : Fin k, D (Sum.inr j) (Sum.inr j) = D1 z z := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · have hDz : D z z = D1 z z := by rw [hD_eq, hD0_eq]; simp [z, D1]
        exact hDz
      · intro j _ hj
        exfalso; apply hj; exact Fin.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz_prod]
    simp_rw [hD_diag]
    set P := ∏ i : Fin r, (1 + D1 (Sum.inl i) (Sum.inl i))
    have hsub : P * D1 z z - (D1 z z + S_diag * D1 z z) =
        (P - (1 + S_diag)) * D1 z z := by ring
    rw [hsub, show (3 : ℕ) = 2 + 1 from rfl]
    exact hasMinDeg_mul (hasMinDeg_prod_one_add_sub Finset.univ
      (fun i => D1 (Sum.inl i) (Sum.inl i)) (fun i _ => hD1_min1 _ _)) (hD1_min1 z z)
  have h_swap_perm : ∀ i : Fin r, HasMinDeg 3
      ((C (Equiv.Perm.sign (Equiv.swap (Sum.inl i) z) : ℂ) *
        ∏ x, D ((Equiv.swap (Sum.inl i) z) x) x) -
        (- (D1 z (Sum.inl i) * D1 (Sum.inl i) z))) := by
    intro i
    have hne : Sum.inl i ≠ z := by simp [z]
    rw [Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one]
    rw [Fintype.prod_sum_type]
    have hz_prod : ∏ j : Fin k, D (Equiv.swap (Sum.inl i) z (Sum.inr j)) (Sum.inr j) =
        D (Sum.inl i) z := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩]
      · simp [z]
      · intro j _ hj; exfalso; apply hj; exact Fin.ext (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hi_prod : ∏ q : Fin r, D (Equiv.swap (Sum.inl i) z (Sum.inl q)) (Sum.inl q) =
        D z (Sum.inl i) * ∏ q ∈ Finset.univ.erase i, (1 + D1 (Sum.inl q) (Sum.inl q)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqi : (Sum.inl q : Fin r ⊕ Fin k) ≠ Sum.inl i :=
          fun h => Finset.ne_of_mem_erase hq (Sum.inl.inj h)
        have hqz : Sum.inl q ≠ z := by simp [z]
        rw [Equiv.swap_apply_of_ne_of_ne hqi hqz, hD_diag q]
    have hD_iz : D (Sum.inl i) z = D1 (Sum.inl i) z := by rw [hD_eq, hD0_eq]; simp [z, D1]
    have hD_zi : D z (Sum.inl i) = D1 z (Sum.inl i) := by rw [hD_eq, hD0_eq]; simp [z, D1]
    rw [hz_prod, hi_prod, hD_iz, hD_zi]
    set P := ∏ q ∈ Finset.univ.erase i, (1 + D1 (Sum.inl q) (Sum.inl q))
    have heq : (-1 : MvPolynomial σ_var ℂ) * (D1 z (Sum.inl i) * P * D1 (Sum.inl i) z) -
        -(D1 z (Sum.inl i) * D1 (Sum.inl i) z) =
        -(D1 z (Sum.inl i) * D1 (Sum.inl i) z * (P - 1)) := by ring
    rw [heq, show (3 : ℕ) = 2 + 1 from rfl]
    refine hasMinDeg_neg (hasMinDeg_mul (hasMinDeg_mul (hD1_min1 _ _) (hD1_min1 _ _)) ?_)
    exact hasMinDeg_prod_one_add_sub_one (Finset.univ.erase i)
      (fun q => D1 (Sum.inl q) (Sum.inl q)) (fun q _ => hD1_min1 _ _)
  have h_other_perm : ∀ π : Equiv.Perm (Fin r ⊕ Fin k),
      π ≠ 1 → (∀ i : Fin r, π ≠ Equiv.swap (Sum.inl i) z) →
      HasMinDeg 3 (C (Equiv.Perm.sign π : ℂ) * ∏ x, D (π x) x) := by
    intro π hne1 hnesw
    let bad : Finset (Fin r ⊕ Fin k) := Finset.univ.filter fun x => π x ≠ x ∨ x = z
    have hbad_min : HasMinDeg bad.card (∏ x ∈ bad, D (π x) x) :=
      hasMinDeg_prod_one bad (fun x => D (π x) x) fun x hx =>
        hD_coeff0_eq0 π x (Finset.mem_filter.mp hx).2
    have hprod_min : HasMinDeg bad.card (∏ x, D (π x) x) := by
      rw [← Finset.prod_mul_prod_compl bad]
      simpa using hasMinDeg_mul hbad_min (fun _ _ => Nat.zero_le _)
    have hcard_ge3 : 3 ≤ bad.card := by
      by_contra hlt
      have hle : bad.card ≤ 2 := by omega
      let M : Finset (Fin r ⊕ Fin k) := Finset.univ.filter fun x => π x ≠ x
      have hz_bad : z ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
      have hM_sub : M ⊆ bad := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hx).2⟩
      by_cases hzM : z ∈ M
      · have hπz_ne : π z ≠ z := (Finset.mem_filter.mp hzM).2
        have hπz_M : π z ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => hπz_ne (π.injective h)⟩
        have hsub : ({z, π z} : Finset _) ⊆ bad := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hz_bad
          · rw [Finset.mem_singleton] at hx; subst hx; exact hM_sub hπz_M
        have hc2 : ({z, π z} : Finset _).card = 2 := Finset.card_pair hπz_ne.symm
        have hbad_eq : bad = {z, π z} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [hc2]; exact hle)).symm
        have hM_eq : M = {z, π z} := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro x hx
            rw [← hbad_eq]
            exact hM_sub hx
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hzM
            · rw [Finset.mem_singleton] at hx; subst hx; exact hπz_M
        have hππz_M : π (π z) ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => hπz_ne (π.injective (π.injective h))⟩
        have hππz_eq : π (π z) = z := by
          rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hππz_M
          rcases hππz_M with h | h
          · exact h
          · exfalso; exact hπz_ne (π.injective h)
        cases hp : π z with
        | inr j => exact hπz_ne (hp.trans (hz_uniq j))
        | inl i =>
          apply hnesw i
          ext x
          by_cases hx1 : x = Sum.inl i
          · subst hx1; simp [← hp, hππz_eq]
          · by_cases hx2 : x = z
            · subst hx2; simp [hp]
            · have hx_notM : x ∉ M := by
                rw [hM_eq, Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | h)
                · exact hx2 rfl
                · exact hx1 (h.trans hp)
              simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx_notM
              rw [hx_notM, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      · have hbad_eq : bad = insert z M := by
          ext x
          simp only [bad, M, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hc_bad : bad.card = M.card + 1 := by
          rw [hbad_eq, Finset.card_insert_of_notMem hzM]
        have hM_le : M.card ≤ 1 := by omega
        apply hne1
        ext x
        simp only [Equiv.Perm.coe_one, id_eq]
        by_contra hx
        have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have hπxM : π x ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => hx (π.injective h)⟩
        have hle2 : ({x, π x} : Finset _).card ≤ M.card := by
          refine Finset.card_le_card fun y hy => ?_
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hxM
          · rw [Finset.mem_singleton] at hy; subst hy; exact hπxM
        rw [Finset.card_pair (Ne.symm hx)] at hle2
        omega
    have hconst0 : HasMinDeg (σ := σ_var) 0 (C (Equiv.Perm.sign π : ℂ)) :=
      fun _ _ => Nat.zero_le _
    simpa using hasMinDeg_mul hconst0 (hasMinDeg_mono hcard_ge3 hprod_min)
  have hD_approx : HasMinDeg 3 (D.det - mainPoly) := by
    rw [Matrix.det_apply']
    have hzsmul_eq : ∀ π : Equiv.Perm (Fin r ⊕ Fin k),
        (↑↑(Equiv.Perm.sign π) : MvPolynomial σ_var ℂ) * ∏ x, D (π x) x =
          (C (Equiv.Perm.sign π : ℂ) : MvPolynomial σ_var ℂ) * ∏ x, D (π x) x := by
      intro π
      rw [← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial σ_var ℂ)]
    simp_rw [hzsmul_eq]
    let swaps : Finset (Equiv.Perm (Fin r ⊕ Fin k)) :=
      Finset.univ.image (fun i : Fin r => Equiv.swap (Sum.inl i) z)
    have h1_not_swaps : (1 : Equiv.Perm (Fin r ⊕ Fin k)) ∉ swaps := by
      simp only [swaps, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      have hv := congr_arg (fun f : Equiv.Perm _ => f z) hi
      simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at hv
      exact Sum.inl_ne_inr hv
    let core : Finset (Equiv.Perm (Fin r ⊕ Fin k)) := insert 1 swaps
    rw [← Finset.sum_sdiff (Finset.subset_univ core)]
    have hcore_sum : ∑ π ∈ core, C (Equiv.Perm.sign π : ℂ) * ∏ x, D (π x) x =
        (C (Equiv.Perm.sign (1 : Equiv.Perm (Fin r ⊕ Fin k)) : ℂ) *
          ∏ x, D ((1 : Equiv.Perm (Fin r ⊕ Fin k)) x) x) +
        ∑ i : Fin r, (C (Equiv.Perm.sign (Equiv.swap (Sum.inl i) z) : ℂ) *
          ∏ x, D ((Equiv.swap (Sum.inl i) z) x) x) := by
      rw [Finset.sum_insert h1_not_swaps]
      congr 1
      refine Finset.sum_image fun i _ j _ hij => ?_
      have hv := congr_arg (fun f : Equiv.Perm _ => f z) hij
      simp only [Equiv.swap_apply_right] at hv
      exact Sum.inl.inj hv
    rw [hcore_sum]
    have hrearrange :
        (∑ π ∈ Finset.univ \ core, C (Equiv.Perm.sign π : ℂ) * ∏ x, D (π x) x) +
          (C (Equiv.Perm.sign (1 : Equiv.Perm (Fin r ⊕ Fin k)) : ℂ) *
            ∏ x, D ((1 : Equiv.Perm (Fin r ⊕ Fin k)) x) x +
          ∑ i : Fin r, C (Equiv.Perm.sign (Equiv.swap (Sum.inl i) z) : ℂ) *
            ∏ x, D ((Equiv.swap (Sum.inl i) z) x) x) - mainPoly =
        (∑ π ∈ Finset.univ \ core, C (Equiv.Perm.sign π : ℂ) * ∏ x, D (π x) x) +
          ((C (Equiv.Perm.sign (1 : Equiv.Perm (Fin r ⊕ Fin k)) : ℂ) *
            ∏ x, D ((1 : Equiv.Perm (Fin r ⊕ Fin k)) x) x) - (D1 z z + S_diag * D1 z z)) +
          ∑ i : Fin r, ((C (Equiv.Perm.sign (Equiv.swap (Sum.inl i) z) : ℂ) *
            ∏ x, D ((Equiv.swap (Sum.inl i) z) x) x) -
                (-(D1 z (Sum.inl i) * D1 (Sum.inl i) z))) := by
      simp only [mainPoly, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [hrearrange]
    refine hasMinDeg_add (hasMinDeg_add ?_ h_id_perm) ?_
    · refine hasMinDeg_sum _ _ fun π hπ => ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hπ
      apply h_other_perm π hπ.2.1
      intro i hi
      apply hπ.2.2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
    · exact hasMinDeg_sum Finset.univ _ fun i _ => h_swap_perm i
  let f_pair : Fin r ⊕ Unit → Bool → (σ_var → ℂ)
    | Sum.inl i, true => L z (Sum.inl i)
    | Sum.inl i, false => L (Sum.inl i) z
    | Sum.inr (), true => fun e => ∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e
    | Sum.inr (), false => L z z
  let Φ : (σ_var → ℂ) →ₗ[ℂ] (Fin r ⊕ Unit → Bool → ℂ) :=
    { toFun := fun v p b => ∑ e : σ_var, f_pair p b e * v e
      map_add' := fun v w => by
        ext p b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext p b
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcoeff2_eq : ∀ e1 e2 : σ_var, coeff2 D.det e1 e2 =
        ((∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e1) * L z z e2 +
          (∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e2) * L z z e1) -
        ∑ i : Fin r, (L z (Sum.inl i) e1 * L (Sum.inl i) z e2 +
          L z (Sum.inl i) e2 * L (Sum.inl i) z e1) := by
      intro e1 e2
      rw [coeff2_congr hD_approx e1 e2]
      simp only [mainPoly]
      have hc2_eq :
          coeff2 (D1 z z + S_diag * D1 z z - ∑ i : Fin r, D1 z (Sum.inl i) *
            D1 (Sum.inl i) z) e1 e2 =
          coeff2 (S_diag * D1 z z) e1 e2 -
              ∑ i : Fin r, coeff2 (D1 z (Sum.inl i) * D1 (Sum.inl i) z) e1 e2 := by
        have hlin : coeff2 (D1 z z) e1 e2 = 0 := coeff2_lin_zero _ e1 e2
        have hd_sub : ∀ a b : MvPolynomial σ_var ℂ,
            coeff2 (a - b) e1 e2 = coeff2 a e1 e2 - coeff2 b e1 e2 := by
          intro a b
          by_cases h : e1 = e2
          · simp only [coeff2, h, ↓reduceIte, coeff_sub_apply]; ring
          · simp only [coeff2, h, ↓reduceIte, coeff_sub_apply]
        have hd_add : ∀ a b : MvPolynomial σ_var ℂ,
            coeff2 (a + b) e1 e2 = coeff2 a e1 e2 + coeff2 b e1 e2 := by
          intro a b
          by_cases h : e1 = e2
          · simp only [coeff2, h, ↓reduceIte, coeff_add_apply]; ring
          · simp only [coeff2, h, ↓reduceIte, coeff_add_apply]
        have hd_sum : ∀ (t : Finset (Fin r)) (g : Fin r → MvPolynomial σ_var ℂ),
            coeff2 (∑ i ∈ t, g i) e1 e2 = ∑ i ∈ t, coeff2 (g i) e1 e2 := by
          intro t g
          induction t using Finset.induction_on with
          | empty => by_cases h : e1 = e2 <;> simp [coeff2, h]
          | insert a s ha ih => rw [Finset.sum_insert ha, hd_add, ih, Finset.sum_insert ha]
        rw [hd_sub, hd_add, hlin, zero_add, hd_sum]
      rw [hc2_eq]
      have hS_eq : S_diag = ∑ e : σ_var, C (∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e) * X e := by
        simp only [S_diag, D1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_mul, map_sum]
      rw [hS_eq, coeff2_lin_mul (fun e => ∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e) (L z z)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact coeff2_lin_mul (L z (Sum.inl i)) (L (Sum.inl i) z) e1 e2
    have hHess_v : ∀ e1 : σ_var, ∑ e2 : σ_var, mHess m e1 e2 * v e2 = 0 := by
      intro e1
      have h1 : ∑ e2 : σ_var, coeff2 D.det e1 e2 * v e2 = 0 := by
        simp_rw [hcoeff2_eq, sub_mul, Finset.sum_sub_distrib]
        have hz_f : ∀ p b, ∑ e2 : σ_var, f_pair p b e2 * v e2 = 0 := fun p b =>
          congr_fun (congr_fun hv p) b
        have h1_a := hz_f (Sum.inr ()) true
        have h1_b := hz_f (Sum.inr ()) false
        dsimp only [f_pair] at h1_a h1_b
        have hmain1 : ∑ e2 : σ_var, ((∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e1) * L z z e2 +
            (∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e2) * L z z e1) * v e2 = 0 := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [h1_b, mul_zero, zero_add]
          have hswap : ∑ e2 : σ_var, (∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e2) *
              (L z z e1 * v e2) =
              L z z e1 * ∑ e2 : σ_var, (∑ i : Fin r, L (Sum.inl i) (Sum.inl i) e2) * v e2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e2 _ => by ring
          rw [hswap, h1_a, mul_zero]
        have hmain2 : ∑ i : Fin r, ∑ e2 : σ_var,
            (L z (Sum.inl i) e1 * L (Sum.inl i) z e2 +
              L z (Sum.inl i) e2 * L (Sum.inl i) z e1) * v e2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hia := hz_f (Sum.inl i) true
          have hib := hz_f (Sum.inl i) false
          dsimp only [f_pair] at hia hib
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hib, mul_zero, zero_add]
          have hswap : ∑ e2 : σ_var, L z (Sum.inl i) e2 * (L (Sum.inl i) z e1 * v e2) =
              L (Sum.inl i) z e1 * ∑ e2 : σ_var, L z (Sum.inl i) e2 * v e2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e2 _ => by ring
          rw [hswap, hia, mul_zero]
        have hmain2_swap : ∑ e2 : σ_var, (∑ i : Fin r, (L z (Sum.inl i) e1 * L (Sum.inl i) z e2 +
            L z (Sum.inl i) e2 * L (Sum.inl i) z e1)) * v e2 = 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact hmain2
        rw [hmain1, hmain2_swap, sub_zero]
      have h2 : ∑ e2 : σ_var, coeff2 D.det e1 e2 * v e2 =
          (u * ((m - 3).factorial : ℂ)) * ∑ e2 : σ_var, mHess m e1 e2 * v e2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e2 _ => ?_
        rw [hD_det, coeff2_smul, coeff2_shiftPerm m hm]
        ring
      rw [h2, mul_eq_zero] at h1
      have hfact_ne : ((m - 3).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      exact h1.resolve_left (mul_ne_zero hu hfact_ne)
    exact mHess_mulVec_eq_zero m hm v hHess_v
  have hrank := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  have hdom : Module.finrank ℂ (σ_var → ℂ) = m ^ 2 := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    ring
  have hcod : Module.finrank ℂ (Fin r ⊕ Unit → Bool → ℂ) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_sum, hr_add1]
    ring
  rw [hdom, hcod] at hrank
  exact hrank

lemma m_ge_three_bound {m n : ℕ} (hm : 3 ≤ m) (hrep : DetRep m n) : m ^ 2 ≤ 2 * n := by
  classical
  have : NeZero m := ⟨by omega⟩
  rcases hrep with ⟨A, hA_deg, hA_det⟩
  let σ_var := Fin m × Fin m
  let shiftAlg : MvPolynomial σ_var ℂ →ₐ[ℂ] MvPolynomial σ_var ℂ :=
    MvPolynomial.aeval (fun e => C (testPoint m e) + X e)
  let B : Matrix (Fin n) (Fin n) (MvPolynomial σ_var ℂ) := A.map shiftAlg
  have hB_det : B.det = shiftPerm m := by
    have hmap : shiftAlg.mapMatrix A = B := rfl
    rw [← hmap, ← AlgHom.map_det, hA_det]
    rfl
  have hA_eq : ∀ i j, ∃ c0 : ℂ, ∃ c1 : σ_var → ℂ,
      A i j = C c0 + ∑ e : σ_var, C (c1 e) * X e := by
    intro i j
    exact ⟨(A i j).coeff 0, fun e => (A i j).coeff (Finsupp.single e 1),
      poly_deg_le_one_eq (A i j) (hA_deg i j)⟩
  have hB_form : ∀ i j, ∃ b0 : ℂ, ∃ b1 : σ_var → ℂ,
      B i j = C b0 + ∑ e : σ_var, C (b1 e) * X e := by
    intro i j
    obtain ⟨c0, c1, hAij⟩ := hA_eq i j
    refine ⟨c0 + ∑ e : σ_var, c1 e * testPoint m e, c1, ?_⟩
    have hc_alg : ∀ x : ℂ, shiftAlg (C x) = C x := fun x => MvPolynomial.aeval_C _ x
    have hx_alg : ∀ e : σ_var, shiftAlg (X e) = C (testPoint m e) + X e :=
      fun e => MvPolynomial.aeval_X _ e
    calc B i j = shiftAlg (A i j) := rfl
      _ = shiftAlg (C c0 + ∑ e : σ_var, C (c1 e) * X e) := by rw [hAij]
      _ = C c0 + ∑ e : σ_var, C (c1 e) * (C (testPoint m e) + X e) := by
        rw [map_add, hc_alg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, hc_alg, hx_alg]
      _ = C c0 + (∑ e : σ_var, C (c1 e * testPoint m e) + ∑ e : σ_var, C (c1 e) * X e) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (map_mul _ _ _).symm
      _ = C (c0 + ∑ e : σ_var, c1 e * testPoint m e) + ∑ e : σ_var, C (c1 e) * X e := by
        rw [← add_assoc, ← map_sum (MvPolynomial.C : ℂ →+* MvPolynomial σ_var ℂ),
          ← map_add (MvPolynomial.C : ℂ →+* MvPolynomial σ_var ℂ)]
  let B0 : Matrix (Fin n) (Fin n) ℂ := fun i j => (B i j).coeff 0
  obtain ⟨V, U, e_eq, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form B0
  let r : ℕ := B0.rank
  let k : ℕ := Fintype.card (Fin n) - r
  have hr_le : r ≤ n := by
    have h := B0.rank_le_card_width
    simpa [Fintype.card_fin] using h
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  let uV : ℂ := V.det
  let uU : ℂ := U.det
  have huV : uV ≠ 0 := (Matrix.isUnit_iff_isUnit_det V).mp hV |>.ne_zero
  have huU : uU ≠ 0 := (Matrix.isUnit_iff_isUnit_det U).mp hU |>.ne_zero
  have hu : uV * uU ≠ 0 := mul_ne_zero huV huU
  let Cr : ℂ →+* MvPolynomial σ_var ℂ := C
  let D : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) (MvPolynomial σ_var ℂ) :=
    ((V.map Cr) * B * (U.map Cr)).submatrix e_eq.symm e_eq.symm
  have hD_det : D.det = C (uV * uU) * shiftPerm m := by
    dsimp only [D]
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul]
    have hVc : (V.map Cr).det = C uV := by
      change (Cr.mapMatrix V).det = Cr V.det
      exact (Cr.map_det V).symm
    have hUc : (U.map Cr).det = C uU := by
      change (Cr.mapMatrix U).det = Cr U.det
      exact (Cr.map_det U).symm
    rw [hVc, hUc, hB_det, map_mul]
    ring
  have hD0_eq : ∀ p q, (D p q).coeff 0 =
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0 0 0) p q := by
    have hmap : D.map MvPolynomial.constantCoeff = (V * B0 * U).submatrix e_eq.symm e_eq.symm := by
      have hV_map : (V.map Cr).map MvPolynomial.constantCoeff = V := by
        ext i j; simp [Cr]
      have hU_map : (U.map Cr).map MvPolynomial.constantCoeff = U := by
        ext i j; simp [Cr]
      have hB_map : B.map MvPolynomial.constantCoeff = B0 := by
        ext i j; simp [B0, MvPolynomial.constantCoeff_eq]
      dsimp only [D]
      rw [← Matrix.submatrix_map]
      congr 1
      rw [Matrix.map_mul, Matrix.map_mul, hV_map, hB_map, hU_map]
    rw [hVU] at hmap
    intro p q
    rw [← MvPolynomial.constantCoeff_eq]
    have hme := congr_fun (congr_fun hmap p) q
    simpa [Matrix.map_apply, Matrix.submatrix_apply] using hme
  have hD_deg : ∀ p q, (D p q).totalDegree ≤ 1 := by
    have hB_tot : ∀ i j, (B i j).totalDegree ≤ 1 := by
      intro i j
      obtain ⟨b0, b1, hBij⟩ := hB_form i j
      rw [hBij]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine totalDegree_finset_sum_le Finset.univ _ 1 fun e _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hX : (X e : MvPolynomial σ_var ℂ).totalDegree = 1 := MvPolynomial.totalDegree_X e
      simp [hX]
    have hmul1 : ∀ i j, ((V.map Cr * B) i j).totalDegree ≤ 1 := by
      intro i j
      rw [Matrix.mul_apply]
      refine totalDegree_finset_sum_le Finset.univ _ 1 fun t _ => ?_
      simp only [Matrix.map_apply, Cr]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hB_tot t j)
    have hmul2 : ∀ i j, (((V.map Cr * B) * U.map Cr) i j).totalDegree ≤ 1 := by
      intro i j
      rw [Matrix.mul_apply]
      refine totalDegree_finset_sum_le Finset.univ _ 1 fun t _ => ?_
      simp only [Matrix.map_apply, Cr]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hmul1 i t)
    intro p q
    exact hmul2 (e_eq.symm p) (e_eq.symm q)
  exact m_ge_three_reduced m n r k hm (by simp [k, hcard_n]) hr_le D (uV * uU) hu hD_det
      hD_deg hD0_eq

end PermDetComplexityProof

theorem BR.solution : Boundless.Problems.Curated.PermanentDeterminantalComplexity.Lower := by
  intro m n hrep
  rcases Nat.lt_trichotomy m 3 with hm | hm | hm
  · interval_cases m
    · simp
    · rcases hrep with ⟨A, _, hdet⟩
      rcases n with _ | n'
      · have heval := congr_arg (MvPolynomial.eval (fun _ => (0 : ℂ))) hdet
        simp [Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm,
          Matrix.permanent, Matrix.det_isEmpty] at heval
      · omega
    · rcases hrep with ⟨A, hdeg, hdet⟩
      rcases Nat.lt_trichotomy n 2 with hn | hn | hn
      · interval_cases n
        · have heval := congr_arg (MvPolynomial.eval (fun _ => (0 : ℂ))) hdet
          simp [Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm,
            Matrix.permanent, Matrix.det_isEmpty] at heval
        · have hdeg1 :
            (Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm
              2).totalDegree ≤ 1 := by
            rw [← hdet, Matrix.det_fin_one]
            exact hdeg 0 0
          let s : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1
          have hcoeff :
              (Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm 2).coeff s = 1 := by
            simp only [Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm,
              Matrix.permanent, Matrix.of_apply]
            have hperm2 : ∑ σ : Equiv.Perm (Fin 2), ∏ j : Fin 2,
                (MvPolynomial.X (σ j, j) : MvPolynomial (Fin 2 × Fin 2) ℂ) =
                MvPolynomial.monomial (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) 1 +
                MvPolynomial.monomial (Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1) 1 := by
              have h_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
                  {1, Equiv.swap 0 1} := by decide
              rw [h_univ, Finset.sum_pair (by decide)]
              simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
                Equiv.swap_apply_right, PermDetComplexityProof.X_eq_monomial,
                MvPolynomial.monomial_mul_monomial, one_mul]
            have hne_s : Finsupp.single ((1 : Fin 2), (0 : Fin 2)) 1 +
                Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1 ≠ s := by
              intro h
              have hv := congr_arg (fun z : Fin 2 × Fin 2 →₀ ℕ => z (0, 0)) h
              simp [s] at hv
            rw [hperm2, PermDetComplexityProof.coeff_add_apply, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_monomial, ite_eq_left rfl,
              ite_eq_right hne_s, add_zero]
          have hmem : s ∈
              (Boundless.Problems.Curated.PermanentDeterminantalComplexity.perm 2).support :=
            MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
          have h2 : PermDetComplexityProof.weight s ≤ 1 :=
            le_trans (MvPolynomial.le_totalDegree hmem) hdeg1
          have hws : PermDetComplexityProof.weight s = 2 := by
            simp [s, PermDetComplexityProof.weight_add, PermDetComplexityProof.weight_single]
          omega
      · omega
      · omega
  · exact PermDetComplexityProof.m_ge_three_bound (by omega) hrep
  · exact PermDetComplexityProof.m_ge_three_bound (by omega) hrep
