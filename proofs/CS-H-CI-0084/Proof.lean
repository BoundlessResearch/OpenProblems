import Boundless.Problems.Curated.CS_H_CI_0084

open Boundless.Curated.CS_H_CI_0084
open Boundless.Curated.CS_H_CI_0084.RD Filter Topology

noncomputable section

namespace BR0084

lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

lemma sum_div' {X : Type} [Fintype X] (f : X → ℝ) (c : ℝ) :
    ∑ x, f x / c = (∑ x, f x) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma sq_div_self' (x : ℝ) : x ^ 2 / x = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · rw [sq, mul_div_assoc, div_self h, mul_one]

/-! ## Le Cam -/

lemma lecam {Y : Type} [Fintype Y] (P Q : Y → ℝ) (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (hPQ : ∀ y, P y = 0 → Q y = 0)
    (sP : ∑ y, P y = 1) (sQ : ∑ y, Q y = 1) (χ : ℝ) (hχ : ∑ y, Q y ^ 2 / P y ≤ 1 + χ)
    (g : Y → ℝ) (a b : ℝ) :
    (1 - (1 + χ) / 4) * ((a - b) ^ 2 / 2) ≤ Clip.err P g a + Clip.err Q g b := by
  have h1 : ∀ y, min (P y) (Q y) * ((a - b) ^ 2 / 2) ≤ P y * (g y - a) ^ 2 + Q y * (g y - b) ^ 2 := by
    intro y
    have m1 := min_le_left (P y) (Q y)
    have m2 := min_le_right (P y) (Q y)
    have m0 : 0 ≤ min (P y) (Q y) := le_min (hP y) (hQ y)
    have k : (a - b) ^ 2 / 2 ≤ (g y - a) ^ 2 + (g y - b) ^ 2 := by
      nlinarith [sq_nonneg (2 * g y - a - b)]
    nlinarith [mul_le_mul_of_nonneg_left k m0, mul_le_mul_of_nonneg_right m1 (sq_nonneg (g y - a)),
      mul_le_mul_of_nonneg_right m2 (sq_nonneg (g y - b))]
  have h2 : ∀ y, |P y - Q y| ≤ P y / 2 + (P y - Q y) ^ 2 / (2 * P y) := by
    intro y
    rcases eq_or_lt_of_le (hP y) with h0 | hp
    · rw [← h0, hPQ y h0.symm]; simp
    have e : P y / 2 + (P y - Q y) ^ 2 / (2 * P y) = (P y ^ 2 + (P y - Q y) ^ 2) / (2 * P y) := by
      field_simp
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (|P y - Q y| - P y), sq_abs (P y - Q y)]
  have h3 : ∑ y, (P y - Q y) ^ 2 / (2 * P y) = (∑ y, Q y ^ 2 / P y - 1) / 2 := by
    have e : ∀ y, (P y - Q y) ^ 2 / (2 * P y) = (P y - 2 * Q y + Q y ^ 2 / P y) / 2 := by
      intro y
      rcases eq_or_lt_of_le (hP y) with h0 | hp
      · rw [← h0, hPQ y h0.symm]; simp
      · have := hp.ne'; field_simp; ring
    simp only [e]
    rw [sum_div']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sP, sQ]
    ring
  have h4 : ∑ y, |P y - Q y| ≤ (1 + χ) / 2 := by
    calc ∑ y, |P y - Q y| ≤ ∑ y, (P y / 2 + (P y - Q y) ^ 2 / (2 * P y)) :=
          Finset.sum_le_sum fun y _ => h2 y
      _ = 1/2 + (∑ y, Q y ^ 2 / P y - 1) / 2 := by
          rw [Finset.sum_add_distrib, h3, sum_div', sP]
      _ ≤ (1 + χ) / 2 := by linarith
  have h5 : ∑ y, min (P y) (Q y) = 1 - (∑ y, |P y - Q y|) / 2 := by
    have e : ∀ y, min (P y) (Q y) = (P y + Q y - |P y - Q y|) / 2 := by
      intro y
      rcases le_total (P y) (Q y) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [e]
    rw [sum_div', Finset.sum_sub_distrib, Finset.sum_add_distrib, sP, sQ]
    ring
  unfold Clip.err
  rw [← Finset.sum_add_distrib]
  calc (1 - (1 + χ) / 4) * ((a - b) ^ 2 / 2) ≤ (∑ y, min (P y) (Q y)) * ((a - b) ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [h5]; linarith
    _ = ∑ y, min (P y) (Q y) * ((a - b) ^ 2 / 2) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum fun y _ => h1 y

/-! ## Products -/

lemma one_sub_sum_le_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj' := h j (Finset.mem_insert_self j s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (h i (Finset.mem_insert_of_mem hi)).1
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0:ℝ) ≤ 1 - a j), mul_nonneg hj'.1 hs]

lemma prod_le_two {n : ℕ} (a : Fin n → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hs : ∑ i, a i ≤ 1/2) :
    ∏ i, (1 + a i) ≤ 2 := by
  have k1 := one_sub_sum_le_prod Finset.univ a fun i _ => h i
  have k2 : (∏ i, (1 + a i)) * ∏ i, (1 - a i) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_one₀ (fun i _ => by nlinarith [h i]) (fun i _ => by nlinarith [h i])
  have k0 : 0 ≤ ∏ i, (1 + a i) := Finset.prod_nonneg fun i _ => by linarith [h i]
  nlinarith [mul_le_mul_of_nonneg_left k1 k0]

/-! ## The construction -/

def mY (θ h x : ℝ) : ℝ := if x < 0 then 1/2 else 1/2 + θ * (max (h - x) 0) ^ 2 / 4

def Kc (θ h d x : ℝ) (c : Cell) : ℝ :=
  (if c.1 then takeup d x else 1 - takeup d x) * (if c.2 then mY θ h x else 1 - mY θ h x)

lemma takeup_bd (d x : ℝ) (h0 : 0 < d) (h1 : d ≤ 1) : 0 ≤ takeup d x ∧ takeup d x ≤ 1 := by
  unfold takeup; split_ifs
  · norm_num
  · exact ⟨h0.le, h1⟩

lemma mY_bd (θ h x : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (_h0 : 0 < h) (h1 : h ≤ 1) :
    1/2 ≤ mY θ h x ∧ mY θ h x ≤ 3/4 := by
  unfold mY; split_ifs
  · norm_num
  · have m0 : 0 ≤ max (h - x) 0 := le_max_right _ _
    have hx : 0 ≤ x := by linarith
    have m1 : max (h - x) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have : (max (h - x) 0) ^ 2 ≤ 1 := by nlinarith
    constructor
    · have : 0 ≤ θ * (max (h - x) 0) ^ 2 / 4 := by positivity
      linarith
    · have : θ * (max (h - x) 0) ^ 2 ≤ 1 := by nlinarith
      linarith

lemma Kc_nn (θ h d x : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (d0 : 0 < d)
    (d1 : d ≤ 1) (c : Cell) : 0 ≤ Kc θ h d x c := by
  have a := takeup_bd d x d0 d1
  have b := mY_bd θ h x t0 t1 h0 h1
  unfold Kc
  apply mul_nonneg
  · split_ifs <;> linarith
  · split_ifs <;> linarith

lemma Kc_sum (θ h d x : ℝ) : ∑ c, Kc θ h d x c = 1 := by
  simp only [Kc, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

lemma meanY_Kc (θ h d : ℝ) : meanY (Kc θ h d) = mY θ h := by
  funext x
  simp only [meanY, Kc, ↓reduceIte, Bool.false_eq_true]
  ring

lemma meanD_Kc (θ h d : ℝ) : meanD (Kc θ h d) = takeup d := by
  funext x
  simp only [meanD, Kc, ↓reduceIte, Bool.false_eq_true]
  ring

lemma reg_const (m : ℝ → ℝ) (c : ℝ) (hm : ∀ x, 0 ≤ x → m x = c) : regularSide m :=
  ⟨fun _ => 0, fun x y hx hy => by
    rw [hm x hx, hm y hy, sub_self, zero_mul, sub_zero, abs_zero]; positivity⟩

lemma bump_core (h x y : ℝ) (_h0 : 0 ≤ h) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    0 ≤ (max (h - y) 0) ^ 2 - (max (h - x) 0) ^ 2 + 2 * max (h - x) 0 * (y - x) ∧
    (max (h - y) 0) ^ 2 - (max (h - x) 0) ^ 2 + 2 * max (h - x) 0 * (y - x) ≤ (y - x) ^ 2 := by
  rcases le_total x h with h1 | h1 <;> rcases le_total y h with h2 | h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    constructor <;> nlinarith [sq_nonneg (y - x)]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · nlinarith [sq_nonneg (y - h)]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    constructor
    · nlinarith
    · nlinarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> nlinarith [sq_nonneg (y - x)]

lemma bump_reg (θ h : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (h0 : 0 ≤ h) : regularSide (mY θ h) := by
  refine ⟨fun x => -(θ * max (h - x) 0 / 2), fun x y hx hy => ?_⟩
  have ex : mY θ h x = 1/2 + θ * (max (h - x) 0) ^ 2 / 4 := by
    unfold mY; rw [ite_neg' (not_lt.2 hx)]
  have ey : mY θ h y = 1/2 + θ * (max (h - y) 0) ^ 2 / 4 := by
    unfold mY; rw [ite_neg' (not_lt.2 hy)]
  rw [ex, ey]
  obtain ⟨k1, k2⟩ := bump_core h x y h0 hx hy
  have e : 1 / 2 + θ * max (h - y) 0 ^ 2 / 4 - (1 / 2 + θ * max (h - x) 0 ^ 2 / 4) -
      -(θ * max (h - x) 0 / 2) * (y - x) =
      θ / 4 * ((max (h - y) 0) ^ 2 - (max (h - x) 0) ^ 2 + 2 * max (h - x) 0 * (y - x)) := by ring
  rw [e, abs_of_nonneg (mul_nonneg (by linarith) k1)]
  nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0:ℝ) ≤ θ / 4),
    mul_le_mul_of_nonneg_right t1 (sq_nonneg (y - x))]

lemma piece_D (d : ℝ) : piece (takeup d) 0 d := by
  refine ⟨⟨?_, ?_⟩, reg_const _ d fun x hx => ?_, reg_const _ 0 fun x hx => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold takeup; rw [ite_pos' (Set.mem_Iio.1 hx)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold takeup; rw [ite_neg' (not_lt.2 (Set.mem_Ioi.1 hx).le)]
  · unfold takeup; rw [ite_neg' (not_lt.2 hx)]
  · rcases eq_or_lt_of_le hx with h | h
    · rw [ite_pos' h.symm]
    · rw [ite_neg' h.ne']
      unfold takeup; rw [ite_pos' (by linarith)]

lemma piece_Y (θ h : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (h0 : 0 ≤ h) :
    piece (mY θ h) (1/2) (1/2 + θ * h ^ 2 / 4) := by
  refine ⟨⟨?_, ?_⟩, bump_reg θ h t0 t1 h0, reg_const _ (1/2) fun x hx => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold mY; rw [ite_pos' (Set.mem_Iio.1 hx)]
  · have hc : Continuous fun x : ℝ => 1/2 + θ * (max (h - x) 0) ^ 2 / 4 :=
      continuous_const.add ((continuous_const.mul
        (((continuous_const.sub continuous_id).max continuous_const).pow 2)).div_const 4)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [sub_zero, max_eq_left h0] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold mY; rw [ite_neg' (not_lt.2 (Set.mem_Ioi.1 hx).le)]
  · rcases eq_or_lt_of_le hx with h | h
    · rw [ite_pos' h.symm]
    · rw [ite_neg' h.ne']
      unfold mY; rw [ite_pos' (by linarith)]

lemma admissible_Kc (θ h d : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (d0 : 0 < d)
    (d1 : d ≤ 1) : admissible (Kc θ h d) d (θ * h ^ 2 / 4 / d) := by
  refine ⟨fun x c => Kc_nn θ h d x t0 t1 h0 h1 d0 d1 c, fun x => Kc_sum θ h d x,
    1/2, 1/2 + θ * h ^ 2 / 4, 0, d, ?_, ?_, by ring, by ring⟩
  · rw [meanY_Kc]; exact piece_Y θ h t0 t1 h0.le
  · rw [meanD_Kc]; exact piece_D d

/-! ## Chi-square of the two designs -/

lemma unit_chi (h d x : ℝ) (_h0 : 0 < h) (_h1 : h ≤ 1) (_d0 : 0 < d) (_d1 : d ≤ 1) :
    ∑ c, Kc 1 h d x c ^ 2 / Kc 0 h d x c =
      1 + (if x < 0 then 0 else (max (h - x) 0) ^ 4 / 4) := by
  have e0 : mY 0 h x = 1/2 := by unfold mY; split_ifs <;> ring
  simp only [Kc, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, e0]
  have k : ∀ A B : ℝ, (A * B) ^ 2 / (A * (1/2)) = A ^ 2 / A * (2 * B ^ 2) := by
    intro A B
    rcases eq_or_ne A 0 with hA | hA
    · simp [hA]
    · field_simp
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, k, k, k, k, sq_div_self', sq_div_self']
  unfold mY
  split_ifs <;> ring

lemma chi_total {n : ℕ} (X : Fin n → ℝ) (h d : ℝ) (h0 : 0 < h) (h1 : h ≤ 1) (d0 : 0 < d)
    (d1 : d ≤ 1) (hloc : localCount X h * (h ^ 4 / 4) ≤ 1/2) :
    ∑ x, joint (fun i => Kc 1 h d (X i)) x ^ 2 / joint (fun i => Kc 0 h d (X i)) x ≤ 2 := by
  have e : ∀ x : Fin n → Cell, joint (fun i => Kc 1 h d (X i)) x ^ 2 /
      joint (fun i => Kc 0 h d (X i)) x = ∏ i, (Kc 1 h d (X i) (x i) ^ 2 / Kc 0 h d (X i) (x i)) := by
    intro x
    unfold joint
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp only [e]
  rw [← Fintype.prod_sum (fun i c => Kc 1 h d (X i) c ^ 2 / Kc 0 h d (X i) c)]
  simp only [unit_chi h d _ h0 h1 d0 d1]
  set a : Fin n → ℝ := fun i => if X i < 0 then 0 else (max (h - X i) 0) ^ 4 / 4 with ha
  have hb : ∀ i, 0 ≤ a i ∧ a i ≤ (if 0 ≤ X i ∧ X i < h then (1:ℝ) else 0) * (h ^ 4 / 4) := by
    intro i
    simp only [ha]
    split_ifs with c1 c2 c2
    · exact ⟨le_rfl, by linarith [c2.1]⟩
    · norm_num
    · have m0 : 0 ≤ max (h - X i) 0 := le_max_right _ _
      have m1 : max (h - X i) 0 ≤ h := max_le (by linarith [not_lt.1 c1]) h0.le
      constructor
      · positivity
      · have : (max (h - X i) 0) ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ m0 m1 4
        linarith
    · have : max (h - X i) 0 = 0 := by
        apply max_eq_right
        have c3 : h ≤ X i := by
          by_contra hc
          exact c2 ⟨not_lt.1 c1, not_le.1 hc⟩
        linarith
      rw [this]; norm_num
  have hsum : ∑ i, a i ≤ 1/2 := by
    calc ∑ i, a i ≤ ∑ i, (if 0 ≤ X i ∧ X i < h then (1:ℝ) else 0) * (h ^ 4 / 4) :=
          Finset.sum_le_sum fun i _ => (hb i).2
      _ = localCount X h * (h ^ 4 / 4) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 1/2 := hloc
  have hh4 : h ^ 4 / 4 ≤ 1 := by
    have : h ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
    linarith
  refine prod_le_two a (fun i => ⟨(hb i).1, (hb i).2.trans ?_⟩) hsum
  split_ifs
  · linarith
  · norm_num

lemma joint_sum {n : ℕ} (K : Fin n → Cell → ℝ) (hK : ∀ i, ∑ c, K i c = 1) :
    ∑ x, joint K x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (fun i c => K i c)]
  simp [hK]

theorem main {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hloc : localCount X ((n:ℝ)^(-1/5:ℝ)) ≤ 2 * n * (n:ℝ)^(-1/5:ℝ))
    (g : (Fin n → Cell) → ℝ) :
    ∃ K t, admissible K d t ∧ (∀ x, meanD K x = takeup d x) ∧ (n:ℝ)^(-4/5:ℝ)/128 ≤
      Clip.err (joint (fun i => K (X i))) g t := by
  set N : ℝ := (n : ℝ) with hN
  have hN1 : (1:ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hN0 : (0:ℝ) ≤ N := by linarith
  set h := N ^ (-1/5:ℝ) with hh
  have h0 : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  have h1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h4 : N ^ (-4/5:ℝ) = h ^ 4 := by
    rw [hh, show (-4/5:ℝ) = (-1/5) * ((4:ℕ):ℝ) by norm_num, Real.rpow_mul hN0, Real.rpow_natCast]
  have h5 : N * h ^ 5 = 1 := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  have hloc' : localCount X h * (h ^ 4 / 4) ≤ 1/2 := by
    have : localCount X h * (h ^ 4 / 4) ≤ 2 * N * h * (h ^ 4 / 4) :=
      mul_le_mul_of_nonneg_right hloc (by positivity)
    have e : 2 * N * h * (h ^ 4 / 4) = N * h ^ 5 / 2 := by ring
    rw [e, h5] at this
    linarith
  have hchi := chi_total X h d h0 h1 hd0 hd1 hloc'
  have hP : ∀ x, 0 ≤ joint (fun i => Kc 0 h d (X i)) x := fun x =>
    Finset.prod_nonneg fun i _ => Kc_nn 0 h d _ le_rfl zero_le_one h0 h1 hd0 hd1 _
  have hQ : ∀ x, 0 ≤ joint (fun i => Kc 1 h d (X i)) x := fun x =>
    Finset.prod_nonneg fun i _ => Kc_nn 1 h d _ zero_le_one le_rfl h0 h1 hd0 hd1 _
  have hPQ : ∀ x, joint (fun i => Kc 0 h d (X i)) x = 0 → joint (fun i => Kc 1 h d (X i)) x = 0 := by
    intro x hx
    unfold joint at hx ⊢
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 hx
    refine Finset.prod_eq_zero_iff.2 ⟨i, Finset.mem_univ _, ?_⟩
    have e0 : mY 0 h (X i) = 1/2 := by unfold mY; split_ifs <;> ring
    unfold Kc at hi ⊢
    dsimp only at hi ⊢
    rw [e0] at hi
    have hA : (if (x i).1 then takeup d (X i) else 1 - takeup d (X i)) = 0 := by
      rcases mul_eq_zero.1 hi with h' | h'
      · exact h'
      · exfalso; split_ifs at h' <;> norm_num at h'
    rw [hA, zero_mul]
  have key := lecam _ _ hP hQ hPQ (joint_sum _ fun i => Kc_sum 0 h d (X i))
    (joint_sum _ fun i => Kc_sum 1 h d (X i)) 1 (by linarith) g
    (0 * h ^ 2 / 4 / d) (1 * h ^ 2 / 4 / d)
  have hab : h ^ 4 / 16 ≤ (0 * h ^ 2 / 4 / d - 1 * h ^ 2 / 4 / d) ^ 2 := by
    have e : (0 * h ^ 2 / 4 / d - 1 * h ^ 2 / 4 / d) ^ 2 = h ^ 4 / 16 / d ^ 2 := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have : d ^ 2 ≤ 1 := pow_le_one₀ hd0.le hd1
    have : 0 ≤ h ^ 4 / 16 := by positivity
    nlinarith
  rw [h4]
  rcases le_total (Clip.err (joint fun i => Kc 0 h d (X i)) g (0 * h ^ 2 / 4 / d))
    (Clip.err (joint fun i => Kc 1 h d (X i)) g (1 * h ^ 2 / 4 / d)) with c | c
  · refine ⟨Kc 1 h d, 1 * h ^ 2 / 4 / d, admissible_Kc 1 h d zero_le_one le_rfl h0 h1 hd0 hd1,
      fun x => by rw [meanD_Kc], ?_⟩
    nlinarith
  · refine ⟨Kc 0 h d, 0 * h ^ 2 / 4 / d, admissible_Kc 0 h d le_rfl zero_le_one h0 h1 hd0 hd1,
      fun x => by rw [meanD_Kc], ?_⟩
    nlinarith

end BR0084

theorem BR.solution : Boundless.Curated.CS_H_CI_0084.OpenProblem := by
  intro n hn X d hd0 hd1 hloc g
  exact BR0084.main hn X d hd0 hd1 hloc g
