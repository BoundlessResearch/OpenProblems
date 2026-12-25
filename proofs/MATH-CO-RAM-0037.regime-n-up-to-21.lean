import Boundless.Problems.Curated.BookRamseyNearDiagonal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

open Boundless.Problems.Curated.BookRamseyNearDiagonal

private def popBelow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => popBelow k x + if x.testBit k then 1 else 0

private lemma card_filter_lt_eq_popBelow (x : ℕ) :
    ∀ k : ℕ, ((Finset.range k).filter (fun i => x.testBit i = true)).card = popBelow k x := by
  intro k
  induction k with
  | zero => simp [popBelow]
  | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert, popBelow]
      have hnot : k ∉ (Finset.range k).filter (fun i => x.testBit i = true) := by simp
      by_cases hb : x.testBit k = true
      · simp [hb, Finset.card_insert_of_notMem hnot, ih]
      · simp [hb, ih]

private lemma card_fin_filter_eq_popBelow (m x : ℕ) :
    (Finset.univ.filter (fun i : Fin m => x.testBit i.val = true)).card = popBelow m x := by
  have hbij :
      (Finset.univ.filter (fun i : Fin m => x.testBit i.val = true)).card =
        ((Finset.range m).filter (fun i => x.testBit i = true)).card := by
    refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [Finset.mem_filter, Finset.mem_range, a.isLt, ha]
    · intro a1 _ a2 _ heq
      exact Fin.ext heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  rw [hbij, card_filter_lt_eq_popBelow]

private def rotL (m x d : ℕ) : ℕ :=
  if d = 0 then x else ((x <<< d) ||| (x >>> (m - d))) &&& ((1 <<< m) - 1)

private lemma testBit_mask (m w : ℕ) :
    ((1 <<< m) - 1).testBit w = decide (w < m) := by
  have h1 : (1 <<< m) - 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]

private lemma testBit_rotL {m x d w : ℕ} (hx : x < 2 ^ m) (hd : d < m) (hw : w < m) :
    (rotL m x d).testBit w = x.testBit ((w + m - d) % m) := by
  unfold rotL
  by_cases hd0 : d = 0
  · subst hd0
    simp [Nat.mod_eq_of_lt hw]
  · simp only [hd0, ↓reduceIte, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_mask,
      decide_eq_true hw, Bool.and_true]
    by_cases hwd : d ≤ w
    · have hmod : (w + m - d) % m = w - d := by
        have h1 : w + m - d = (w - d) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hge : m ≤ m - d + w := by omega
      have hhi : x.testBit (m - d + w) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))
      simp [hwd, hmod, hhi]
    · have hmod : (w + m - d) % m = m - d + w := by
        have h1 : w + m - d = m - d + w := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hge : ¬ d ≤ w := hwd
      simp [hge, hmod]

private lemma testBit_xor_mask {m x w : ℕ} (hw : w < m) :
    (((1 <<< m) - 1) ^^^ x).testBit w = !(x.testBit w) := by
  rw [Nat.testBit_xor, testBit_mask, decide_eq_true hw, Bool.true_xor]

private lemma mask_xor_lt {m x : ℕ} (hx : x < 2 ^ m) :
    ((1 <<< m) - 1) ^^^ x < 2 ^ m := by
  have h1 : (1 <<< m) - 1 < 2 ^ m := by
    have hp : 0 < 2 ^ m := Nat.pow_pos (by omega)
    simp only [Nat.shiftLeft_eq, one_mul]
    omega
  exact Nat.xor_lt_two_pow h1 hx

private lemma maskNz_xor_lt {m x : ℕ} (hx : x < 2 ^ m) :
    (((1 <<< m) - 1) - 1) ^^^ x < 2 ^ m := by
  have h1 : ((1 <<< m) - 1) - 1 < 2 ^ m := by
    have hp : 0 < 2 ^ m := Nat.pow_pos (by omega)
    simp only [Nat.shiftLeft_eq, one_mul]
    omega
  exact Nat.xor_lt_two_pow h1 hx

private lemma two_le_pow_succ (k : ℕ) : 2 ≤ 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  rw [Nat.pow_succ]
  omega

private lemma testBit_mask_nz {m w : ℕ} (hm : 0 < m) :
    (((1 <<< m) - 1) - 1).testBit w = (decide (w ≠ 0) && decide (w < m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hsub : ((1 <<< (k + 1)) - 1) - 1 = (2 ^ k - 1) <<< 1 := by
    simp only [Nat.shiftLeft_eq, one_mul]
    rw [Nat.pow_succ]
    omega
  rw [hsub, Nat.testBit_shiftLeft]
  cases w with
  | zero => simp
  | succ j =>
      simp only [Nat.add_sub_cancel, Nat.testBit_two_pow_sub_one, ne_eq,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, decide_true,
        Bool.true_and]
      by_cases hjk : j < k
      · simp [hjk]
      · have h2 : ¬ j + 1 < k + 1 := by omega
        simp [hjk, h2]

private lemma testBit_xor_mask_nz {m x w : ℕ} (hm : 0 < m) (hx0 : x.testBit 0 = false)
    (hw : w < m) :
    ((((1 <<< m) - 1) - 1) ^^^ x).testBit w = (decide (w ≠ 0) && !(x.testBit w)) := by
  rw [Nat.testBit_xor, testBit_mask_nz hm, decide_eq_true hw, Bool.and_true]
  by_cases hw0 : w = 0
  · subst hw0; simp [hx0]
  · simp [hw0]

private lemma div_lt_two {m a : ℕ} (hm : 0 < m) (ha : a < 2 * m) : a / m < 2 :=
  (Nat.div_lt_iff_lt_mul hm).mpr (by omega)

private lemma div_eq_zero_or_one {m a : ℕ} (hm : 0 < m) (ha : a < 2 * m) :
    a / m = 0 ∨ a / m = 1 := by
  have h := div_lt_two hm ha
  generalize a / m = q at h
  omega

private lemma mul_add_lt_two_mul {m b x : ℕ} (hb : b < 2) (hx : x < m) :
    b * m + x < 2 * m := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega

private lemma card_fin2m_split {m : ℕ} (P : Fin (2 * m) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun x : Fin m => P ⟨x.val, by omega⟩)).card +
      (Finset.univ.filter (fun x : Fin m => P ⟨m + x.val, by omega⟩)).card := by
  have hpart :
      (Finset.univ.filter P) =
        (Finset.univ.filter (fun w : Fin (2 * m) => P w ∧ w.val < m)) ∪
        (Finset.univ.filter (fun w : Fin (2 * m) => P w ∧ m ≤ w.val)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hw
      by_cases h : w.val < m
      · left; exact ⟨hw, h⟩
      · right; exact ⟨hw, by omega⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint
      (Finset.univ.filter (fun w : Fin (2 * m) => P w ∧ w.val < m))
      (Finset.univ.filter (fun w : Fin (2 * m) => P w ∧ m ≤ w.val)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun w hw => ⟨w.val, (Finset.mem_filter.mp hw).2.2⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
    · intro w1 _ w2 _ heq
      have hv : w1.val = w2.val := congrArg (fun z : Fin m => z.val) heq
      exact Fin.ext hv
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨x.val, by omega⟩, by simp [hx, x.isLt], Fin.ext rfl⟩
  · refine Finset.card_bij (fun w hw => ⟨w.val - m, by have := w.isLt; omega⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have heq : m + (w.val - m) = w.val := by omega
      simpa [heq] using hw.1
    · intro w1 hw1 w2 hw2 heq
      have h1 := (Finset.mem_filter.mp hw1).2.2
      have h2 := (Finset.mem_filter.mp hw2).2.2
      have hv : w1.val - m = w2.val - m := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨m + x.val, by omega⟩, by simp [hx], ?_⟩
      ext
      simp

private lemma all_range_true {n : ℕ} {f : ℕ → Bool}
    (h : (List.range n).all f = true) : ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

private lemma mod_neg_diff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (m - (b + m - a) % m) % m = (a + m - b) % m := by
  by_cases h : a ≤ b
  · have h1 : (b + m - a) % m = b - a := by
      have : b + m - a = (b - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases heq : a = b
    · subst heq; simp
    · have h2 : (m - (b - a)) % m = m - (b - a) := Nat.mod_eq_of_lt (by omega)
      have h3 : (a + m - b) % m = a + m - b := Nat.mod_eq_of_lt (by omega)
      rw [h2, h3]; omega
  · have h1 : (b + m - a) % m = b + m - a := Nat.mod_eq_of_lt (by omega)
    have h2 : (a + m - b) % m = a - b := by
      have : a + m - b = (a - b) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    have h3 : m - (b + m - a) = a - b := by omega
    rw [h3, Nat.mod_eq_of_lt (by omega)]

private lemma mod_shift_diff {m a b s : ℕ} (ha : a < m) (hb : b < m) (hs : s < m) :
    ((b + m - s) % m + m - (a + m - s) % m) % m = (b + m - a) % m := by
  by_cases has : s ≤ a <;> by_cases hbs : s ≤ b
  · have ham : (a + m - s) % m = a - s := by
      have : a + m - s = (a - s) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hbm : (b + m - s) % m = b - s := by
      have : b + m - s = (b - s) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ham, hbm]
    have : b - s + m - (a - s) = b + m - a := by omega
    rw [this]
  · have ham : (a + m - s) % m = a - s := by
      have : a + m - s = (a - s) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hbm : (b + m - s) % m = b + m - s := Nat.mod_eq_of_lt (by omega)
    rw [ham, hbm]
    have : b + m - s + m - (a - s) = (b + m - a) + m := by omega
    rw [this, Nat.add_mod_right]
  · have ham : (a + m - s) % m = a + m - s := Nat.mod_eq_of_lt (by omega)
    have hbm : (b + m - s) % m = b - s := by
      have : b + m - s = (b - s) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [ham, hbm]
    have hba : b + m - a = (b - a) + m := by omega
    have h1' : b - s + m - (a + m - s) = b - a := by omega
    rw [h1', hba, Nat.add_mod_right]
  · have ham : (a + m - s) % m = a + m - s := Nat.mod_eq_of_lt (by omega)
    have hbm : (b + m - s) % m = b + m - s := Nat.mod_eq_of_lt (by omega)
    rw [ham, hbm]
    have : b + m - s + m - (a + m - s) = b + m - a := by omega
    rw [this]

private def adj2B (m A B C : ℕ) (u v : Fin (2 * m)) : Bool :=
  if u.val / m = 0 ∧ v.val / m = 0 then A.testBit ((v.val % m + m - u.val % m) % m)
  else if u.val / m = 1 ∧ v.val / m = 1 then B.testBit ((v.val % m + m - u.val % m) % m)
  else if u.val / m = 0 ∧ v.val / m = 1 then C.testBit ((v.val % m + m - u.val % m) % m)
  else C.testBit ((u.val % m + m - v.val % m) % m)

private def checkMaskSym (m X : ℕ) : Bool :=
  decide (X < 2 ^ m) && !(X.testBit 0) &&
  (List.range m).all (fun d => X.testBit d == X.testBit ((m - d) % m))

private def checkRev (m C Cm : ℕ) : Bool :=
  decide (C < 2 ^ m) && decide (Cm < 2 ^ m) &&
  (List.range m).all (fun d => Cm.testBit d == C.testBit ((m - d) % m))

private def check2B_00 (n A C : ℕ) : Bool :=
  let m := 2 * n - 1
  let mask := (1 <<< m) - 1
  let Ac := (mask - 1) ^^^ A
  let Cc := mask ^^^ C
  (List.range m).all (fun d =>
    d == 0 ||
    if A.testBit d then
      decide (popBelow m (A &&& rotL m A d) + popBelow m (C &&& rotL m C d) < n - 1)
    else
      decide (popBelow m (Ac &&& rotL m Ac d) + popBelow m (Cc &&& rotL m Cc d) < n))

private def check2B_11 (n B Cm : ℕ) : Bool :=
  let m := 2 * n - 1
  let mask := (1 <<< m) - 1
  let Bc := (mask - 1) ^^^ B
  let Cmc := mask ^^^ Cm
  (List.range m).all (fun d =>
    d == 0 ||
    if B.testBit d then
      decide (popBelow m (Cm &&& rotL m Cm d) + popBelow m (B &&& rotL m B d) < n - 1)
    else
      decide (popBelow m (Cmc &&& rotL m Cmc d) + popBelow m (Bc &&& rotL m Bc d) < n))

private def check2B_01 (n A B C Cm : ℕ) : Bool :=
  let m := 2 * n - 1
  let mask := (1 <<< m) - 1
  let Ac := (mask - 1) ^^^ A
  let Bc := (mask - 1) ^^^ B
  let Cc := mask ^^^ C
  let Cmc := mask ^^^ Cm
  (List.range m).all (fun d =>
    if C.testBit d then
      decide (popBelow m (A &&& rotL m Cm d) + popBelow m (C &&& rotL m B d) < n - 1)
    else
      decide (popBelow m (Ac &&& rotL m Cmc d) + popBelow m (Cc &&& rotL m Bc d) < n))

private def shiftV (m s : ℕ) (w : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(w.val / m) * m + (w.val % m + m - s) % m,
    mul_add_lt_two_mul
      (div_lt_two (by have := w.isLt; omega) w.isLt)
      (Nat.mod_lt _ (by have := w.isLt; omega))⟩

private lemma shiftV_div_mod {m s : ℕ} (hm : 0 < m) (w : Fin (2 * m)) :
    (shiftV m s w).val / m = w.val / m ∧
    (shiftV m s w).val % m = (w.val % m + m - s) % m := by
  have hmod : (w.val % m + m - s) % m < m := Nat.mod_lt _ hm
  unfold shiftV
  dsimp only
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hmod, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]

private lemma shiftV_inj {m s : ℕ} (hm : 0 < m) (hs : s < m) :
    Function.Injective (shiftV m s) := by
  intro u v huv
  have hdv := congrArg (fun x : Fin (2 * m) => x.val / m) huv
  have hmv := congrArg (fun x : Fin (2 * m) => x.val % m) huv
  rw [(shiftV_div_mod hm u).1, (shiftV_div_mod hm v).1] at hdv
  rw [(shiftV_div_mod hm u).2, (shiftV_div_mod hm v).2] at hmv
  have hu : u.val % m < m := Nat.mod_lt _ hm
  have hv : v.val % m < m := Nat.mod_lt _ hm
  have hmod_eq : u.val % m = v.val % m := by
    by_cases h1 : s ≤ u.val % m <;> by_cases h2 : s ≤ v.val % m
    · have e1 : (u.val % m + m - s) % m = u.val % m - s := by
        have : u.val % m + m - s = (u.val % m - s) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (v.val % m + m - s) % m = v.val % m - s := by
        have : v.val % m + m - s = (v.val % m - s) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (u.val % m + m - s) % m = u.val % m - s := by
        have : u.val % m + m - s = (u.val % m - s) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have e2 : (v.val % m + m - s) % m = v.val % m + m - s := Nat.mod_eq_of_lt (by omega)
      omega
    · have e1 : (u.val % m + m - s) % m = u.val % m + m - s := Nat.mod_eq_of_lt (by omega)
      have e2 : (v.val % m + m - s) % m = v.val % m - s := by
        have : v.val % m + m - s = (v.val % m - s) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (u.val % m + m - s) % m = u.val % m + m - s := Nat.mod_eq_of_lt (by omega)
      have e2 : (v.val % m + m - s) % m = v.val % m + m - s := Nat.mod_eq_of_lt (by omega)
      omega
  apply Fin.ext
  have eu := Nat.div_add_mod u.val m
  have ev := Nat.div_add_mod v.val m
  rw [hdv, hmod_eq] at eu
  omega

private lemma adj2B_shiftV {m A B C s : ℕ} (hm : 0 < m) (hs : s < m) (u v : Fin (2 * m)) :
    adj2B m A B C (shiftV m s u) (shiftV m s v) = adj2B m A B C u v := by
  unfold adj2B
  rw [(shiftV_div_mod hm u).1, (shiftV_div_mod hm u).2,
      (shiftV_div_mod hm v).1, (shiftV_div_mod hm v).2]
  have hu : u.val % m < m := Nat.mod_lt _ hm
  have hv : v.val % m < m := Nat.mod_lt _ hm
  rw [mod_shift_diff hu hv hs, mod_shift_diff hv hu hs]

private lemma adj2B_symm_of {m A B C : ℕ} (hm : 0 < m)
    (hA : checkMaskSym m A = true) (hB : checkMaskSym m B = true)
    (u v : Fin (2 * m)) : adj2B m A B C u v = adj2B m A B C v u := by
  have hAs := all_range_true (Bool.and_eq_true _ _ |>.mp hA).2
  have hBs := all_range_true (Bool.and_eq_true _ _ |>.mp hB).2
  have hu : u.val % m < m := Nat.mod_lt _ hm
  have hv : v.val % m < m := Nat.mod_lt _ hm
  have hdu := div_eq_zero_or_one hm u.isLt
  have hdv := div_eq_zero_or_one hm v.isLt
  unfold adj2B
  have h1 : (u.val % m + m - v.val % m) % m = (m - (v.val % m + m - u.val % m) % m) % m :=
    (mod_neg_diff hu hv).symm
  rcases hdu with bu0 | bu1 <;> rcases hdv with bv0 | bv1
  · simp only [bu0, bv0, and_self, ↓reduceIte]
    rw [h1]
    exact beq_iff_eq.mp (hAs _ (Nat.mod_lt _ hm))
  · simp [bu0, bv1]
  · simp [bv0, bu1]
  · simp only [bu1, bv1, and_self, ↓reduceIte, one_ne_zero]
    rw [h1]
    exact beq_iff_eq.mp (hBs _ (Nat.mod_lt _ hm))

private lemma adj2B_loopless_of {m A B C : ℕ} (hm : 0 < m)
    (hA : checkMaskSym m A = true) (hB : checkMaskSym m B = true)
    (u : Fin (2 * m)) : adj2B m A B C u u = false := by
  have hA0 : A.testBit 0 = false := by
    have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hA).1).2
    simpa using this
  have hB0 : B.testBit 0 = false := by
    have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hB).1).2
    simpa using this
  have hu : u.val % m < m := Nat.mod_lt _ hm
  have hdu := div_eq_zero_or_one hm u.isLt
  have hmod0 : (u.val % m + m - u.val % m) % m = 0 := by
    have : u.val % m + m - u.val % m = m := by omega
    rw [this, Nat.mod_self]
  unfold adj2B
  rw [hmod0]
  rcases hdu with bu0 | bu1
  · simp [bu0, hA0]
  · simp [bu1, hB0]

private def graph2B {m : ℕ} (hm : 0 < m) (A B C : ℕ)
    (hA : checkMaskSym m A = true) (hB : checkMaskSym m B = true) :
    SimpleGraph (Fin (2 * m)) where
  Adj u v := adj2B m A B C u v = true
  symm := ⟨fun u v h => by rwa [adj2B_symm_of hm hA hB]⟩
  loopless := ⟨fun u h => by
    rw [adj2B_loopless_of hm hA hB] at h
    exact Bool.false_ne_true h⟩

private lemma card_le_of_filter_eq {α : Type} [Fintype α] {S : Finset α}
    {P : α → Prop} [DecidablePred P] (hsub : ∀ w ∈ S, P w) {k : ℕ}
    (hcard : (Finset.univ.filter P).card < k) : S.card ≠ k := by
  have hle : S.card ≤ (Finset.univ.filter P).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsub w hw⟩
  omega

private lemma block0_div_mod {m : ℕ} (x : Fin m) :
    (⟨x.val, by omega⟩ : Fin (2 * m)).val / m = 0 ∧
    (⟨x.val, by omega⟩ : Fin (2 * m)).val % m = x.val :=
  ⟨Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt⟩

private lemma block1_div_mod {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (⟨m + x.val, by omega⟩ : Fin (2 * m)).val / m = 1 ∧
    (⟨m + x.val, by omega⟩ : Fin (2 * m)).val % m = x.val := by
  dsimp only
  constructor
  · have h1 : m + x.val = x.val + m * 1 := by omega
    rw [h1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.isLt]
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]

private lemma ne_zero_iff_mod_diff {m x d : ℕ} (hx : x < m) (hd : d < m) :
    ((x + m - d) % m ≠ 0) ↔ (x ≠ d) := by
  constructor
  · intro h hxd; subst hxd
    have : (x + m - x) % m = 0 := by
      have : x + m - x = m := by omega
      rw [this, Nat.mod_self]
    exact h this
  · intro hxd h0
    by_cases hle : d ≤ x
    · have : (x + m - d) % m = x - d := by
        have : x + m - d = (x - d) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
      omega

private lemma lowerWitness_of_2B (n A B C Cm : ℕ) (hn : 2 ≤ n)
    (hA : checkMaskSym (2 * n - 1) A = true)
    (hB : checkMaskSym (2 * n - 1) B = true)
    (hRev : checkRev (2 * n - 1) C Cm = true)
    (h00 : check2B_00 n A C = true)
    (h11 : check2B_11 n B Cm = true)
    (h01 : check2B_01 n A B C Cm = true) :
    LowerWitness n := by
  set m := 2 * n - 1 with hm_def
  have hm : 0 < m := by omega
  have h4n : 4 * n - 2 = 2 * m := by omega
  rw [LowerWitness, h4n]
  let G := graph2B hm A B C hA hB
  have hAlt : A < 2 ^ m :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hA).1).1
  have hBlt : B < 2 ^ m :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hB).1).1
  have hClt : C < 2 ^ m :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hRev).1).1
  have hCmlt : Cm < 2 ^ m :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hRev).1).2
  have hA0 : A.testBit 0 = false := by
    simpa using (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hA).1).2
  have hB0 : B.testBit 0 = false := by
    simpa using (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hB).1).2
  have hCmeq : ∀ d, d < m → Cm.testBit d = C.testBit ((m - d) % m) := fun d hd =>
    beq_iff_eq.mp (all_range_true (Bool.and_eq_true _ _ |>.mp hRev).2 d hd)
  refine ⟨G, ?_, ?_⟩
  · -- Prove ¬ HasBook G (n - 1)
    intro ⟨u, v, huv, S, hScard, hS⟩
    have hcanon : ∀ (bu bv d : ℕ) (hd : d < m)
        (hbu : bu < 2) (hbv : bv < 2)
        (hne_blk : ¬ (bu = 1 ∧ bv = 0))
        (hadj : adj2B m A B C ⟨bu * m, mul_add_lt_two_mul hbu hm⟩
          ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩ = true)
        (T : Finset (Fin (2 * m)))
        (hTcard : T.card = n - 1)
        (hT : ∀ w ∈ T,
          adj2B m A B C ⟨bu * m, mul_add_lt_two_mul hbu hm⟩ w = true ∧
          adj2B m A B C ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩ w = true), False := by
      intro bu bv d hd hbu hbv hne_blk hadj T hTcard hT
      let u0 : Fin (2 * m) := ⟨bu * m, mul_add_lt_two_mul hbu hm⟩
      let v0 : Fin (2 * m) := ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩
      have hcard_lt : (Finset.univ.filter (fun w : Fin (2 * m) =>
          adj2B m A B C u0 w = true ∧ adj2B m A B C v0 w = true)).card < n - 1 := by
        rw [card_fin2m_split]
        rcases (show bu = 0 ∨ bu = 1 by omega) with rfl | rfl <;>
        rcases (show bv = 0 ∨ bv = 1 by omega) with rfl | rfl
        · -- Case (0, 0)
          have hd0 : d ≠ 0 := by
            intro h0; subst h0
            have := adj2B_loopless_of (C := C) hm hA hB u0
            simp only [u0, zero_mul, Nat.add_zero] at hadj this
            rw [this] at hadj; exact Bool.false_ne_true hadj
          have hAd : A.testBit d = true := by
            simpa [adj2B, u0, v0, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd,
              Nat.add_mod_right] using hadj
          have hc00 := all_range_true h00 d (by omega)
          have hd0b : (d == 0) = false := beq_false_of_ne hd0
          simp only [← hm_def, hd0b, Bool.false_or, hAd, ↓reduceIte] at hc00
          have hlt := of_decide_eq_true hc00
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨x.val, by omega⟩ = true)).card =
              popBelow m (A &&& rotL m A d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hAlt hd x.isLt]
            have h0x := block0_div_mod x
            have h0d := block0_div_mod ⟨d, hd⟩
            simp [adj2B, u0, v0, h0x.1, h0x.2, h0d.1, h0d.2, Nat.add_mod_right]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨m + x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨m + x.val, by omega⟩ = true)).card =
              popBelow m (C &&& rotL m C d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hClt hd x.isLt]
            have h1x := block1_div_mod hm x
            have h0d := block0_div_mod ⟨d, hd⟩
            simp [adj2B, u0, v0, h1x.1, h1x.2, h0d.1, h0d.2, Nat.add_mod_right,
              Nat.mod_eq_of_lt x.isLt]
          omega
        · -- Case (0, 1)
          have hCd : C.testBit d = true := by
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simpa [adj2B, u0, v0, h1d.1, h1d.2, Nat.add_mod_right, Nat.mod_eq_of_lt hd] using hadj
          have hc01 := all_range_true h01 d (by omega)
          simp only [← hm_def, hCd, ↓reduceIte] at hc01
          have hlt := of_decide_eq_true hc01
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨x.val, by omega⟩ = true)).card =
              popBelow m (A &&& rotL m Cm d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hCmlt hd x.isLt]
            have h0x := block0_div_mod x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            have hcm : Cm.testBit ((x.val + m - d) % m) = C.testBit ((d + m - x.val) % m) := by
              rw [hCmeq _ (Nat.mod_lt _ hm), mod_neg_diff hd x.isLt]
            simp [adj2B, u0, v0, h0x.1, h0x.2, h1d.1, h1d.2, Nat.add_mod_right, hcm]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨m + x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨m + x.val, by omega⟩ = true)).card =
              popBelow m (C &&& rotL m B d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hBlt hd x.isLt]
            have h1x := block1_div_mod hm x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simp [adj2B, u0, v0, h1x.1, h1x.2, h1d.1, h1d.2, Nat.add_mod_right,
              Nat.mod_eq_of_lt x.isLt]
          omega
        · exfalso; exact hne_blk ⟨rfl, rfl⟩
        · -- Case (1, 1)
          have hd0 : d ≠ 0 := by
            intro h0; subst h0
            have := adj2B_loopless_of (C := C) hm hA hB u0
            simp only [u0, one_mul, Nat.add_zero] at hadj this
            rw [this] at hadj; exact Bool.false_ne_true hadj
          have hBd : B.testBit d = true := by
            have h10 := block1_div_mod hm ⟨0, hm⟩
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simpa [adj2B, u0, v0, Nat.div_self hm, h1d.1, h1d.2, Nat.add_mod_right,
              Nat.mod_eq_of_lt hd] using hadj
          have hc11 := all_range_true h11 d (by omega)
          have hd0b : (d == 0) = false := beq_false_of_ne hd0
          simp only [← hm_def, hd0b, Bool.false_or, hBd, ↓reduceIte] at hc11
          have hlt := of_decide_eq_true hc11
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨x.val, by omega⟩ = true)).card =
              popBelow m (Cm &&& rotL m Cm d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hCmlt hd x.isLt]
            have h0x := block0_div_mod x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            have hcm1 : Cm.testBit x.val = C.testBit ((0 + m - x.val) % m) := by
              rw [hCmeq _ x.isLt, Nat.zero_add]
            have hcm2 : Cm.testBit ((x.val + m - d) % m) = C.testBit ((d + m - x.val) % m) := by
              rw [hCmeq _ (Nat.mod_lt _ hm), mod_neg_diff hd x.isLt]
            simp [adj2B, u0, v0, h0x.1, h0x.2, Nat.div_self hm, h1d.1, h1d.2, hcm1, hcm2]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              adj2B m A B C u0 ⟨m + x.val, by omega⟩ = true ∧
              adj2B m A B C v0 ⟨m + x.val, by omega⟩ = true)).card =
              popBelow m (B &&& rotL m B d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hBlt hd x.isLt]
            have h1x := block1_div_mod hm x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simp [adj2B, u0, v0, h1x.1, h1x.2, Nat.div_self hm, h1d.1, h1d.2,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          omega
      exact card_le_of_filter_eq hT hcard_lt hTcard
    have hreduce : ∀ (a b : Fin (2 * m)),
        ¬ (a.val / m = 1 ∧ b.val / m = 0) →
        adj2B m A B C a b = true →
        (∀ w ∈ S, adj2B m A B C a w = true ∧ adj2B m A B C b w = true) → False := by
      intro a b hnb hab hSab
      let s := a.val % m
      have hs : s < m := Nat.mod_lt _ hm
      let d := (b.val % m + m - s) % m
      have hd : d < m := Nat.mod_lt _ hm
      have hba : a.val / m < 2 := div_lt_two hm a.isLt
      have hbb : b.val / m < 2 := div_lt_two hm b.isLt
      have ha_eq : shiftV m s a = ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ := by
        apply Fin.ext
        unfold shiftV; dsimp only
        have : (a.val % m + m - a.val % m) % m = 0 := by
          have : a.val % m + m - a.val % m = m := by omega
          rw [this, Nat.mod_self]
        rw [this, Nat.add_zero]
      have hb_eq : shiftV m s b = ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ := by
        apply Fin.ext; rfl
      have hTcard : (S.image (shiftV m s)).card = n - 1 := by
        rw [Finset.card_image_of_injective S (shiftV_inj hm hs), hScard]
      have hadj' : adj2B m A B C ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩
          ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ = true := by
        rw [← ha_eq, ← hb_eq, adj2B_shiftV hm hs]
        exact hab
      have hT : ∀ w ∈ S.image (shiftV m s),
          adj2B m A B C ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ w = true ∧
          adj2B m A B C ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ w = true := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w0, hw0, rfl⟩
        rw [← ha_eq, ← hb_eq, adj2B_shiftV hm hs, adj2B_shiftV hm hs]
        exact hSab w0 hw0
      exact hcanon (a.val / m) (b.val / m) d hd hba hbb hnb hadj'
        (S.image (shiftV m s)) hTcard hT
    by_cases h10 : u.val / m = 1 ∧ v.val / m = 0
    · exact hreduce v u (by omega) (by rw [adj2B_symm_of hm hA hB]; exact huv)
        (fun w hw => ⟨(hS w hw).2, (hS w hw).1⟩)
    · exact hreduce u v h10 huv hS
  · -- Prove ¬ HasBook Gᶜ n
    let mask := (1 <<< m) - 1
    let Ac := (mask - 1) ^^^ A
    let Bc := (mask - 1) ^^^ B
    let Cc := mask ^^^ C
    let Cmc := mask ^^^ Cm
    have hAclt : Ac < 2 ^ m := maskNz_xor_lt hAlt
    have hBclt : Bc < 2 ^ m := maskNz_xor_lt hBlt
    have hCclt : Cc < 2 ^ m := mask_xor_lt hClt
    have hCmclt : Cmc < 2 ^ m := mask_xor_lt hCmlt
    intro ⟨u, v, huv, S, hScard, hS⟩
    have hcanon : ∀ (bu bv d : ℕ) (hd : d < m)
        (hbu : bu < 2) (hbv : bv < 2)
        (hne_blk : ¬ (bu = 1 ∧ bv = 0))
        (hne_uv : (⟨bu * m, mul_add_lt_two_mul hbu hm⟩ : Fin (2 * m)) ≠
          ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩)
        (hnadj : adj2B m A B C ⟨bu * m, mul_add_lt_two_mul hbu hm⟩
          ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩ = false)
        (T : Finset (Fin (2 * m)))
        (hTcard : T.card = n)
        (hT : ∀ w ∈ T,
          (w ≠ ⟨bu * m, mul_add_lt_two_mul hbu hm⟩ ∧
            adj2B m A B C ⟨bu * m, mul_add_lt_two_mul hbu hm⟩ w = false) ∧
          (w ≠ ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩ ∧
            adj2B m A B C ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩ w = false)), False := by
      intro bu bv d hd hbu hbv hne_blk hne_uv hnadj T hTcard hT
      let u0 : Fin (2 * m) := ⟨bu * m, mul_add_lt_two_mul hbu hm⟩
      let v0 : Fin (2 * m) := ⟨bv * m + d, mul_add_lt_two_mul hbv hd⟩
      have hcard_lt : (Finset.univ.filter (fun w : Fin (2 * m) =>
          (w ≠ u0 ∧ adj2B m A B C u0 w = false) ∧
          (w ≠ v0 ∧ adj2B m A B C v0 w = false))).card < n := by
        rw [card_fin2m_split]
        rcases (show bu = 0 ∨ bu = 1 by omega) with rfl | rfl <;>
        rcases (show bv = 0 ∨ bv = 1 by omega) with rfl | rfl
        · -- Case (0, 0) complement
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; exact hne_uv (Fin.ext (by rfl))
          have hAd : A.testBit d = false := by
            simpa [adj2B, u0, v0, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd,
              Nat.add_mod_right] using hnadj
          have hc00 := all_range_true h00 d (by omega)
          have hd0b : (d == 0) = false := beq_false_of_ne hd0
          simp only [← hm_def, hd0b, Bool.false_or, hAd, Bool.false_eq_true, ↓reduceIte] at hc00
          have hlt := of_decide_eq_true hc00
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨x.val, by omega⟩ = false) ∧
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨x.val, by omega⟩ = false))).card =
              popBelow m (Ac &&& rotL m Ac d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hAclt hd x.isLt]
            rw [testBit_xor_mask_nz hm hA0 x.isLt, testBit_xor_mask_nz hm hA0 (Nat.mod_lt _ hm)]
            have h0x := block0_div_mod x
            have h0d := block0_div_mod ⟨d, hd⟩
            simp [adj2B, u0, v0, Fin.ext_iff, h0x.1, h0x.2, h0d.1, h0d.2,
              Nat.add_mod_right, ne_zero_iff_mod_diff x.isLt hd]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨m + x.val, by omega⟩ = false) ∧
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨m + x.val, by omega⟩ = false))).card =
              popBelow m (Cc &&& rotL m Cc d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hCclt hd x.isLt]
            rw [testBit_xor_mask x.isLt, testBit_xor_mask (Nat.mod_lt _ hm)]
            have h1x := block1_div_mod hm x
            have h0d := block0_div_mod ⟨d, hd⟩
            have hm0 : m ≠ 0 := Nat.ne_of_gt hm
            have hne2 : m + x.val ≠ d := by omega
            simp [adj2B, u0, v0, Fin.ext_iff, h1x.1, h1x.2, h0d.1, h0d.2, hm0, hne2,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          rw [heq0, heq1]
          exact hlt
        · -- Case (0, 1) complement
          have hCd : C.testBit d = false := by
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simpa [adj2B, u0, v0, h1d.1, h1d.2, Nat.add_mod_right, Nat.mod_eq_of_lt hd] using hnadj
          have hc01 := all_range_true h01 d (by omega)
          simp only [← hm_def, hCd, Bool.false_eq_true, ↓reduceIte] at hc01
          have hlt := of_decide_eq_true hc01
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨x.val, by omega⟩ = false) ∧
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨x.val, by omega⟩ = false))).card =
              popBelow m (Ac &&& rotL m Cmc d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hCmclt hd x.isLt]
            rw [testBit_xor_mask_nz hm hA0 x.isLt, testBit_xor_mask (Nat.mod_lt _ hm)]
            have h0x := block0_div_mod x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            have hcm : Cm.testBit ((x.val + m - d) % m) = C.testBit ((d + m - x.val) % m) := by
              rw [hCmeq _ (Nat.mod_lt _ hm), mod_neg_diff hd x.isLt]
            have hne2 : x.val ≠ m + d := by omega
            simp [adj2B, u0, v0, Fin.ext_iff, h0x.1, h0x.2, h1d.1, h1d.2, hcm, hne2,
              Nat.add_mod_right]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨m + x.val, by omega⟩ = false) ∧
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨m + x.val, by omega⟩ = false))).card =
              popBelow m (Cc &&& rotL m Bc d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hBclt hd x.isLt]
            rw [testBit_xor_mask x.isLt, testBit_xor_mask_nz hm hB0 (Nat.mod_lt _ hm)]
            have h1x := block1_div_mod hm x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            have hm0 : m ≠ 0 := Nat.ne_of_gt hm
            simp [adj2B, u0, v0, Fin.ext_iff, h1x.1, h1x.2, h1d.1, h1d.2, hm0,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt, ne_zero_iff_mod_diff x.isLt hd]
          rw [heq0, heq1]
          exact hlt
        · exfalso; exact hne_blk ⟨rfl, rfl⟩
        · -- Case (1, 1) complement
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; exact hne_uv (Fin.ext (by rfl))
          have hBd : B.testBit d = false := by
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simpa [adj2B, u0, v0, Nat.div_self hm, h1d.1, h1d.2, Nat.add_mod_right,
              Nat.mod_eq_of_lt hd] using hnadj
          have hc11 := all_range_true h11 d (by omega)
          have hd0b : (d == 0) = false := beq_false_of_ne hd0
          simp only [← hm_def, hd0b, Bool.false_or, hBd, Bool.false_eq_true, ↓reduceIte] at hc11
          have hlt := of_decide_eq_true hc11
          have heq0 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨x.val, by omega⟩ = false) ∧
              ((⟨x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨x.val, by omega⟩ = false))).card =
              popBelow m (Cmc &&& rotL m Cmc d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hCmclt hd x.isLt]
            rw [testBit_xor_mask x.isLt, testBit_xor_mask (Nat.mod_lt _ hm)]
            have h0x := block0_div_mod x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            have hcm1 : Cm.testBit x.val = C.testBit ((0 + m - x.val) % m) := by
              rw [hCmeq _ x.isLt, Nat.zero_add]
            have hcm2 : Cm.testBit ((x.val + m - d) % m) = C.testBit ((d + m - x.val) % m) := by
              rw [hCmeq _ (Nat.mod_lt _ hm), mod_neg_diff hd x.isLt]
            have hne1 : x.val ≠ m := by omega
            have hne2 : x.val ≠ m + d := by omega
            simp [adj2B, u0, v0, Fin.ext_iff, h0x.1, h0x.2, Nat.div_self hm, h1d.1, h1d.2,
              hcm1, hcm2, hne1, hne2]
          have heq1 : (Finset.univ.filter (fun x : Fin m =>
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ u0 ∧
                adj2B m A B C u0 ⟨m + x.val, by omega⟩ = false) ∧
              ((⟨m + x.val, by omega⟩ : Fin (2 * m)) ≠ v0 ∧
                adj2B m A B C v0 ⟨m + x.val, by omega⟩ = false))).card =
              popBelow m (Bc &&& rotL m Bc d) := by
            rw [← card_fin_filter_eq_popBelow]
            congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
              Bool.and_eq_true, testBit_rotL hBclt hd x.isLt]
            rw [testBit_xor_mask_nz hm hB0 x.isLt, testBit_xor_mask_nz hm hB0 (Nat.mod_lt _ hm)]
            have h1x := block1_div_mod hm x
            have h1d := block1_div_mod hm ⟨d, hd⟩
            simp [adj2B, u0, v0, Fin.ext_iff, h1x.1, h1x.2, Nat.div_self hm, h1d.1, h1d.2,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt, ne_zero_iff_mod_diff x.isLt hd]
          rw [heq0, heq1]
          exact hlt
      exact card_le_of_filter_eq hT hcard_lt hTcard
    have hreduce : ∀ (a b : Fin (2 * m)),
        ¬ (a.val / m = 1 ∧ b.val / m = 0) →
        a ≠ b → adj2B m A B C a b = false →
        (∀ w ∈ S, (w ≠ a ∧ adj2B m A B C a w = false) ∧
                  (w ≠ b ∧ adj2B m A B C b w = false)) → False := by
      intro a b hnb hne hab hSab
      let s := a.val % m
      have hs : s < m := Nat.mod_lt _ hm
      let d := (b.val % m + m - s) % m
      have hd : d < m := Nat.mod_lt _ hm
      have hba : a.val / m < 2 := div_lt_two hm a.isLt
      have hbb : b.val / m < 2 := div_lt_two hm b.isLt
      have ha_eq : shiftV m s a = ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ := by
        apply Fin.ext; unfold shiftV; dsimp only
        have : (a.val % m + m - a.val % m) % m = 0 := by
          have : a.val % m + m - a.val % m = m := by omega
          rw [this, Nat.mod_self]
        rw [this, Nat.add_zero]
      have hb_eq : shiftV m s b = ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ := by
        apply Fin.ext; rfl
      have hTcard : (S.image (shiftV m s)).card = n := by
        rw [Finset.card_image_of_injective S (shiftV_inj hm hs), hScard]
      have hne' : (⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ : Fin (2 * m)) ≠
          ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ := by
        rw [← ha_eq, ← hb_eq]
        exact (shiftV_inj hm hs).ne hne
      have hnadj' : adj2B m A B C ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩
          ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ = false := by
        rw [← ha_eq, ← hb_eq, adj2B_shiftV hm hs]; exact hab
      have hT : ∀ w ∈ S.image (shiftV m s),
          (w ≠ ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ ∧
            adj2B m A B C ⟨(a.val / m) * m, mul_add_lt_two_mul hba hm⟩ w = false) ∧
          (w ≠ ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ ∧
            adj2B m A B C ⟨(b.val / m) * m + d, mul_add_lt_two_mul hbb hd⟩ w = false) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w0, hw0, rfl⟩
        rw [← ha_eq, ← hb_eq, adj2B_shiftV hm hs, adj2B_shiftV hm hs]
        exact ⟨⟨(shiftV_inj hm hs).ne (hSab w0 hw0).1.1, (hSab w0 hw0).1.2⟩,
               ⟨(shiftV_inj hm hs).ne (hSab w0 hw0).2.1, (hSab w0 hw0).2.2⟩⟩
      exact hcanon (a.val / m) (b.val / m) d hd hba hbb hnb hne' hnadj'
        (S.image (shiftV m s)) hTcard hT
    have huv_ne : u ≠ v := huv.1
    have huv_f : adj2B m A B C u v = false := Bool.eq_false_iff.mpr huv.2
    have hS' : ∀ w ∈ S, (w ≠ u ∧ adj2B m A B C u w = false) ∧
                        (w ≠ v ∧ adj2B m A B C v w = false) := by
      intro w hw
      have ⟨h1, h2⟩ := hS w hw
      exact ⟨⟨h1.1.symm, Bool.eq_false_iff.mpr h1.2⟩,
             ⟨h2.1.symm, Bool.eq_false_iff.mpr h2.2⟩⟩
    by_cases h10 : u.val / m = 1 ∧ v.val / m = 0
    · exact hreduce v u (by omega) huv_ne.symm (by rw [adj2B_symm_of hm hA hB]; exact huv_f)
        (fun w hw => ⟨(hS' w hw).2, (hS' w hw).1⟩)
    · exact hreduce u v h10 huv_ne huv_f hS'

private def adj14Row : ℕ → ℕ
  | 0 => 7816
  | 1 => 15632
  | 2 => 2488
  | 3 => 8549
  | 4 => 742
  | 5 => 1116
  | 6 => 12856
  | 7 => 4885
  | 8 => 12430
  | 9 => 10449
  | 10 => 6179
  | 11 => 9735
  | 12 => 1475
  | 13 => 2890
  | _ => 0

private def check14Row (u : ℕ) : Bool :=
  !((adj14Row u).testBit u) &&
  (List.range 14).all (fun v =>
    ((adj14Row u).testBit v == (adj14Row v).testBit u) &&
    (u == v ||
      if (adj14Row u).testBit v then
        decide (popBelow 14 (adj14Row u &&& adj14Row v) < 3)
      else
        decide (popBelow 14 ((16383 ^^^ adj14Row u) &&& (16383 ^^^ adj14Row v) &&&
          (16383 ^^^ ((1 <<< u) ||| (1 <<< v)))) < 4)))

private lemma check14_ok : ∀ u, u < 14 → check14Row u = true := by
  intro u hu
  match u with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | _ + 14 => omega

private def graph14 : SimpleGraph (Fin 14) where
  Adj u v := (adj14Row u.val).testBit v.val = true
  symm := ⟨fun u v huv => by
    have hr := (Bool.and_eq_true _ _ |>.mp (check14_ok u.val u.isLt)).2
    have hv := (Bool.and_eq_true _ _ |>.mp (all_range_true hr v.val v.isLt)).1
    rw [← beq_iff_eq.mp hv]
    exact huv⟩
  loopless := ⟨fun u hu => by
    have h0 := (Bool.and_eq_true _ _ |>.mp (check14_ok u.val u.isLt)).1
    simp [hu] at h0⟩

private lemma testBit_pow2_lt14 (u w : Fin 14) :
    (1 <<< u.val).testBit w.val = decide (w.val = u.val) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : u.val ≤ w.val
  · simp only [h, decide_true, Bool.true_and]
    by_cases heq : w.val = u.val
    · simp [heq]
    · have hpos : 0 < w.val - u.val := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk, decide_eq_false heq]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by omega) (two_le_pow_succ k))
  · have hne : w.val ≠ u.val := by omega
    simp [h, hne]

private lemma testBit_16383 (w : Fin 14) : (16383 : ℕ).testBit w.val = true := by
  have h : (16383 : ℕ) = (1 <<< 14) - 1 := rfl
  rw [h, testBit_mask]
  exact decide_eq_true w.isLt

private lemma lowerWitness_4 : LowerWitness 4 := by
  refine ⟨graph14, ?_, ?_⟩
  · intro ⟨u, v, huv, S, hScard, hS⟩
    have hr := (Bool.and_eq_true _ _ |>.mp (check14_ok u.val u.isLt)).2
    have hvb := (Bool.and_eq_true _ _ |>.mp (all_range_true hr v.val v.isLt)).2
    have hne : u.val ≠ v.val := by
      intro heq
      have hfin : u = v := Fin.ext heq
      subst hfin
      exact graph14.loopless.irrefl u huv
    have hneb : (u.val == v.val) = false := beq_false_of_ne hne
    have hadj : (adj14Row u.val).testBit v.val = true := huv
    simp only [hneb, Bool.false_or, hadj, ↓reduceIte] at hvb
    have hlt := of_decide_eq_true hvb
    have hcard : (Finset.univ.filter (fun w : Fin 14 =>
        (adj14Row u.val).testBit w.val = true ∧
        (adj14Row v.val).testBit w.val = true)).card =
        popBelow 14 (adj14Row u.val &&& adj14Row v.val) := by
      rw [← card_fin_filter_eq_popBelow]
      congr 1; ext w
      simp [Nat.testBit_and]
    exact card_le_of_filter_eq (P := fun w : Fin 14 =>
      (adj14Row u.val).testBit w.val = true ∧ (adj14Row v.val).testBit w.val = true)
      hS (hcard.symm ▸ hlt) hScard
  · intro ⟨u, v, huv, S, hScard, hS⟩
    have hne_fin : u ≠ v := huv.1
    have hne : u.val ≠ v.val := fun h => hne_fin (Fin.ext h)
    have hf : (adj14Row u.val).testBit v.val = false := by
      have : ¬ ((adj14Row u.val).testBit v.val = true) := huv.2
      cases hb : (adj14Row u.val).testBit v.val <;> simp_all
    have hr := (Bool.and_eq_true _ _ |>.mp (check14_ok u.val u.isLt)).2
    have hvb := (Bool.and_eq_true _ _ |>.mp (all_range_true hr v.val v.isLt)).2
    have hneb : (u.val == v.val) = false := beq_false_of_ne hne
    simp only [hneb, Bool.false_or, hf, Bool.false_eq_true, ↓reduceIte] at hvb
    have hlt := of_decide_eq_true hvb
    have hS' : ∀ w ∈ S,
        (u ≠ w ∧ (adj14Row u.val).testBit w.val = false) ∧
        (v ≠ w ∧ (adj14Row v.val).testBit w.val = false) := by
      intro w hw
      have ⟨h1, h2⟩ := hS w hw
      have hf1 : (adj14Row u.val).testBit w.val = false := by
        have : ¬ ((adj14Row u.val).testBit w.val = true) := h1.2
        cases hb : (adj14Row u.val).testBit w.val <;> simp_all
      have hf2 : (adj14Row v.val).testBit w.val = false := by
        have : ¬ ((adj14Row v.val).testBit w.val = true) := h2.2
        cases hb : (adj14Row v.val).testBit w.val <;> simp_all
      exact ⟨⟨h1.1, hf1⟩, ⟨h2.1, hf2⟩⟩
    have hcard : (Finset.univ.filter (fun w : Fin 14 =>
        (u ≠ w ∧ (adj14Row u.val).testBit w.val = false) ∧
        (v ≠ w ∧ (adj14Row v.val).testBit w.val = false))).card =
        popBelow 14 ((16383 ^^^ adj14Row u.val) &&& (16383 ^^^ adj14Row v.val) &&&
          (16383 ^^^ ((1 <<< u.val) ||| (1 <<< v.val)))) := by
      rw [← card_fin_filter_eq_popBelow]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and,
        Nat.testBit_xor, Nat.testBit_or, testBit_16383 w, Bool.true_xor,
        testBit_pow2_lt14]
      by_cases huw : w.val = u.val <;> by_cases hvw : w.val = v.val <;>
      cases (adj14Row u.val).testBit w.val <;>
      cases (adj14Row v.val).testBit w.val <;>
      simp [Fin.ext_iff, huw, hvw, Ne.symm]
    exact card_le_of_filter_eq hS' (hcard.symm ▸ hlt) hScard

private lemma lowerWitness_2 : LowerWitness 2 :=
  lowerWitness_of_2B 2 0 0 3 5 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_3 : LowerWitness 3 :=
  lowerWitness_of_2B 3 12 18 24 6 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_5 : LowerWitness 5 :=
  lowerWitness_of_2B 5 120 390 141 197 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_6 : LowerWitness 6 :=
  lowerWitness_of_2B 6 1542 504 453 569 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_7 : LowerWitness 7 :=
  lowerWitness_of_2B 7 6678 1512 1890 4536 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_8 : LowerWitness 8 :=
  lowerWitness_of_2B 8 27030 5736 17841 3491 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_9 : LowerWitness 9 :=
  lowerWitness_of_2B 9 40164 90906 34199 108165 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_10 : LowerWitness 10 :=
  lowerWitness_of_2B 10 184116 340170 40730 364432 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_11 : LowerWitness 11 :=
  lowerWitness_of_2B 11 1338762 758388 1547524 536186 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_12 : LowerWitness 12 :=
  lowerWitness_of_2B 12 515040 7873566 895545 1856945 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_13 : LowerWitness 13 :=
  lowerWitness_of_2B 13 9391044 24163386 3761993 4954737 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_14 : LowerWitness 14 :=
  lowerWitness_of_2B 14 91621098 42596628 86451486 126504522 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_15 : LowerWitness 15 :=
  lowerWitness_of_2B 15 203349516 333521394 178473179 381989205 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_16 : LowerWitness 16 :=
  lowerWitness_of_2B 16 843829836 1303653810 1182969431 1786069347 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_17 : LowerWitness 17 :=
  lowerWitness_of_2B 17 6321359994 2268574596 6998646293 2716701207 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_18 : LowerWitness 18 :=
  lowerWitness_of_2B 18 1530514848 32829223518 20028881109 11574229331 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_19 : LowerWitness 19 :=
  lowerWitness_of_2B 19 93991375338 43447578132 81938125269 46746169907 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_20 : LowerWitness 20 :=
  lowerWitness_of_2B 20 361691507754 188064306132 182025592747 369237788245 (by omega)
    rfl rfl rfl rfl rfl rfl

private lemma lowerWitness_21 : LowerWitness 21 :=
  lowerWitness_of_2B 21 1930953664014 268069591536 1796879590936 419126962454 (by omega)
    rfl rfl rfl rfl rfl rfl

theorem BR.solution : SmallN := by
  intro n h2 h21
  match n with
  | 2 => exact lowerWitness_2
  | 3 => exact lowerWitness_3
  | 4 => exact lowerWitness_4
  | 5 => exact lowerWitness_5
  | 6 => exact lowerWitness_6
  | 7 => exact lowerWitness_7
  | 8 => exact lowerWitness_8
  | 9 => exact lowerWitness_9
  | 10 => exact lowerWitness_10
  | 11 => exact lowerWitness_11
  | 12 => exact lowerWitness_12
  | 13 => exact lowerWitness_13
  | 14 => exact lowerWitness_14
  | 15 => exact lowerWitness_15
  | 16 => exact lowerWitness_16
  | 17 => exact lowerWitness_17
  | 18 => exact lowerWitness_18
  | 19 => exact lowerWitness_19
  | 20 => exact lowerWitness_20
  | 21 => exact lowerWitness_21
  | 0 | 1 | _ + 22 => omega
