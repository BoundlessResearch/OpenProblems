import Boundless.Problems.Curated.PirCodeRedundancyGap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

open Finset Filter Boundless.Problems.Curated.PirCodeRedundancyGap

namespace PirGapAux

variable {s : ℕ}

/-- Standard bilinear form on `F_2^s`. -/
def dot (x v : Fin s → ZMod 2) : ZMod 2 := ∑ r, x r * v r

/-- Indicator of `dot x v = 1`, as an integer. -/
def ind (x v : Fin s → ZMod 2) : ℤ := if dot x v = 1 then 1 else 0

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma dot_add_left (x y v : Fin s → ZMod 2) : dot (x + y) v = dot x v + dot y v := by
  simp [dot, add_mul, sum_add_distrib]

lemma dot_add_right (x u v : Fin s → ZMod 2) : dot x (u + v) = dot x u + dot x v := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_single_left (j : Fin s) (v : Fin s → ZMod 2) : dot (Pi.single j 1) v = v j := by
  simp [dot, Pi.single_apply]

lemma dot_single_right (x : Fin s → ZMod 2) (i : Fin s) : dot x (Pi.single i 1) = x i := by
  simp [dot, Pi.single_apply]

lemma dot_zero_right (x : Fin s → ZMod 2) : dot x 0 = 0 := by simp [dot]

lemma dot_zero_left (v : Fin s → ZMod 2) : dot 0 v = 0 := by simp [dot]

lemma dot_sum_right {n : ℕ} (x : Fin s → ZMod 2) (R : Finset (Fin n))
    (f : Fin n → Fin s → ZMod 2) :
    dot x (∑ c ∈ R, f c) = ∑ c ∈ R, dot x (f c) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma sum_one_V : ∑ _x : Fin s → ZMod 2, (1 : ℤ) = 2 ^ s := by
  simp [Finset.card_univ, ZMod.card]

lemma flip_aux (a : ZMod 2) :
    (if a + 1 = 1 then (1 : ℤ) else 0) = 1 - (if a = 1 then 1 else 0) := by
  fin_cases a <;> decide

lemma pair_aux (a b : ZMod 2) :
    2 * ((if a = 1 then (1 : ℤ) else 0) * (if b = 1 then 1 else 0)) =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) - (if a + b = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

lemma ind_add_single (x v : Fin s → ZMod 2) (j : Fin s) (hj : v j = 1) :
    ind (x + Pi.single j 1) v = 1 - ind x v := by
  unfold ind
  rw [dot_add_left, dot_single_left, hj]
  exact flip_aux _

lemma ind_zero_right (x : Fin s → ZMod 2) : ind x 0 = 0 := by
  simp [ind, dot_zero_right]

lemma ind_zero_left (v : Fin s → ZMod 2) : ind 0 v = 0 := by
  simp [ind, dot_zero_left]

lemma ind_sq (x v : Fin s → ZMod 2) : ind x v * ind x v = ind x v := by
  unfold ind; split_ifs <;> norm_num

lemma exists_one_of_ne_zero (v : Fin s → ZMod 2) (hv : v ≠ 0) : ∃ j, v j = 1 := by
  by_contra h
  push Not at h
  apply hv
  funext j
  rcases zmod2_cases (v j) with h' | h'
  · exact h'
  · exact absurd h' (h j)

lemma pow_split (hs : 1 ≤ s) : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma sum_ind_ne (v : Fin s → ZMod 2) (hv : v ≠ 0) : ∑ x, ind x v = 2 ^ (s - 1) := by
  obtain ⟨j, hj⟩ := exists_one_of_ne_zero v hv
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; exact absurd j.2 (Nat.not_lt_zero _)
    · exact h
  have h1 : ∑ x, ind (x + Pi.single j 1) v = ∑ x, ind x v :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) (fun x => ind (x + Pi.single j 1) v)
      (fun x => ind x v) (fun x => rfl)
  rw [Finset.sum_congr rfl (fun x _ => ind_add_single x v j hj), Finset.sum_sub_distrib,
    sum_one_V] at h1
  have := pow_split hs
  linarith

lemma pair_sum (hs : 2 ≤ s) (u v : Fin s → ZMod 2) :
    ∑ x, ind x u * ind x v = 2 ^ (s - 2) * ((if u ≠ 0 then 1 else 0) * (if v ≠ 0 then 1 else 0)
      + (if u = v ∧ u ≠ 0 then 1 else 0)) := by
  have hp : (2 : ℤ) ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hu : u = 0
  · subst hu; simp [ind_zero_right]
  by_cases hv : v = 0
  · subst hv; simp [ind_zero_right]
  by_cases huv : u = v
  · subst huv
    simp only [ind_sq, sum_ind_ne u hu, hp]
    simp [hu]
    ring
  have huv' : u + v ≠ 0 := by
    intro h
    apply huv
    funext r
    have := congrFun h r
    simp only [Pi.add_apply, Pi.zero_apply] at this
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (u r) (v r) this
  have key : 2 * ∑ x, ind x u * ind x v = ∑ x, ind x u + ∑ x, ind x v - ∑ x, ind x (u + v) := by
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold ind
    rw [dot_add_right]
    exact pair_aux _ _
  rw [sum_ind_ne u hu, sum_ind_ne v hv, sum_ind_ne _ huv', hp] at key
  simp only [hu, hv, huv, ne_eq, not_false_eq_true, ite_true, false_and, ite_false]
  linarith

section code

variable {n : ℕ} (G : Matrix (Fin s) (Fin n) (ZMod 2))

/-- column `c` of `G` -/
def col (c : Fin n) : Fin s → ZMod 2 := fun r => G r c

def w (x : Fin s → ZMod 2) : ℤ := ∑ c, ind x (col G c)

def nn : ℤ := ∑ c, (if col G c ≠ 0 then 1 else 0)

def QQ : ℤ := ∑ c, ∑ c', (if col G c = col G c' ∧ col G c ≠ 0 then 1 else 0)

lemma sum_w : ∑ x, w G x = 2 ^ (s - 1) * nn G := by
  unfold w nn
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases h : col G c = 0
  · simp [h, ind_zero_right]
  · rw [sum_ind_ne _ h]; simp [h]

lemma sum_w_sq (hs : 2 ≤ s) : ∑ x, (w G x) ^ 2 = 2 ^ (s - 2) * ((nn G) ^ 2 + QQ G) := by
  have h1 : ∀ x, (w G x) ^ 2 = ∑ c, ∑ c', ind x (col G c) * ind x (col G c') := by
    intro x; rw [sq, w, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => pair_sum hs _ _))]
  unfold nn QQ
  rw [sq, Finset.sum_mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

lemma w_zero : w G 0 = 0 := by simp [w, ind_zero_left]

lemma nn_le : nn G ≤ n := by
  unfold nn
  calc ∑ c, (if col G c ≠ 0 then (1 : ℤ) else 0) ≤ ∑ _c : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum (fun c _ => by split_ifs <;> norm_num)
    _ = n := by simp

/-- The per-recovery-set inequality. -/
lemma per_set (x : Fin s → ZMod 2) (i : Fin s) (hxi : x i = 1) (R : Finset (Fin n))
    (hR : ∑ c ∈ R, col G c = Pi.single i 1) :
    1 ≤ (R.filter (fun c => dot x (col G c) = 1)).card ∧
    3 ≤ 2 * (R.filter (fun c => col G c ≠ 0 ∧ dot x (col G c) = 0)).card +
      2 * (R.filter (fun c => col G c = Pi.single i 1)).card +
      (R.filter (fun c => dot x (col G c) = 1)).card := by
  have hpar : (((R.filter (fun c => dot x (col G c) = 1)).card : ℕ) : ZMod 2) = 1 := by
    have h1 : ∑ c ∈ R, dot x (col G c) = 1 := by
      rw [← dot_sum_right, hR, dot_single_right, hxi]
    have h2 : ∑ c ∈ R, dot x (col G c) =
        ∑ c ∈ R, (if dot x (col G c) = 1 then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases zmod2_cases (dot x (col G c)) with h | h <;> rw [h] <;> decide
    rw [h2, Finset.sum_boole] at h1
    exact h1
  have hodd : Odd (R.filter (fun c => dot x (col G c) = 1)).card :=
    ZMod.natCast_eq_one_iff_odd.1 hpar
  rw [Nat.odd_iff] at hodd
  refine ⟨by omega, ?_⟩
  by_cases h1 : (R.filter (fun c => col G c ≠ 0 ∧ dot x (col G c) = 0)).Nonempty
  · have := h1.card_pos; omega
  by_cases h2 : (R.filter (fun c => col G c = Pi.single i 1)).Nonempty
  · have := h2.card_pos; omega
  have hne : (R.filter (fun c => dot x (col G c) = 1)).card ≠ 1 := by
    intro hc
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc
    have hcm : c ∈ R.filter (fun c => dot x (col G c) = 1) := by rw [hc]; exact mem_singleton_self c
    rw [Finset.mem_filter] at hcm
    have hsum : ∑ c' ∈ R, col G c' = col G c := by
      refine Finset.sum_eq_single_of_mem c hcm.1 (fun b hb hbc => ?_)
      by_contra hb0
      rcases zmod2_cases (dot x (col G b)) with hd | hd
      · exact h1 ⟨b, Finset.mem_filter.2 ⟨hb, hb0, hd⟩⟩
      · have : b ∈ R.filter (fun c => dot x (col G c) = 1) := Finset.mem_filter.2 ⟨hb, hd⟩
        rw [hc, Finset.mem_singleton] at this
        exact hbc this
    rw [hR] at hsum
    exact h2 ⟨c, Finset.mem_filter.2 ⟨hcm.1, hsum.symm⟩⟩
  omega

lemma sum_filter_le {k : ℕ} (R : Fin k → Finset (Fin n))
    (hR : ∀ a b, a ≠ b → Disjoint (R a) (R b)) (p : Fin n → Prop) [DecidablePred p] :
    ∑ a, ((R a).filter p).card ≤ (Finset.univ.filter p).card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨a, _, h⟩ := hc
    exact h
  · intro a _ b _ hab
    exact Finset.disjoint_filter_filter (hR a b hab)

lemma card_split (x : Fin s → ZMod 2) :
    (Finset.univ.filter (fun c => dot x (col G c) = 1)).card +
      (Finset.univ.filter (fun c => col G c ≠ 0 ∧ dot x (col G c) = 0)).card =
      (Finset.univ.filter (fun c => col G c ≠ 0)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · intro h0; rw [h0, dot_zero_right] at h; exact zero_ne_one h
      · exact h.1
    · intro h
      rcases zmod2_cases (dot x (col G c)) with hd | hd
      · exact Or.inr ⟨h, hd⟩
      · exact Or.inl hd
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    rw [h2.2] at h1
    exact zero_ne_one h1

lemma w_eq (x : Fin s → ZMod 2) : w G x = (Finset.univ.filter (fun c => dot x (col G c) = 1)).card := by
  unfold w ind; rw [Finset.sum_boole]

lemma nn_eq : nn G = (Finset.univ.filter (fun c => col G c ≠ 0)).card := by
  unfold nn; rw [Finset.sum_boole]

/-- `m_i`, the multiplicity of the unit vector `e_i` among the columns. -/
def mm (i : Fin s) : ℤ := (Finset.univ.filter (fun c => col G c = Pi.single i 1)).card

lemma w_bounds (hG : IsPIR (2 ^ (s - 2)) G) (x : Fin s → ZMod 2) (i : Fin s) (hxi : x i = 1) :
    (2 : ℤ) ^ (s - 2) ≤ w G x ∧ w G x ≤ 2 * nn G - 3 * 2 ^ (s - 2) + 2 * mm G i := by
  obtain ⟨R, hdisj, hsum⟩ := hG i
  have hps := fun a => per_set G x i hxi (R a) (hsum a)
  have hA := sum_filter_le R hdisj (fun c => dot x (col G c) = 1)
  have hH := sum_filter_le R hdisj (fun c => col G c ≠ 0 ∧ dot x (col G c) = 0)
  have hE := sum_filter_le R hdisj (fun c => col G c = Pi.single i 1)
  have hcs := card_split G x
  have h1 : 2 ^ (s - 2) ≤ ∑ a, ((R a).filter (fun c => dot x (col G c) = 1)).card := by
    calc 2 ^ (s - 2) = ∑ _a : Fin (2 ^ (s - 2)), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ => (hps a).1)
  have h3 : 3 * 2 ^ (s - 2) ≤ 2 * ∑ a, ((R a).filter (fun c => col G c ≠ 0 ∧ dot x (col G c) = 0)).card
      + 2 * ∑ a, ((R a).filter (fun c => col G c = Pi.single i 1)).card
      + ∑ a, ((R a).filter (fun c => dot x (col G c) = 1)).card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc 3 * 2 ^ (s - 2) = ∑ _a : Fin (2 ^ (s - 2)), 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => (hps a).2)
  rw [w_eq, nn_eq]
  unfold mm
  constructor
  · exact_mod_cast le_trans h1 hA
  · have : 3 * 2 ^ (s - 2) + (Finset.univ.filter (fun c => dot x (col G c) = 1)).card ≤
        2 * (Finset.univ.filter (fun c => col G c ≠ 0)).card +
        2 * (Finset.univ.filter (fun c => col G c = Pi.single i 1)).card := by omega
    have h' : ((3 * 2 ^ (s - 2) + (Finset.univ.filter (fun c => dot x (col G c) = 1)).card : ℕ) : ℤ)
        ≤ ((2 * (Finset.univ.filter (fun c => col G c ≠ 0)).card +
        2 * (Finset.univ.filter (fun c => col G c = Pi.single i 1)).card : ℕ) : ℤ) :=
      by exact_mod_cast this
    push_cast at h'
    linarith

lemma single_ne_zero (i : Fin s) : (Pi.single i (1 : ZMod 2) : Fin s → ZMod 2) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

lemma QQ_ge (i : Fin s) : nn G + mm G i ^ 2 - mm G i ≤ QQ G := by
  have hpt : ∀ c c' : Fin n,
      (if c = c' then (1 : ℤ) else 0) * (if col G c ≠ 0 then 1 else 0)
      + (if col G c = Pi.single i 1 then 1 else 0) * (if col G c' = Pi.single i 1 then 1 else 0)
      - (if c = c' then 1 else 0) * (if col G c = Pi.single i 1 then 1 else 0)
      ≤ (if col G c = col G c' ∧ col G c ≠ 0 then 1 else 0) := by
    intro c c'
    by_cases h : c = c'
    · subst h
      by_cases h0 : col G c = 0
      · have h0' : (0 : Fin s → ZMod 2) ≠ Pi.single i 1 := (single_ne_zero i).symm
        simp [h0, h0']
      · by_cases he : col G c = Pi.single i 1 <;> simp [h0, he]
    · simp only [h, ite_false, zero_mul, zero_add, sub_zero]
      by_cases he : col G c = Pi.single i 1
      · by_cases he' : col G c' = Pi.single i 1
        · have : col G c = col G c' ∧ col G c ≠ 0 := ⟨he.trans he'.symm, he ▸ single_ne_zero i⟩
          simp [he, he']
        · simp only [he', ite_false, mul_zero]; split_ifs <;> norm_num
      · simp only [he, ite_false, zero_mul]; split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) =>
    Finset.sum_le_sum (fun c' (_ : c' ∈ Finset.univ) => hpt c c'))
  unfold QQ
  refine le_trans (le_of_eq ?_) hsum
  have e1 : mm G i = ∑ c, (if col G c = Pi.single i 1 then (1 : ℤ) else 0) := by
    unfold mm; rw [Finset.sum_boole]
  rw [e1, sq, Finset.sum_mul_sum, nn]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Main quantitative bound. -/
lemma main_bound (hs : 2 ≤ s) (hG : IsPIR (2 ^ (s - 2)) G) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ (n : ℤ) - 2 ^ (s - 1) ∧ (2 : ℤ) ^ (s - 2) ≤ 7 * t ^ 2 + 7 * t + 2 := by
  set K : ℤ := 2 ^ (s - 2) with hK
  have hKpos : 0 < K := by positivity
  have h1 : (2 : ℤ) ^ (s - 1) = 2 * K := by rw [hK, ← pow_succ']; congr 1; omega
  have h2 : (2 : ℤ) ^ s = 4 * K := by
    rw [hK, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => mm G i) hne
  set m := mm G i0 with hm
  set N := nn G with hN
  set U : ℤ := 2 * N - 4 * K + 2 * m with hU
  have hb : ∀ x : Fin s → ZMod 2, x ≠ 0 → K ≤ w G x ∧ w G x ≤ K + U := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_one_of_ne_zero x hx
    obtain ⟨hl, hu⟩ := w_bounds G hG x i hi
    have := hi0 i (Finset.mem_univ _)
    constructor
    · exact hl
    · rw [hU]; linarith
  have hsw := sum_w G
  have hsq := sum_w_sq G hs
  rw [h1] at hsw
  -- sum of (w - K)(w - K - U) is at most its value at 0
  have hf : ∑ x, (w G x - K) * (w G x - K - U) ≤ K * (K + U) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
    have : ∑ x ∈ Finset.univ.erase 0, (w G x - K) * (w G x - K - U) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      obtain ⟨hl, hu⟩ := hb x (Finset.ne_of_mem_erase hx)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [w_zero]
    nlinarith
  have hexp : ∑ x, (w G x - K) * (w G x - K - U) =
      ∑ x, (w G x) ^ 2 - (2 * K + U) * ∑ x, w G x + 2 ^ s * (K * (K + U)) := by
    rw [Finset.mul_sum, ← sum_one_V, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hexp, hsq, hsw, h2] at hf
  have hE : K * (N ^ 2 + QQ G - (2 * K + U) * (2 * N) + 4 * K * (K + U) - (K + U)) ≤ 0 := by
    nlinarith
  have hE' : N ^ 2 + QQ G - (2 * K + U) * (2 * N) + 4 * K * (K + U) - (K + U) ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hKpos hc
    linarith
  have hQ := QQ_ge G i0
  rw [← hm, ← hN] at hQ
  -- t ≥ 0
  have ht0 : 2 * K ≤ N := by
    have hs1 : ∑ x, w G x = w G 0 + ∑ x ∈ Finset.univ.erase 0, w G x :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hs2 : ∑ x ∈ Finset.univ.erase (0 : Fin s → ZMod 2), K ≤
        ∑ x ∈ Finset.univ.erase 0, w G x :=
      Finset.sum_le_sum (fun x hx => (hb x (Finset.ne_of_mem_erase hx)).1)
    have hs3 : ∑ x ∈ Finset.univ.erase (0 : Fin s → ZMod 2), K = (2 ^ s - 1) * K := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp [ZMod.card]
    rw [hs3, h2] at hs2
    rw [hs1, w_zero, zero_add] at hsw
    have : K * (2 * N - 4 * K + 1) ≥ 0 := by nlinarith
    have h5 : 2 * N - 4 * K + 1 ≥ 0 := by
      by_contra hc; push Not at hc
      have := mul_neg_of_pos_of_neg hKpos hc
      linarith
    omega
  refine ⟨N - 2 * K, by linarith, ?_, ?_⟩
  · have := nn_le G
    rw [h1]; linarith
  · have hc : 0 ≤ (m - 2 * (N - 2 * K) - 1) * (m - 2 * (N - 2 * K) - 2) := by
      rcases le_or_gt m (2 * (N - 2 * K) + 1) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    rw [hU] at hE'
    nlinarith

end code

lemma exists_pir (s k : ℕ) : ∃ G : Matrix (Fin s) (Fin (k * s)) (ZMod 2), IsPIR k G := by
  refine ⟨fun r c => if (finProdFinEquiv.symm c).2 = r then 1 else 0,
    fun i => ⟨fun a => {finProdFinEquiv (a, i)}, ?_, ?_⟩⟩
  · intro a b hab
    rw [Finset.disjoint_singleton]
    intro h
    apply hab
    have := congrArg Prod.fst (finProdFinEquiv.injective h)
    exact this
  · intro a
    rw [Finset.sum_singleton]
    funext r
    simp only [Equiv.symm_apply_apply, Pi.single_apply]
    by_cases h : r = i
    · subst h; simp
    · simp [h, Ne.symm h]

end PirGapAux

open PirGapAux in
theorem BR.solution : Goal := by
  unfold Goal
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  set M : ℕ := 7 * b.natAbs ^ 2 + 7 * b.natAbs + 2 with hM
  refine ⟨M + 2, fun s hs => ?_⟩
  have hne : {n | ∃ G : Matrix (Fin s) (Fin n) (ZMod 2), IsPIR (2 ^ (s - 2)) G}.Nonempty :=
    ⟨_, exists_pir s (2 ^ (s - 2))⟩
  obtain ⟨G, hG⟩ := Nat.sInf_mem hne
  obtain ⟨t, ht0, htn, hK⟩ := main_bound G (by omega) hG
  have hP : (P s (2 ^ (s - 2)) : ℤ) = ((sInf {n | ∃ G : Matrix (Fin s) (Fin n) (ZMod 2),
      IsPIR (2 ^ (s - 2)) G} : ℕ) : ℤ) := rfl
  rw [hP]
  by_contra hlt
  push Not at hlt
  have hMlt : M < 2 ^ M := Nat.lt_two_pow_self
  have hMle : 2 ^ M ≤ 2 ^ (s - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMz : (M : ℤ) < 2 ^ (s - 2) := by exact_mod_cast lt_of_lt_of_le hMlt hMle
  have hb : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
  have hbt : t < |b| := by
    have := le_abs_self b
    linarith
  have hMv : (M : ℤ) = 7 * (b.natAbs : ℤ) ^ 2 + 7 * b.natAbs + 2 := by rw [hM]; push_cast; ring
  rw [hb] at hMv
  have : 7 * t ^ 2 + 7 * t + 2 < 7 * |b| ^ 2 + 7 * |b| + 2 := by nlinarith
  linarith
