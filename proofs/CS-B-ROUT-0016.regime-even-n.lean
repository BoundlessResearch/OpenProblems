import Boundless.Problems.Curated.CycleRoutingExtremal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CycleRoutingExtremalEvenProof

open Boundless.Problems.Curated.CycleRoutingExtremal

private def dPlus (n : ℕ) (a b : Fin n) : ℕ :=
  (b.val + n - a.val) % n

private lemma dPlus_eq_ite {n : ℕ} (a b : Fin n) :
    dPlus n a b = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val := by
  dsimp [dPlus]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with h
  · have h1 : b.val + n - a.val = (b.val - a.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma dPlus_lt {n : ℕ} (a b : Fin n) : dPlus n a b < n :=
  Nat.mod_lt _ a.pos

private lemma dPlus_self {n : ℕ} (a : Fin n) : dPlus n a a = 0 := by
  rw [dPlus_eq_ite]
  simp

private lemma dPlus_eq_zero_iff {n : ℕ} (a b : Fin n) : dPlus n a b = 0 ↔ a = b := by
  rw [dPlus_eq_ite]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro h
    apply Fin.ext
    split_ifs at h <;> omega
  · intro h
    subst h
    simp

private lemma dPlus_pos_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : 0 < dPlus n a b := by
  by_contra h0
  exact h ((dPlus_eq_zero_iff a b).mp (by omega))

private lemma dPlus_add_symm {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    dPlus n a b + dPlus n b a = n := by
  rw [dPlus_eq_ite, dPlus_eq_ite]
  have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha := a.isLt; have hb := b.isLt
  split_ifs <;> omega

private lemma dPlus_modEq {n : ℕ} (a b : Fin n) :
    ((a.val : ℤ) + (dPlus n a b : ℤ)) ≡ (b.val : ℤ) [ZMOD n] := by
  rw [dPlus_eq_ite]
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · have h1 : (a.val : ℤ) + ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) := by omega
    rw [h1]
  · have h1 : (a.val : ℤ) + ((b.val + n - a.val : ℕ) : ℤ) =
        (b.val : ℤ) + 1 * (n : ℤ) := by
      omega
    rw [h1]
    dsimp [Int.ModEq]
    rw [Int.add_mul_emod_self_right]

private lemma sum_modEq {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  have h1 : (∑ x ∈ s, g x) - (∑ x ∈ s, f x) = ∑ x ∈ s, (g x - f x) := by
    rw [Finset.sum_sub_distrib]
  rw [h1]
  exact Finset.dvd_sum fun x hx => Int.modEq_iff_dvd.mp (h x hx)

private lemma dPlus_tri {n : ℕ} (a b c : Fin n) :
    dPlus n a c ≤ dPlus n a b + dPlus n b c := by
  rw [dPlus_eq_ite, dPlus_eq_ite, dPlus_eq_ite]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  split_ifs <;> omega

private lemma dPlus_cyc {n : ℕ} {a b c : Fin n}
    (h1 : dPlus n a b < dPlus n a c) :
    dPlus n a b + dPlus n b c = dPlus n a c := by
  rw [dPlus_eq_ite, dPlus_eq_ite, dPlus_eq_ite] at *
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  split_ifs at * <;> omega

private structure BasicState (n : ℕ) (π pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    Prop where
  sum_zero : ∑ p : Fin n, s p = 0
  mod_eq : ∀ p : Fin n, ((pos p).val : ℤ) + s p ≡ ((π p).val : ℤ) [ZMOD n]
  neg_lt : ∀ p : Fin n, -(n : ℤ) < s p
  lt_pos : ∀ p : Fin n, s p < n

private structure ValidState (n : ℕ) (π pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) : Prop
    extends BasicState n π pos s where
  diff_le : ∀ p q : Fin n, s p - s q ≤ n

private lemma dPlus_shift_add {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∑ p : Fin n, (dPlus n p (π p) : ℤ)) % (n : ℤ) = 0 := by
  have hsum : (∑ p : Fin n, ((p.val : ℤ) + dPlus n p (π p))) ≡
      ∑ p : Fin n, ((π p).val : ℤ) [ZMOD n] :=
    sum_modEq Finset.univ _ _ n fun p _ => dPlus_modEq p (π p)
  have hperm : ∑ p : Fin n, ((π p).val : ℤ) = ∑ p : Fin n, ((p.val : ℤ)) :=
    Equiv.sum_comp π (fun p : Fin n => (p.val : ℤ))
  rw [Finset.sum_add_distrib, hperm] at hsum
  have h0 : ∑ p : Fin n, (dPlus n p (π p) : ℤ) ≡ 0 [ZMOD n] := by
    have hs := hsum.sub (Int.ModEq.refl (∑ p : Fin n, (p.val : ℤ)))
    simpa [add_sub_cancel_left, sub_self] using hs
  exact h0

private lemma exists_basic_disbursement {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    ∃ s : Fin n → ℤ, BasicState n π 1 s := by
  let S : ℤ := ∑ p : Fin n, (dPlus n p (π p) : ℤ)
  have hS_mod : S % (n : ℤ) = 0 := dPlus_shift_add π
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ => Int.natCast_nonneg _
  have hn_pos : (0 : ℤ) < n := by omega
  obtain ⟨kZ, hkZ⟩ := Int.dvd_of_emod_eq_zero hS_mod
  have hk_nn : 0 ≤ kZ := by nlinarith
  let k : ℕ := kZ.toNat
  have hk_eq : S = (n : ℤ) * (k : ℤ) := by rw [hkZ, Int.toNat_of_nonneg hk_nn]
  let Ppos : Finset (Fin n) := Finset.univ.filter fun p => 0 < dPlus n p (π p)
  have hS_le : S ≤ (Ppos.card : ℤ) * ((n : ℤ) - 1) := by
    have hsplit : S = ∑ p ∈ Ppos, (dPlus n p (π p) : ℤ) := by
      dsimp [S]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => 0 < dPlus n p (π p))]
      have hzero : ∑ p ∈ Finset.univ.filter (fun p => ¬ 0 < dPlus n p (π p)),
          (dPlus n p (π p) : ℤ) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have h0 : dPlus n p (π p) = 0 := by omega
        rw [h0]; rfl
      rw [hzero, add_zero]
    rw [hsplit]
    calc
      ∑ p ∈ Ppos, (dPlus n p (π p) : ℤ) ≤ ∑ _p ∈ Ppos, ((n : ℤ) - 1) := by
        apply Finset.sum_le_sum
        intro p _
        have hlt := dPlus_lt p (π p)
        omega
      _ = (Ppos.card : ℤ) * ((n : ℤ) - 1) := by simp [Ppos]; ring
  have hk_le : k ≤ Ppos.card := by
    by_contra hgt
    have h1 : ((Ppos.card : ℤ) + 1) ≤ k := by exact_mod_cast (by omega : Ppos.card + 1 ≤ k)
    nlinarith
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hk_le
  let s0 : Fin n → ℤ := fun p =>
    if p ∈ A then (dPlus n p (π p) : ℤ) - n else (dPlus n p (π p) : ℤ)
  refine ⟨s0, ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have hrewrite : ∀ p : Fin n,
        s0 p = (dPlus n p (π p) : ℤ) - if p ∈ A then (n : ℤ) else 0 := by
      intro p; dsimp [s0]; split_ifs <;> ring
    simp_rw [hrewrite, Finset.sum_sub_distrib]
    have hA : ∑ p : Fin n, (if p ∈ A then (n : ℤ) else 0) = (A.card : ℤ) * n := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hA, hAcard]
    change S - (k : ℤ) * n = 0
    rw [hk_eq]
    ring
  · dsimp [s0]
    split_ifs
    · have hmod := dPlus_modEq p (π p)
      dsimp [Int.ModEq] at hmod ⊢
      have heq : ((p.val : ℤ) + ((dPlus n p (π p) : ℤ) - n)) =
          ((p.val : ℤ) + dPlus n p (π p)) + (-1) * (n : ℤ) := by ring
      rw [heq, Int.add_mul_emod_self_right]
      exact hmod
    · exact dPlus_modEq p (π p)
  · dsimp [s0]
    split_ifs with hpA
    · have hppos := (Finset.mem_filter.mp (hAsub hpA)).2
      omega
    · omega
  · dsimp [s0]
    have hlt := dPlus_lt p (π p)
    split_ifs <;> omega

private lemma min_from_basic {n : ℕ} {π : Equiv.Perm (Fin n)} :
    ∀ k : ℕ, ∀ s : Fin n → ℤ, BasicState n π 1 s →
      (∑ p : Fin n, (s p).natAbs) = k →
      ∃ s' : Fin n → ℤ, ValidState n π 1 s' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs hk
    by_cases hmin : ∀ p q : Fin n, s p - s q ≤ n
    · exact ⟨s, hs, hmin⟩
    push Not at hmin
    rcases hmin with ⟨p, q, hpq⟩
    have hp_pos : 0 < s p := by have := hs.neg_lt q; omega
    have hq_neg : s q < 0 := by have := hs.lt_pos p; omega
    have hp_ne_q : p ≠ q := fun h => by subst h; omega
    let s' : Fin n → ℤ := fun r => if r = p then s p - n else if r = q then s q + n else s r
    have hs'_basic : BasicState n π 1 s' := by
      refine ⟨?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
      · have hstep : ∀ r : Fin n, s' r = s r +
            (if r = p then -(n : ℤ) else 0) + (if r = q then (n : ℤ) else 0) := by
          intro r
          dsimp [s']
          by_cases hrp : r = p
          · subst hrp; simp [hp_ne_q]; ring
          · by_cases hrq : r = q
            · subst hrq; simp [hrp]
            · simp [hrp, hrq]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hs.sum_zero]
        ring
      · dsimp [s']
        by_cases hrp : r = p
        · subst hrp
          simp only [ite_true]
          have hmod := hs.mod_eq r
          simp only [Equiv.Perm.coe_one, id_eq] at hmod ⊢
          dsimp [Int.ModEq] at hmod ⊢
          have heq : ((r.val : ℤ) + (s r - n)) =
              ((r.val : ℤ) + s r) + (-1) * (n : ℤ) := by ring
          rw [heq, Int.add_mul_emod_self_right]
          exact hmod
        · by_cases hrq : r = q
          · subst hrq
            simp only [hrp, ite_false, ite_true]
            have hmod := hs.mod_eq r
            simp only [Equiv.Perm.coe_one, id_eq] at hmod ⊢
            dsimp [Int.ModEq] at hmod ⊢
            have heq : ((r.val : ℤ) + (s r + n)) =
                ((r.val : ℤ) + s r) + 1 * (n : ℤ) := by ring
            rw [heq, Int.add_mul_emod_self_right]
            exact hmod
          · simp only [hrp, hrq, ite_false]
            exact hs.mod_eq r
      · dsimp [s']
        by_cases hrp : r = p
        · subst hrp; simp; have := hs.lt_pos r; omega
        · by_cases hrq : r = q
          · subst hrq; simp [hrp]; have := hs.neg_lt r; omega
          · simp [hrp, hrq]; exact hs.neg_lt r
      · dsimp [s']
        by_cases hrp : r = p
        · subst hrp; simp; have := hs.lt_pos r; omega
        · by_cases hrq : r = q
          · subst hrq; simp [hrp]; have := hs.neg_lt r; omega
          · simp [hrp, hrq]; exact hs.lt_pos r
    have hcost_lt : (∑ r : Fin n, (s' r).natAbs) < k := by
      rw [← hk]
      have hp_abs : (s' p).natAbs + (s' q).natAbs < (s p).natAbs + (s q).natAbs := by
        have h1 : s' p = s p - n := by dsimp [s']; simp
        have h2 : s' q = s q + n := by dsimp [s']; simp [hp_ne_q.symm]
        have hpub := hs.lt_pos p
        have hqlb := hs.neg_lt q
        zify
        rw [h1, h2]
        have a1 : |(s p - n : ℤ)| = n - s p := by rw [abs_of_neg (by omega)]; ring
        have a2 : |(s q + n : ℤ)| = s q + n := abs_of_nonneg (by omega)
        have b1 : |s p| = s p := abs_of_pos hp_pos
        have b2 : |s q| = -s q := abs_of_neg hq_neg
        omega
      have hsnew := Finset.add_sum_erase Finset.univ (fun r => (s' r).natAbs) (Finset.mem_univ p)
      have hsold := Finset.add_sum_erase Finset.univ (fun r => (s r).natAbs) (Finset.mem_univ p)
      have hq_mem : q ∈ Finset.univ.erase p :=
        Finset.mem_erase.mpr ⟨hp_ne_q.symm, Finset.mem_univ q⟩
      have hsnew2 :=
        Finset.add_sum_erase (Finset.univ.erase p) (fun r => (s' r).natAbs) hq_mem
      have hsold2 :=
        Finset.add_sum_erase (Finset.univ.erase p) (fun r => (s r).natAbs) hq_mem
      have hrest : ∑ r ∈ (Finset.univ.erase p).erase q, (s' r).natAbs =
          ∑ r ∈ (Finset.univ.erase p).erase q, (s r).natAbs := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr1 : r ≠ q := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [s', hr1, hr2]
      rw [← hsnew, ← hsnew2, ← hsold, ← hsold2, hrest]
      omega
    exact ih _ hcost_lt s' hs'_basic rfl

private lemma exists_min_disbursement {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    ∃ s : Fin n → ℤ, ValidState n π 1 s := by
  obtain ⟨s0, hs0⟩ := exists_basic_disbursement hn π
  exact min_from_basic _ s0 hs0 rfl

private def pgt {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (p q : Fin n) : Prop :=
  (dPlus n (pos p) (pos q) : ℤ) < s p - s q

private instance instDecidablePgt {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) :
    DecidableRel (pgt pos s) :=
  fun p q => Int.decLt (dPlus n (pos p) (pos q) : ℤ) (s p - s q)

private lemma pgt_irrefl {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (p : Fin n) :
    ¬ pgt pos s p p := by
  dsimp [pgt]
  rw [dPlus_self]
  omega

private lemma pgt_trans {n : ℕ} {pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    {p q r : Fin n} (h1 : pgt pos s p q) (h2 : pgt pos s q r) : pgt pos s p r := by
  dsimp [pgt] at h1 h2 ⊢
  have htri : (dPlus n (pos p) (pos r) : ℤ) ≤
      (dPlus n (pos p) (pos q) : ℤ) + dPlus n (pos q) (pos r) := by
    exact_mod_cast dPlus_tri (pos p) (pos q) (pos r)
  omega

private lemma pgt_ne_dPlus {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) {p q : Fin n} (hpq : p ≠ q) :
    s p - s q ≠ (dPlus n (pos p) (pos q) : ℤ) := by
  intro heq
  have h1 := hs.mod_eq p
  have h2 := hs.mod_eq q
  have hd := dPlus_modEq (pos p) (pos q)
  have heq2 : ((pos p).val : ℤ) + s p - ((pos q).val + s q) ≡
      ((π p).val : ℤ) - (π q).val [ZMOD n] := h1.sub h2
  have heq3 : ((pos p).val : ℤ) + s p - ((pos q).val + s q) =
      (((pos p).val : ℤ) + (s p - s q)) - (pos q).val := by ring
  rw [heq3, heq] at heq2
  have h0 : (((pos p).val : ℤ) + dPlus n (pos p) (pos q)) - (pos q).val ≡ 0 [ZMOD n] := by
    have hs0 := hd.sub (Int.ModEq.refl ((pos q).val : ℤ))
    simpa [sub_self] using hs0
  have hpi : ((π p).val : ℤ) ≡ (π q).val [ZMOD n] := by
    have hs1 := heq2.symm.trans h0
    exact Int.modEq_iff_dvd.mpr (by
      have := Int.modEq_iff_dvd.mp hs1
      simpa [sub_zero] using this)
  have hval : (π p).val = (π q).val := by
    dsimp [Int.ModEq] at hpi
    have ha := (π p).isLt
    have hb := (π q).isLt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at hpi
    exact_mod_cast hpi
  exact hpq (π.injective (Fin.ext hval))

private lemma pgt_cyc {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) {x y z : Fin n}
    (hord : dPlus n (pos x) (pos y) < dPlus n (pos x) (pos z))
    (hxz : pgt pos s x z) :
    (pgt pos s x y ∨ pgt pos s y z) ∧ ¬ pgt pos s z y ∧ ¬ pgt pos s y x := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨Or.inr hxz, ?_, pgt_irrefl pos s x⟩
    intro hzx
    have hxz_ne : x ≠ z := fun h => by subst h; exact pgt_irrefl pos s x hxz
    have hsum1 : (dPlus n (pos x) (pos z) : ℤ) + dPlus n (pos z) (pos x) = n := by
      exact_mod_cast dPlus_add_symm (pos.injective.ne hxz_ne)
    dsimp [pgt] at hxz hzx
    have hpos : 0 < n := x.pos
    omega
  have hyz_ne : y ≠ z := fun h => by subst h; omega
  have hcyc : (dPlus n (pos x) (pos y) : ℤ) + dPlus n (pos y) (pos z) =
      dPlus n (pos x) (pos z) := by
    exact_mod_cast dPlus_cyc hord
  dsimp [pgt] at hxz ⊢
  have h1 : pgt pos s x y ∨ pgt pos s y z := by
    dsimp [pgt]
    omega
  have hzy : ¬ (dPlus n (pos z) (pos y) : ℤ) < s z - s y := by
    intro hz
    have hsum1 : (dPlus n (pos y) (pos z) : ℤ) + dPlus n (pos z) (pos y) = n := by
      exact_mod_cast dPlus_add_symm (pos.injective.ne hyz_ne)
    have hsum2 := hs.diff_le x y
    omega
  have hyx : ¬ (dPlus n (pos y) (pos x) : ℤ) < s y - s x := by
    intro hy
    have hsum1 : (dPlus n (pos x) (pos y) : ℤ) + dPlus n (pos y) (pos x) = n := by
      exact_mod_cast dPlus_add_symm (pos.injective.ne hxy)
    have hsum2 := hs.diff_le y z
    omega
  exact ⟨h1, hzy, hyx⟩

private lemma spin_eq_card_diff {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) (p0 : Fin n) :
    s p0 = ((Finset.univ.filter fun q => pgt pos s p0 q).card : ℤ) -
      ((Finset.univ.filter fun q => pgt pos s q p0).card : ℤ) := by
  let W := Finset.univ.filter fun q => pgt pos s p0 q
  let U := Finset.univ.filter fun q => pgt pos s q p0
  let y : Fin n → ℤ := fun q => (dPlus n (pos p0) (pos q) : ℤ) + s q
  let z : Fin n → ℤ := fun q =>
    if q ∈ U then y q - n else if q ∈ W then y q + n else y q
  have hy0 : y p0 = s p0 := by simp [y, dPlus_self]
  have hnpos : 0 < n := p0.pos
  have hz_range : ∀ q : Fin n, s p0 ≤ z q ∧ z q < s p0 + n := by
    intro q
    by_cases hqp : q = p0
    · subst hqp
      have hpU : q ∉ U := by simp [U, pgt_irrefl]
      have hpW : q ∉ W := by simp [W, pgt_irrefl]
      simp only [z, hpU, hpW, ite_false]
      rw [hy0]
      omega
    · have hpq_ne : pos q ≠ pos p0 := pos.injective.ne hqp
      have hd_pos : 0 < dPlus n (pos p0) (pos q) := dPlus_pos_of_ne hpq_ne.symm
      have hd_sym : (dPlus n (pos p0) (pos q) : ℤ) + dPlus n (pos q) (pos p0) = n := by
        exact_mod_cast dPlus_add_symm hpq_ne.symm
      have hd_lt := dPlus_lt (pos p0) (pos q)
      have hdiff1 := hs.diff_le q p0
      have hdiff2 := hs.diff_le p0 q
      have hne1 := pgt_ne_dPlus hs (Ne.symm hqp)
      have hne2 := pgt_ne_dPlus hs hqp
      by_cases hqU : q ∈ U
      · have hqW : q ∉ W := by
          intro hqW
          have h1 : (dPlus n (pos q) (pos p0) : ℤ) < s q - s p0 := (Finset.mem_filter.mp hqU).2
          have h2 : (dPlus n (pos p0) (pos q) : ℤ) < s p0 - s q := (Finset.mem_filter.mp hqW).2
          omega
        simp only [z, hqU, ite_true, y]
        have h1 : (dPlus n (pos q) (pos p0) : ℤ) < s q - s p0 := (Finset.mem_filter.mp hqU).2
        omega
      · by_cases hqW : q ∈ W
        · simp only [z, hqU, hqW, ite_false, ite_true, y]
          have h2 : (dPlus n (pos p0) (pos q) : ℤ) < s p0 - s q := (Finset.mem_filter.mp hqW).2
          omega
        · simp only [z, hqU, hqW, ite_false, y]
          have h1 : s q - s p0 ≤ dPlus n (pos q) (pos p0) := by
            have hnot := (Finset.mem_filter.not.mp hqU)
            have hnot2 : ¬ pgt pos s q p0 := fun h => hnot ⟨Finset.mem_univ q, h⟩
            dsimp [pgt] at hnot2
            omega
          have h2 : s p0 - s q ≤ dPlus n (pos p0) (pos q) := by
            have hnot := (Finset.mem_filter.not.mp hqW)
            have hnot2 : ¬ pgt pos s p0 q := fun h => hnot ⟨Finset.mem_univ q, h⟩
            dsimp [pgt] at hnot2
            omega
          omega
  have hz_inj : Function.Injective z := by
    intro q1 q2 heq
    have hmod : ∀ q : Fin n, z q ≡ ((π q).val : ℤ) - (pos p0).val [ZMOD n] := by
      intro q
      have hm1 := hs.mod_eq q
      have hm2 := dPlus_modEq (pos p0) (pos q)
      have hy_mod : y q ≡ ((π q).val : ℤ) - (pos p0).val [ZMOD n] := by
        have hs1 := hm1.sub (Int.ModEq.refl ((pos p0).val : ℤ))
        have hs3 := hm2.add (Int.ModEq.refl (s q))
        have ha : ((pos p0).val : ℤ) + dPlus n (pos p0) (pos q) + s q - (pos p0).val = y q := by
          dsimp [y]; ring
        have hb := hs3.sub (Int.ModEq.refl ((pos p0).val : ℤ))
        rw [ha] at hb
        exact hb.trans hs1
      dsimp [z]
      split_ifs
      · have heqsub : y q - n = y q + (-1) * (n : ℤ) := by ring
        have hmodsub : y q - n ≡ y q [ZMOD n] := by
          rw [heqsub]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
        exact hmodsub.trans hy_mod
      · have heqadd : y q + n = y q + 1 * (n : ℤ) := by ring
        have hmodadd : y q + n ≡ y q [ZMOD n] := by
          rw [heqadd]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
        exact hmodadd.trans hy_mod
      · exact hy_mod
    have hm_eq : ((π q1).val : ℤ) ≡ (π q2).val [ZMOD n] := by
      have h1 := (hmod q1).symm
      have h2 := hmod q2
      rw [heq] at h1
      have h3 := (h1.trans h2).add_right ((pos p0).val : ℤ)
      simpa [sub_add_cancel] using h3
    dsimp [Int.ModEq] at hm_eq
    have ha := (π q1).isLt; have hb := (π q2).isLt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at hm_eq
    exact π.injective (Fin.ext (by exact_mod_cast hm_eq))
  let idxFun : Fin n → Fin n := fun q => ⟨(z q - s p0).toNat, by
    have hr := hz_range q
    omega⟩
  have hidx_inj : Function.Injective idxFun := by
    intro q1 q2 heq
    have hval : (z q1 - s p0).toNat = (z q2 - s p0).toNat := congrArg Fin.val heq
    have hr1 := hz_range q1
    have hr2 := hz_range q2
    have heqz : z q1 = z q2 := by omega
    exact hz_inj heqz
  let idxEquiv : Fin n ≃ Fin n := Equiv.ofBijective idxFun
    ((Fintype.bijective_iff_injective_and_card idxFun).mpr ⟨hidx_inj, rfl⟩)
  have hsum_z : ∑ q : Fin n, z q = n * s p0 + ∑ r : Fin n, (r.val : ℤ) := by
    have hterm : ∀ q : Fin n, z q = s p0 + ((idxFun q).val : ℤ) := by
      intro q
      dsimp [idxFun]
      have hr := hz_range q
      omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsumeq : ∑ q : Fin n, ((idxFun q).val : ℤ) = ∑ r : Fin n, (r.val : ℤ) :=
      Equiv.sum_comp idxEquiv (fun r : Fin n => (r.val : ℤ))
    rw [hsumeq]
  have hz_sum_expand : ∑ q : Fin n, z q =
      (∑ q : Fin n, y q) - (U.card : ℤ) * n + (W.card : ℤ) * n := by
    have hdisj : Disjoint U W := Finset.disjoint_filter.mpr fun q _ hU hW => by
      have h1 : (dPlus n (pos q) (pos p0) : ℤ) < s q - s p0 := hU
      have h2 : (dPlus n (pos p0) (pos q) : ℤ) < s p0 - s q := hW
      omega
    have hterm : ∀ q : Fin n, z q = y q - (if q ∈ U then (n : ℤ) else 0) +
        (if q ∈ W then (n : ℤ) else 0) := by
      intro q
      dsimp [z]
      by_cases h1 : q ∈ U
      · have h2 : q ∉ W := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : q ∈ W <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
    simp [Finset.sum_const]
  have hy_sum : ∑ q : Fin n, y q = ∑ r : Fin n, (r.val : ℤ) := by
    simp_rw [y, Finset.sum_add_distrib, hs.sum_zero, add_zero]
    let dFun : Fin n → Fin n := fun q => ⟨dPlus n (pos p0) (pos q), dPlus_lt _ _⟩
    have hd_inj : Function.Injective dFun := by
      intro q1 q2 heq
      have hval : dPlus n (pos p0) (pos q1) = dPlus n (pos p0) (pos q2) := congrArg Fin.val heq
      have h1 : ((pos q1).val : ℤ) ≡ (pos q2).val [ZMOD n] :=
        (dPlus_modEq (pos p0) (pos q1)).symm.trans
          (by rw [hval]; exact dPlus_modEq (pos p0) (pos q2))
      dsimp [Int.ModEq] at h1
      have ha := (pos q1).isLt; have hb := (pos q2).isLt
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at h1
      exact pos.injective (Fin.ext (by exact_mod_cast h1))
    let dEquiv : Fin n ≃ Fin n := Equiv.ofBijective dFun
      ((Fintype.bijective_iff_injective_and_card dFun).mpr ⟨hd_inj, rfl⟩)
    exact Equiv.sum_comp dEquiv (fun r : Fin n => (r.val : ℤ))
  have heq_final : (n : ℤ) * s p0 = ((W.card : ℤ) - U.card) * n := by
    have := hsum_z.symm.trans hz_sum_expand
    rw [hy_sum] at this
    rw [sub_mul]
    omega
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  nlinarith

private lemma incomp_all_eq_dest {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s)
    (hincomp : ∀ p q : Fin n, ¬ pgt pos s p q) :
    pos = π := by
  ext p
  have hsp : s p = 0 := by
    rw [spin_eq_card_diff hs p]
    have hW : (Finset.univ.filter fun q => pgt pos s p q) = ∅ := by
      ext q; simp [hincomp p q]
    have hU : (Finset.univ.filter fun q => pgt pos s q p) = ∅ := by
      ext q; simp [hincomp q p]
    rw [hW, hU]
    simp
  have hmod := hs.mod_eq p
  rw [hsp, add_zero] at hmod
  dsimp [Int.ModEq] at hmod
  have ha := (pos p).isLt; have hb := (π p).isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at hmod
  exact_mod_cast hmod

private def flipSpin (n : ℕ) (s : Fin n → ℤ) (p q : Fin n) (r : Fin n) : ℤ :=
  if r = p then s p - n else if r = q then s q + n else s r

private lemma flip_valid {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) {p q : Fin n} (hpq : p ≠ q) (hdiff : s p - s q = n) :
    ValidState n π pos (flipSpin n s p q) := by
  let s' := flipSpin n s p q
  have hp_pos : 0 < s p := by have := hs.neg_lt q; omega
  have hq_neg : s q < 0 := by have := hs.lt_pos p; omega
  refine ⟨⟨?_, fun r => ?_, fun r => ?_, fun r => ?_⟩, fun a b => ?_⟩
  · have hstep : ∀ r : Fin n, s' r = s r +
        (if r = p then -(n : ℤ) else 0) + (if r = q then (n : ℤ) else 0) := by
      intro r
      dsimp [s', flipSpin]
      by_cases hrp : r = p
      · subst hrp; simp [hpq, sub_eq_add_neg]
      · by_cases hrq : r = q
        · subst hrq; simp [hrp]
        · simp [hrp, hrq]
    calc ∑ r : Fin n, s' r
        = ∑ r : Fin n, (s r + (if r = p then -(n : ℤ) else 0) +
            (if r = q then (n : ℤ) else 0)) := Finset.sum_congr rfl fun r _ => hstep r
      _ = (∑ r : Fin n, s r) + (∑ r : Fin n, if r = p then -(n : ℤ) else 0) +
            (∑ r : Fin n, if r = q then (n : ℤ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = 0 := by
          rw [hs.sum_zero]
          simp
  · dsimp [s', flipSpin]
    have hm := hs.mod_eq r
    dsimp [Int.ModEq] at hm ⊢
    by_cases hrp : r = p
    · subst hrp; simp only [ite_true]
      have heq : ((pos r).val : ℤ) + (s r - n) =
          ((pos r).val : ℤ) + s r + (-1) * (n : ℤ) := by
        ring
      rw [heq, Int.add_mul_emod_self_right]; exact hm
    · by_cases hrq : r = q
      · subst hrq; simp only [hrp, ite_false, ite_true]
        have heq : ((pos r).val : ℤ) + (s r + n) = ((pos r).val : ℤ) + s r + 1 * (n : ℤ) := by
          ring
        rw [heq, Int.add_mul_emod_self_right]; exact hm
      · simp only [hrp, hrq, ite_false]; exact hm
  · dsimp [s', flipSpin]
    by_cases hrp : r = p
    · subst hrp; simp; have := hs.lt_pos r; omega
    · by_cases hrq : r = q
      · subst hrq; simp [hrp]; have := hs.neg_lt r; omega
      · simp [hrp, hrq]; exact hs.neg_lt r
  · dsimp [s', flipSpin]
    by_cases hrp : r = p
    · subst hrp; simp; have := hs.lt_pos r; omega
    · by_cases hrq : r = q
      · subst hrq; simp [hrp]; have := hs.neg_lt r; omega
      · simp [hrp, hrq]; exact hs.lt_pos r
  · have hda := hs.diff_le a b
    have hdap := hs.diff_le a p
    have hdpb := hs.diff_le p b
    have hda_q := hs.diff_le a q
    have hdq_b := hs.diff_le q b
    dsimp [s', flipSpin]
    by_cases hap : a = p <;> by_cases haq : a = q <;>
      by_cases hbp : b = p <;> by_cases hbq : b = q <;>
      simp [hap, haq, hbp, hbq] at * <;> omega

private lemma flip_pgt {n : ℕ} {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) {p q : Fin n} (hpq : p ≠ q) (hdiff : s p - s q = n) :
    pgt pos (flipSpin n s p q) q p ∧
    (∀ k, k ≠ p → k ≠ q →
      (pgt pos (flipSpin n s p q) k p ↔ ¬ pgt pos s k p ∧ ¬ pgt pos s p k) ∧
      ¬ pgt pos (flipSpin n s p q) p k ∧
      (pgt pos (flipSpin n s p q) q k ↔ ¬ pgt pos s q k ∧ ¬ pgt pos s k q) ∧
      ¬ pgt pos (flipSpin n s p q) k q) ∧
    (∀ x y, x ≠ p → x ≠ q → y ≠ p → y ≠ q →
      (pgt pos (flipSpin n s p q) x y ↔ pgt pos s x y)) := by
  let s' := flipSpin n s p q
  refine ⟨?_, fun k hkp hkq => ?_, fun x y hxp hxq hyp hyq => ?_⟩
  · dsimp [pgt, flipSpin]
    simp only [hpq.symm, ite_false, ite_true]
    have hlt := dPlus_lt (pos q) (pos p)
    omega
  · have hsp' : flipSpin n s p q p = s p - n := by dsimp [flipSpin]; simp
    have hsq' : flipSpin n s p q q = s q + n := by dsimp [flipSpin]; simp [hpq.symm]
    have hsk' : flipSpin n s p q k = s k := by dsimp [flipSpin]; simp [hkp, hkq]
    have hd_kp : (dPlus n (pos k) (pos p) : ℤ) + dPlus n (pos p) (pos k) = n := by
      exact_mod_cast dPlus_add_symm (pos.injective.ne hkp)
    have hd_qk : (dPlus n (pos q) (pos k) : ℤ) + dPlus n (pos k) (pos q) = n := by
      exact_mod_cast dPlus_add_symm (pos.injective.ne hkq.symm)
    have hneq_kp := pgt_ne_dPlus hs hkp
    have hneq_pk := pgt_ne_dPlus hs hkp.symm
    have hneq_qk := pgt_ne_dPlus hs hkq.symm
    have hneq_kq := pgt_ne_dPlus hs hkq
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [pgt]; rw [hsk', hsp']; constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h1 := hs.diff_le k q; omega
        · omega
      · rintro ⟨_, h2⟩
        omega
    · dsimp [pgt]; rw [hsp', hsk']
      have := hs.diff_le p k
      have hpos : 0 < dPlus n (pos p) (pos k) := dPlus_pos_of_ne (pos.injective.ne hkp.symm)
      omega
    · dsimp [pgt]
      rw [hsq', hsk']
      have hdpk := hs.diff_le p k
      constructor
      · intro h
        refine ⟨?_, ?_⟩ <;> omega
      · rintro ⟨h1, _⟩
        omega
    · dsimp [pgt]; rw [hsk', hsq']
      have := hs.diff_le k q
      have hpos : 0 < dPlus n (pos k) (pos q) := dPlus_pos_of_ne (pos.injective.ne hkq)
      omega
  · dsimp [pgt, flipSpin]
    simp [hxp, hxq, hyp, hyq]

private def nextV {n : ℕ} (x : Fin n) : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ x.pos⟩
private def prevV {n : ℕ} (x : Fin n) : Fin n := ⟨(x.val + n - 1) % n, Nat.mod_lt _ x.pos⟩

private lemma nextV_val_eq {n : ℕ} (x : Fin n) :
    (nextV x).val = if x.val + 1 = n then 0 else x.val + 1 := by
  dsimp [nextV]
  have hx := x.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma prevV_val_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    (prevV x).val = if x.val = 0 then n - 1 else x.val - 1 := by
  dsimp [prevV]
  have hx := x.isLt
  split_ifs with h
  · rw [h, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have ha : x.val + n - 1 = (x.val - 1) + n := by omega
    rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma nextV_prevV {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : nextV (prevV x) = x := by
  apply Fin.ext
  rw [nextV_val_eq, prevV_val_eq hn]
  have hx := x.isLt
  split_ifs <;> omega

private lemma prevV_nextV {n : ℕ} (hn : 2 ≤ n) (x : Fin n) : prevV (nextV x) = x := by
  apply Fin.ext
  rw [prevV_val_eq hn, nextV_val_eq]
  have hx := x.isLt
  by_cases hm : x.val + 1 = n
  · simp [hm]; omega
  · simp [hm]

private lemma nextV_val_mod2 {n : ℕ} (heven : Even n) (x : Fin n) :
    (nextV x).val % 2 = (x.val + 1) % 2 := by
  rcases heven with ⟨m, rfl⟩
  rw [nextV_val_eq]
  split_ifs <;> omega

private lemma prevV_val_mod2 {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (x : Fin n) :
    (prevV x).val % 2 = (x.val + 1) % 2 := by
  rcases heven with ⟨m, rfl⟩
  rw [prevV_val_eq hn]
  have hx := x.isLt
  split_ifs <;> omega

private def swapRight {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (x : Fin n) : Prop :=
  (x.val + t + off.val) % 2 = 0 ∧ 1 < s (pos⁻¹ x) - s (pos⁻¹ (nextV x))

private instance instDecidableSwapRight {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) : DecidablePred (swapRight pos s t off) :=
  fun _ => instDecidableAnd

private def swapLeft {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (x : Fin n) : Prop :=
  swapRight pos s t off (prevV x)

private instance instDecidableSwapLeft {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) : DecidablePred (swapLeft pos s t off) :=
  fun x => instDecidableSwapRight pos s t off (prevV x)

private lemma not_swapRight_and_swapLeft {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (x : Fin n) :
    ¬ (swapRight pos s t off x ∧ swapLeft pos s t off x) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  have hm := prevV_val_mod2 heven hn x
  omega

private def stepFun {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (x : Fin n) : Fin n :=
  if swapRight pos s t off x then nextV x
  else if swapLeft pos s t off x then prevV x
  else x

private lemma stepFun_invol {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (x : Fin n) :
    stepFun pos s t off (stepFun pos s t off x) = x := by
  dsimp [stepFun]
  by_cases hR : swapRight pos s t off x
  · simp only [hR, ite_true]
    have hnxR : ¬ swapRight pos s t off (nextV x) := by
      intro h
      have h1 := hR.1
      have h2 := h.1
      have hm := nextV_val_mod2 heven x
      omega
    have hnxL : swapLeft pos s t off (nextV x) := by
      dsimp [swapLeft]
      rw [prevV_nextV hn x]
      exact hR
    simp only [hnxR, ite_false, hnxL, ite_true, prevV_nextV hn x]
  · simp only [hR, ite_false]
    by_cases hL : swapLeft pos s t off x
    · simp only [hL, ite_true]
      have hpxR : swapRight pos s t off (prevV x) := hL
      simp only [hpxR, ite_true, nextV_prevV hn x]
    · simp only [hL, ite_false, hR]

private def stepTau {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) : Equiv.Perm (Fin n) :=
  ⟨stepFun pos s t off, stepFun pos s t off,
   stepFun_invol heven hn pos s t off, stepFun_invol heven hn pos s t off⟩

private lemma stepTau_isMatchingStep {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) :
    IsMatchingStep (stepTau heven hn pos s t off) := by
  refine ⟨fun i => stepFun_invol heven hn pos s t off i, fun i => ?_⟩
  change (stepFun pos s t off i).val = i.val ∨
    (stepFun pos s t off i).val = (i.val + 1) % n ∨
    ((stepFun pos s t off i).val + 1) % n = i.val
  dsimp [stepFun]
  split_ifs with hR hL
  · right; left; rfl
  · right; right
    exact congrArg Fin.val (nextV_prevV hn i)
  · left; rfl

private def stepS {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (p : Fin n) : ℤ :=
  if swapRight pos s t off (pos p) then s p - 1
  else if swapLeft pos s t off (pos p) then s p + 1
  else s p

private lemma stepS_preserves_valid {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ} (hs : ValidState n π pos s)
    (t : ℕ) (off : Fin 2) :
    ValidState n π (stepTau heven hn pos s t off * pos) (stepS pos s t off) := by
  let pos' := stepTau heven hn pos s t off * pos
  let s' := stepS pos s t off
  refine ⟨⟨?_, fun p => ?_, fun p => ?_, fun p => ?_⟩, fun p q => ?_⟩
  · have hterm : ∀ p : Fin n, s' p = s p -
        (if swapRight pos s t off (pos p) then (1 : ℤ) else 0) +
        (if swapLeft pos s t off (pos p) then (1 : ℤ) else 0) := by
      intro p
      dsimp [s', stepS]
      by_cases hR : swapRight pos s t off (pos p)
      · have hL : ¬ swapLeft pos s t off (pos p) :=
          fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos p) ⟨hR, h⟩
        simp [hR, hL]
      · by_cases hL : swapLeft pos s t off (pos p)
        · simp [hR, hL]
        · simp [hR, hL]
    let e : Fin n ≃ Fin n :=
      { toFun := fun p => pos⁻¹ (nextV (pos p))
        invFun := fun q => pos⁻¹ (prevV (pos q))
        left_inv := fun p => by simp [prevV_nextV hn]
        right_inv := fun q => by simp [nextV_prevV hn] }
    have hmatch : ∑ p : Fin n, (if swapRight pos s t off (pos p) then (1 : ℤ) else 0) =
        ∑ q : Fin n, (if swapLeft pos s t off (pos q) then (1 : ℤ) else 0) := by
      refine Finset.sum_bij (fun p _ => e p) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => e.injective h)
        (fun q _ => ⟨e.symm q, Finset.mem_univ _, by simp⟩) (fun p _ => ?_)
      have heq : pos (e p) = nextV (pos p) := by simp [e]
      rw [heq]
      dsimp [swapLeft]
      simp [prevV_nextV hn (pos p)]
    calc ∑ p : Fin n, s' p
        = ∑ p : Fin n, (s p - (if swapRight pos s t off (pos p) then (1 : ℤ) else 0) +
            (if swapLeft pos s t off (pos p) then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun p _ => hterm p
      _ = (∑ p : Fin n, s p) -
            (∑ p : Fin n, if swapRight pos s t off (pos p) then (1 : ℤ) else 0) +
            (∑ p : Fin n, if swapLeft pos s t off (pos p) then (1 : ℤ) else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 := by
          rw [hs.sum_zero, hmatch]
          ring
  · have hmod := hs.mod_eq p
    have hpos' : pos' p = stepFun pos s t off (pos p) := rfl
    rw [hpos']
    dsimp [s', stepS, stepFun]
    by_cases hR : swapRight pos s t off (pos p)
    · simp only [hR, ite_true]
      dsimp [nextV, Int.ModEq] at hmod ⊢
      have h1 : (((pos p).val + 1) % n : ℤ) ≡ ((pos p).val : ℤ) + 1 [ZMOD n] := by
        dsimp [Int.ModEq]; simp
      have h2 := h1.add (Int.ModEq.refl (s p - 1))
      have ha : ((pos p).val : ℤ) + 1 + (s p - 1) = (pos p).val + s p := by ring
      rw [ha] at h2
      exact h2.trans hmod
    · simp only [hR, ite_false]
      by_cases hL : swapLeft pos s t off (pos p)
      · simp only [hL, ite_true]
        dsimp [Int.ModEq] at hmod ⊢
        have hlt := (pos p).isLt
        have hveq : ((prevV (pos p)).val : ℤ) ≡ ((pos p).val : ℤ) - 1 [ZMOD n] := by
          rw [prevV_val_eq hn]
          split_ifs with hz
          · dsimp [Int.ModEq]
            have h0 : ((pos p).val : ℤ) = 0 := by exact_mod_cast hz
            have h1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
            have h2 : (n : ℤ) - 1 = (-1 : ℤ) + 1 * (n : ℤ) := by ring
            rw [h0, h1, h2, Int.add_mul_emod_self_right]
            have h3 : (0 : ℤ) - 1 = -1 := by ring
            rw [h3]
          · have h1 : (((pos p).val - 1 : ℕ) : ℤ) = (pos p).val - 1 := by omega
            rw [h1]
        have h2 := hveq.add (Int.ModEq.refl (s p + 1))
        have ha : ((pos p).val : ℤ) - 1 + (s p + 1) = (pos p).val + s p := by ring
        rw [ha] at h2
        exact h2.trans hmod
      · simp only [hL, ite_false]
        exact hmod
  · have hlb := hs.neg_lt p
    dsimp [s', stepS]
    by_cases hR : swapRight pos s t off (pos p)
    · simp only [hR, ite_true]
      have hlt := hR.2
      have hqb := hs.neg_lt (pos⁻¹ (nextV (pos p)))
      rw [Equiv.Perm.inv_def] at hlt hqb
      rw [Equiv.symm_apply_apply] at hlt
      omega
    · simp only [hR, ite_false]
      split_ifs <;> omega
  · have hub := hs.lt_pos p
    dsimp [s', stepS]
    by_cases hR : swapRight pos s t off (pos p)
    · simp only [hR, ite_true]
      omega
    · simp only [hR, ite_false]
      by_cases hL : swapLeft pos s t off (pos p)
      · simp only [hL, ite_true]
        have hlt := hL.2
        have hpb := hs.lt_pos (pos⁻¹ (prevV (pos p)))
        rw [Equiv.Perm.inv_def] at hlt hpb
        rw [nextV_prevV hn, Equiv.symm_apply_apply] at hlt
        omega
      · simp only [hL, ite_false]
        exact hub
  · have hin : ∀ r : Fin n, ∃ u v : Fin n, s u ≤ s' r ∧ s' r ≤ s v := by
      intro r
      dsimp [s', stepS]
      by_cases hR : swapRight pos s t off (pos r)
      · simp only [hR, ite_true]
        refine ⟨pos⁻¹ (nextV (pos r)), r, ?_, by omega⟩
        have hlt := hR.2
        rw [Equiv.Perm.inv_def] at *
        rw [Equiv.symm_apply_apply] at hlt
        omega
      · simp only [hR, ite_false]
        by_cases hL : swapLeft pos s t off (pos r)
        · simp only [hL, ite_true]
          refine ⟨r, pos⁻¹ (prevV (pos r)), by omega, ?_⟩
          have hlt := hL.2
          rw [Equiv.Perm.inv_def] at *
          rw [nextV_prevV hn, Equiv.symm_apply_apply] at hlt
          omega
        · simp only [hL, ite_false]
          exact ⟨r, r, le_rfl, le_rfl⟩
    obtain ⟨u, v, hu, hv⟩ := hin p
    obtain ⟨u2, v2, hu2, hv2⟩ := hin q
    have hdv := hs.diff_le v u2
    dsimp [s'] at hu hv hu2 hv2
    omega

private lemma nextV_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (nextV (n := n)) :=
  fun a b h => by
    have := congrArg prevV h
    simpa [prevV_nextV hn] using this

private lemma prevV_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (prevV (n := n)) :=
  fun a b h => by
    have := congrArg nextV h
    simpa [nextV_prevV hn] using this

private lemma dPlus_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) :
    dPlus n a b = 1 ↔ b = nextV a := by
  rw [dPlus_eq_ite]
  dsimp [nextV]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro h
    change b = nextV a
    apply Fin.ext
    rw [nextV_val_eq]
    split_ifs at h <;> split_ifs <;> omega
  · intro h
    change b = nextV a at h
    have hv := congrArg Fin.val h
    rw [nextV_val_eq] at hv
    split_ifs at hv <;> split_ifs <;> omega

private lemma dPlus_eq_two_imp {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (h : dPlus n a b = 2) :
    prevV b = nextV a := by
  rw [dPlus_eq_ite] at h
  apply Fin.ext
  rw [prevV_val_eq (by omega), nextV_val_eq]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs at * <;> omega

private lemma not_swapRight_nextV {n : ℕ} (heven : Even n) (pos : Equiv.Perm (Fin n))
    (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (x : Fin n) :
    ¬ (swapRight pos s t off x ∧ swapRight pos s t off (nextV x)) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  have hm := nextV_val_mod2 heven x
  omega

private lemma stepOE_pgt_iff {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ} (hs : ValidState n π pos s)
    (t : ℕ) (off : Fin 2) (p q : Fin n) :
    pgt (stepTau heven (by omega) pos s t off * pos) (stepS pos s t off) p q ↔
      pgt pos s p q ∧ ¬ (pos q = nextV (pos p) ∧ swapRight pos s t off (pos p)) := by
  have hn : 2 ≤ n := by omega
  let pos' := stepTau heven hn pos s t off * pos
  let s' := stepS pos s t off
  by_cases hpq : p = q
  · subst hpq
    simp [pgt_irrefl]
  have hpos_ne : pos p ≠ pos q := pos.injective.ne hpq
  have hpos'_ne : pos' p ≠ pos' q := pos'.injective.ne hpq
  have hd_pos : 0 < dPlus n (pos p) (pos q) := dPlus_pos_of_ne hpos_ne
  have hd'_pos : 0 < dPlus n (pos' p) (pos' q) := dPlus_pos_of_ne hpos'_ne
  have hd_lt := dPlus_lt (pos p) (pos q)
  have hd'_lt := dPlus_lt (pos' p) (pos' q)
  let dx : ℤ :=
    if swapRight pos s t off (pos p) then 1 else if swapLeft pos s t off (pos p) then -1 else 0
  let dy : ℤ :=
    if swapRight pos s t off (pos q) then 1 else if swapLeft pos s t off (pos q) then -1 else 0
  have hs'p : s' p = s p - dx := by
    dsimp [s', stepS, dx]
    by_cases hR : swapRight pos s t off (pos p)
    · simp [hR]
    · by_cases hL : swapLeft pos s t off (pos p) <;> simp [hR, hL]
  have hs'q : s' q = s q - dy := by
    dsimp [s', stepS, dy]
    by_cases hR : swapRight pos s t off (pos q)
    · simp [hR]
    · by_cases hL : swapLeft pos s t off (pos q) <;> simp [hR, hL]
  have hmod_step : ∀ r : Fin n, ((pos' r).val : ℤ) ≡ (pos r).val +
      (if swapRight pos s t off (pos r) then (1 : ℤ)
       else if swapLeft pos s t off (pos r) then -1 else 0) [ZMOD n] := by
    intro r
    have hpos' : pos' r = stepFun pos s t off (pos r) := rfl
    rw [hpos']
    dsimp [stepFun, Int.ModEq]
    by_cases hR : swapRight pos s t off (pos r)
    · simp only [hR, ite_true, nextV]
      simp
    · simp only [hR, ite_false]
      by_cases hL : swapLeft pos s t off (pos r)
      · simp only [hL, ite_true]
        rw [prevV_val_eq hn]
        have hlt := (pos r).isLt
        split_ifs with hz
        · have h0 : ((pos r).val : ℤ) = 0 := by exact_mod_cast hz
          have h1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
          have h2 : (n : ℤ) - 1 = (0 + -1 : ℤ) + 1 * (n : ℤ) := by ring
          rw [h0, h1, h2, Int.add_mul_emod_self_right]
        · have h1 : (((pos r).val - 1 : ℕ) : ℤ) = (pos r).val - 1 := by omega
          rw [h1, sub_eq_add_neg]
      · simp only [hL, ite_false, add_zero]
  by_cases hswR : pos q = nextV (pos p) ∧ swapRight pos s t off (pos p)
  · have hLp : ¬ swapLeft pos s t off (pos p) :=
      fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos p) ⟨hswR.2, h⟩
    have hLq : swapLeft pos s t off (pos q) := by
      dsimp [swapLeft]
      rw [hswR.1, prevV_nextV hn]
      exact hswR.2
    have hRq : ¬ swapRight pos s t off (pos q) :=
      fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos q) ⟨h, hLq⟩
    have hp' : pos' p = pos q := by
      change stepFun pos s t off (pos p) = pos q
      dsimp [stepFun]
      simp only [hswR.2, ite_true, hswR.1]
    have hq' : pos' q = pos p := by
      change stepFun pos s t off (pos q) = pos p
      dsimp [stepFun]
      simp only [hRq, ite_false, hLq, ite_true]
      rw [hswR.1, prevV_nextV hn]
    have hd1 : dPlus n (pos' p) (pos' q) = n - 1 := by
      rw [hp', hq']
      have hds := dPlus_add_symm hpos_ne
      have hd10 : dPlus n (pos p) (pos q) = 1 := (dPlus_eq_one_iff hn _ _).mpr hswR.1
      omega
    have hdx : dx = 1 := by dsimp [dx]; simp [hswR.2]
    have hdy : dy = -1 := by dsimp [dy]; simp [hRq, hLq]
    have hdiff := hs.diff_le p q
    change pgt pos' s' p q ↔
      pgt pos s p q ∧ ¬ (pos q = nextV (pos p) ∧ swapRight pos s t off (pos p))
    refine ⟨fun h => ?_, fun h => False.elim (h.2 hswR)⟩
    dsimp [pgt] at h
    rw [hd1, hs'p, hs'q, hdx, hdy] at h
    omega
  · simp only [hswR, not_false_eq_true, and_true]
    by_cases hswL : pos p = nextV (pos q) ∧ swapRight pos s t off (pos q)
    · have hlt := hswL.2.2
      rw [Equiv.Perm.inv_def] at hlt
      rw [← hswL.1, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hlt
      have hLq : ¬ swapLeft pos s t off (pos q) :=
        fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos q) ⟨hswL.2, h⟩
      have hLp : swapLeft pos s t off (pos p) := by
        dsimp [swapLeft]
        rw [hswL.1, prevV_nextV hn]
        exact hswL.2
      have hRp : ¬ swapRight pos s t off (pos p) :=
        fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos p) ⟨h, hLp⟩
      have hdx : dx = -1 := by dsimp [dx]; simp [hRp, hLp]
      have hdy : dy = 1 := by dsimp [dy]; simp [hswL.2]
      change pgt pos' s' p q ↔ pgt pos s p q
      dsimp [pgt]
      rw [hs'p, hs'q, hdx, hdy]
      constructor
      · intro h; omega
      · intro h; exfalso; omega
    · change pgt pos' s' p q ↔ pgt pos s p q
      have hdx_bnd : -1 ≤ dx ∧ dx ≤ 1 := by dsimp [dx]; split_ifs <;> omega
      have hdy_bnd : -1 ≤ dy ∧ dy ≤ 1 := by dsimp [dy]; split_ifs <;> omega
      have hd_lo : 1 ≤ (dPlus n (pos p) (pos q) : ℤ) + (dy - dx) := by
        by_cases hd1 : dPlus n (pos p) (pos q) = 1
        · have hnx := (dPlus_eq_one_iff hn (pos p) (pos q)).mp hd1
          have hnotR : ¬ swapRight pos s t off (pos p) := fun h => hswR ⟨hnx, h⟩
          have hnotL : ¬ swapLeft pos s t off (pos q) := by
            dsimp [swapLeft]; rw [hnx, prevV_nextV hn]; exact hnotR
          have hdx_le : dx ≤ 0 := by
            dsimp [dx]
            simp only [hnotR, ite_false]
            split_ifs <;> omega
          have hdy_ge : 0 ≤ dy := by
            dsimp [dy]
            by_cases hRq : swapRight pos s t off (pos q)
            · simp [hRq]
            · simp [hRq, hnotL]
          omega
        · by_cases hd2 : dPlus n (pos p) (pos q) = 2
          · have heq2 := dPlus_eq_two_imp (by omega) hd2
            have hnotboth :
                ¬ (swapRight pos s t off (pos p) ∧ swapLeft pos s t off (pos q)) := by
              rintro ⟨h1, h2⟩
              dsimp [swapLeft] at h2
              rw [heq2] at h2
              exact not_swapRight_nextV heven pos s t off (pos p) ⟨h1, h2⟩
            dsimp [dx, dy]
            by_cases hRp : swapRight pos s t off (pos p) <;>
              by_cases hLp : swapLeft pos s t off (pos p) <;>
              by_cases hRq : swapRight pos s t off (pos q) <;>
              by_cases hLq : swapLeft pos s t off (pos q) <;>
              simp [hRp, hLp, hRq, hLq] <;>
              first | exact False.elim (hnotboth ⟨hRp, hLq⟩) | omega
          · omega
      have hdsym := dPlus_add_symm hpos_ne
      have hd_hi : (dPlus n (pos p) (pos q) : ℤ) + (dy - dx) ≤ n - 1 := by
        by_cases hd1 : dPlus n (pos q) (pos p) = 1
        · have hnx := (dPlus_eq_one_iff hn (pos q) (pos p)).mp hd1
          have hnotR : ¬ swapRight pos s t off (pos q) := fun h => hswL ⟨hnx, h⟩
          have hnotL : ¬ swapLeft pos s t off (pos p) := by
            dsimp [swapLeft]; rw [hnx, prevV_nextV hn]; exact hnotR
          have hdy_le : dy ≤ 0 := by
            dsimp [dy]
            simp only [hnotR, ite_false]
            split_ifs <;> omega
          have hdx_ge : 0 ≤ dx := by
            dsimp [dx]
            by_cases hRp : swapRight pos s t off (pos p)
            · simp [hRp]
            · simp [hRp, hnotL]
          omega
        · by_cases hd2 : dPlus n (pos q) (pos p) = 2
          · have heq2 := dPlus_eq_two_imp (by omega) hd2
            have hnotboth :
                ¬ (swapRight pos s t off (pos q) ∧ swapLeft pos s t off (pos p)) := by
              rintro ⟨h1, h2⟩
              dsimp [swapLeft] at h2
              rw [heq2] at h2
              exact not_swapRight_nextV heven pos s t off (pos q) ⟨h1, h2⟩
            dsimp [dx, dy]
            by_cases hRp : swapRight pos s t off (pos p) <;>
              by_cases hLp : swapLeft pos s t off (pos p) <;>
              by_cases hRq : swapRight pos s t off (pos q) <;>
              by_cases hLq : swapLeft pos s t off (pos q) <;>
              simp [hRp, hLp, hRq, hLq] <;>
              first | exact False.elim (hnotboth ⟨hRq, hLp⟩) | omega
          · omega
      have hmod_d : (dPlus n (pos' p) (pos' q) : ℤ) ≡
          (dPlus n (pos p) (pos q) : ℤ) + (dy - dx) [ZMOD n] := by
        have hmp : ((pos' p).val : ℤ) ≡ (pos p).val + dx [ZMOD n] := hmod_step p
        have hmq : ((pos' q).val : ℤ) ≡ (pos q).val + dy [ZMOD n] := hmod_step q
        have hd'_mod := dPlus_modEq (pos' p) (pos' q)
        have hd_mod := dPlus_modEq (pos p) (pos q)
        have hA := ((hmp.symm).add_right (dPlus n (pos' p) (pos' q) : ℤ)).trans
          (hd'_mod.trans hmq)
        have hB := hd_mod.add_right (dy - dx)
        have hC := hA.sub hB
        have hL : ((pos p).val : ℤ) + dx + (dPlus n (pos' p) (pos' q) : ℤ) -
            (((pos p).val : ℤ) + (dPlus n (pos p) (pos q) : ℤ) + (dy - dx)) =
            ((dPlus n (pos' p) (pos' q) : ℤ) - ((dPlus n (pos p) (pos q) : ℤ) + (dy - dx))) +
              dx := by ring
        have hR : ((pos q).val : ℤ) + dy - ((pos q).val + (dy - dx)) = dx := by ring
        rw [hL, hR] at hC
        have hZ : (dPlus n (pos' p) (pos' q) : ℤ) -
            ((dPlus n (pos p) (pos q) : ℤ) + (dy - dx)) ≡ 0 [ZMOD n] := by
          have := hC.sub_right dx
          simpa [add_sub_cancel_right, sub_self] using this
        have hW := hZ.add_right ((dPlus n (pos p) (pos q) : ℤ) + (dy - dx))
        simpa [sub_add_cancel, zero_add] using hW
      dsimp [Int.ModEq] at hmod_d
      rw [Int.emod_eq_of_lt (by omega) (by omega),
        Int.emod_eq_of_lt (by omega) (by omega)] at hmod_d
      dsimp [pgt]
      rw [hmod_d, hs'p, hs'q]
      constructor <;> intro h <;> omega

private def oePair {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) : ℕ → Equiv.Perm (Fin n) × (Fin n → ℤ)
  | 0 => (pos0, s0)
  | t + 1 =>
    let cur := oePair heven hn off pos0 s0 t
    (stepTau heven hn cur.1 cur.2 t off * cur.1, stepS cur.1 cur.2 t off)

private def oeList {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) : ℕ → List (Equiv.Perm (Fin n))
  | 0 => []
  | t + 1 =>
    let cur := oePair heven hn off pos0 s0 t
    stepTau heven hn cur.1 cur.2 t off :: oeList heven hn off pos0 s0 t

private lemma oePair_valid {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    {π pos0 : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π pos0 s0) (t : ℕ) :
    ValidState n π (oePair heven hn off pos0 s0 t).1 (oePair heven hn off pos0 s0 t).2 := by
  induction t with
  | zero => exact hs0
  | succ t ih => exact stepS_preserves_valid heven hn ih t off

private lemma oeList_length {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) (k : ℕ) :
    (oeList heven hn off pos0 s0 k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oeList, ih]

private lemma oeList_matching {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) (k : ℕ) :
    ∀ τ ∈ oeList heven hn off pos0 s0 k, IsMatchingStep τ := by
  induction k with
  | zero => intro τ h; simp [oeList] at h
  | succ k ih =>
    intro τ h
    simp only [oeList, List.mem_cons] at h
    rcases h with rfl | h
    · exact stepTau_isMatchingStep heven hn _ _ k off
    · exact ih τ h

private lemma oeList_prod {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) (k : ℕ) :
    (oeList heven hn off pos0 s0 k).prod * pos0 = (oePair heven hn off pos0 s0 k).1 := by
  induction k with
  | zero => simp [oeList, oePair]
  | succ k ih =>
    change (stepTau heven hn _ _ k off :: oeList heven hn off pos0 s0 k).prod * pos0 = _
    rw [List.prod_cons, mul_assoc, ih]
    rfl

private lemma routableIn_of_oe_done {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0) (k : ℕ)
    (hdone : ∀ p q : Fin n,
      ¬ pgt (oePair heven hn off 1 s0 k).1 (oePair heven hn off 1 s0 k).2 p q) :
    RoutableIn k π := by
  refine ⟨oeList heven hn off 1 s0 k, by rw [oeList_length],
    oeList_matching heven hn off 1 s0 k, ?_⟩
  have h1 := oeList_prod heven hn off 1 s0 k
  rw [mul_one] at h1
  rw [h1]
  exact incomp_all_eq_dest (oePair_valid heven hn off hs0 k) hdone

private def revV {n : ℕ} (x : Fin n) : Fin n :=
  ⟨(n - x.val) % n, Nat.mod_lt _ x.pos⟩

private lemma revV_val_eq {n : ℕ} (x : Fin n) :
    (revV x).val = if x.val = 0 then 0 else n - x.val := by
  dsimp [revV]
  have hx := x.isLt
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma revV_revV {n : ℕ} (x : Fin n) : revV (revV x) = x := by
  apply Fin.ext
  rw [revV_val_eq, revV_val_eq]
  have hx := x.isLt
  split_ifs <;> omega

private lemma revV_inj {n : ℕ} : Function.Injective (revV (n := n)) :=
  fun a b h => by
    have := congrArg revV h
    simpa [revV_revV] using this

private lemma revV_nextV {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    revV (nextV x) = prevV (revV x) := by
  apply Fin.ext
  have hx := x.isLt
  by_cases hx0 : x.val = 0
  · have h1 : (nextV x).val = 1 := by rw [nextV_val_eq]; split_ifs <;> omega
    rw [revV_val_eq, prevV_val_eq hn, revV_val_eq]
    have hrv : (if x.val = 0 then 0 else n - x.val) = 0 := by simp [hx0]
    simp [hx0, h1]
  · by_cases hx1 : x.val + 1 = n
    · have h1 : (nextV x).val = 0 := by rw [nextV_val_eq]; simp [hx1]
      have hrv : (revV x).val = 1 := by rw [revV_val_eq]; simp [hx0]; omega
      rw [revV_val_eq, prevV_val_eq hn, hrv, h1]
      simp
    · have h1 : (nextV x).val = x.val + 1 := by rw [nextV_val_eq]; simp [hx1]
      rw [revV_val_eq, prevV_val_eq hn, revV_val_eq]
      have h2 : (if x.val = 0 then 0 else n - x.val) = n - x.val := by simp [hx0]
      have h4 : n - x.val ≠ 0 := by omega
      simp [h1, h2, h4]; omega

private lemma revV_prevV {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    revV (prevV x) = nextV (revV x) := by
  have h1 := congrArg nextV (revV_nextV hn (prevV x))
  rw [nextV_prevV hn, nextV_prevV hn] at h1
  exact h1.symm

private lemma revV_dPlus {n : ℕ} (a b : Fin n) : dPlus n (revV b) (revV a) = dPlus n a b := by
  rw [dPlus_eq_ite, dPlus_eq_ite, revV_val_eq, revV_val_eq]
  have ha := a.isLt
  have hb := b.isLt
  split_ifs <;> omega

private def revEquiv (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  ⟨revV, revV, revV_revV, revV_revV⟩

private def revPerm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  revEquiv n * σ * revEquiv n

private lemma revPerm_apply {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    revPerm σ x = revV (σ (revV x)) := rfl

private lemma revPerm_revPerm {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    revPerm (revPerm σ) = σ := by
  ext x
  simp [revPerm_apply, revV_revV]

private lemma revPerm_one {n : ℕ} [NeZero n] : revPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  simp [revPerm_apply, revV_revV]

private lemma revPerm_mul {n : ℕ} [NeZero n] (σ τ : Equiv.Perm (Fin n)) :
    revPerm (σ * τ) = revPerm σ * revPerm τ := by
  ext x
  simp [revPerm_apply, revV_revV]

private lemma revPerm_isMatchingStep {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {τ : Equiv.Perm (Fin n)} (h : IsMatchingStep τ) : IsMatchingStep (revPerm τ) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp [revPerm_apply, revV_revV, h.1]
  · have hstep := h.2 (revV i)
    rcases hstep with h0 | h1 | h2
    · left
      rw [revPerm_apply, Fin.ext h0, revV_revV]
    · right; right
      have hv : revV (nextV (revV i)) = prevV i := by rw [revV_nextV hn, revV_revV]
      have heq : τ (revV i) = nextV (revV i) := by
        apply Fin.ext
        dsimp [nextV]
        exact h1
      rw [revPerm_apply, heq, revV_nextV hn, revV_revV]
      exact congrArg Fin.val (nextV_prevV hn i)
    · right; left
      have heq : nextV (τ (revV i)) = revV i := by
        apply Fin.ext
        rw [nextV_val_eq]
        have hi := (τ (revV i)).isLt
        split_ifs with hlt
        · rw [hlt, Nat.mod_self] at h2; exact h2
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; exact h2
      have htau : τ (revV i) = prevV (revV i) := by
        calc τ (revV i) = prevV (nextV (τ (revV i))) := (prevV_nextV hn _).symm
          _ = prevV (revV i) := by rw [heq]
      rw [revPerm_apply, htau, revV_prevV hn, revV_revV]
      rfl

private lemma routableIn_revPerm {n : ℕ} (hn : 2 ≤ n) [NeZero n] {k : ℕ}
    {π : Equiv.Perm (Fin n)} (h : RoutableIn k (revPerm π)) : RoutableIn k π := by
  rcases h with ⟨l, hlen, hm, hprod⟩
  refine ⟨l.map revPerm, by simpa using hlen, fun τ hmem => ?_, ?_⟩
  · rcases List.mem_map.mp hmem with ⟨σ, hσ, rfl⟩
    exact revPerm_isMatchingStep hn (hm σ hσ)
  · have hmap : ∀ lst : List (Equiv.Perm (Fin n)),
        (lst.map revPerm).prod = revPerm lst.prod := by
      intro lst
      induction lst with
      | nil => simp [revPerm_one]
      | cons a t ih => simp [revPerm_mul, ih]
    rw [hmap, hprod, revPerm_revPerm]

private def revSpin {n : ℕ} (s : Fin n → ℤ) (p : Fin n) : ℤ :=
  -s (revV p)

private lemma rev_valid {n : ℕ} [NeZero n] {π pos : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π pos s) : ValidState n (revPerm π) (revPerm pos) (revSpin s) := by
  refine ⟨⟨?_, fun p => ?_, fun p => ?_, fun p => ?_⟩, fun p q => ?_⟩
  · dsimp [revSpin]
    have hsum : ∑ p : Fin n, (-s (revV p)) = -∑ p : Fin n, s (revV p) := by
      rw [Finset.sum_neg_distrib]
    have hcomp : ∑ p : Fin n, s (revV p) = ∑ p : Fin n, s p :=
      Equiv.sum_comp (revEquiv n) s
    rw [hsum, hcomp, hs.sum_zero, neg_zero]
  · have hmod := hs.mod_eq (revV p)
    dsimp [revPerm_apply, revSpin, Int.ModEq] at *
    have hpos : ∀ x : Fin n, ((revV x).val : ℤ) ≡ -((x.val : ℤ)) [ZMOD n] := by
      intro x
      rw [revV_val_eq]
      split_ifs with hx
      · rw [hx]; simp
      · dsimp [Int.ModEq]
        have h1 : (((n - x.val : ℕ) : ℤ)) = -(x.val : ℤ) + 1 * (n : ℤ) := by
          have := x.isLt; omega
        rw [h1, Int.add_mul_emod_self_right]
    have h1 := (hpos (pos (revV p))).add_right (-s (revV p))
    have h2 := hpos (π (revV p))
    have hneg : -(((pos (revV p)).val : ℤ) + s (revV p)) ≡
        -((π (revV p)).val : ℤ) [ZMOD n] :=
      Int.ModEq.neg hmod
    have h1' : ((revV (pos (revV p))).val : ℤ) + (-s (revV p)) ≡
        -(((pos (revV p)).val : ℤ) + s (revV p)) [ZMOD n] := by
      have ha : -(pos (revV p)).val + (-s (revV p)) = -((pos (revV p)).val + s (revV p)) := by
        ring
      rwa [ha] at h1
    exact h1'.trans (hneg.trans h2.symm)
  · dsimp [revSpin]; have := hs.lt_pos (revV p); omega
  · dsimp [revSpin]; have := hs.neg_lt (revV p); omega
  · dsimp [revSpin]; have := hs.diff_le (revV q) (revV p); omega

private lemma rev_pgt_iff {n : ℕ} [NeZero n] (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (p q : Fin n) :
    pgt (revPerm pos) (revSpin s) p q ↔ pgt pos s (revV q) (revV p) := by
  dsimp [pgt, revPerm_apply, revSpin]
  rw [revV_dPlus]
  constructor <;> intro h <;> omega

private lemma revV_val_mod2 {n : ℕ} (heven : Even n) (x : Fin n) :
    (revV x).val % 2 = x.val % 2 := by
  rcases heven with ⟨m, rfl⟩
  rw [revV_val_eq]
  have hx := x.isLt
  split_ifs <;> omega

private def flipOff (off : Fin 2) : Fin 2 := ⟨(off.val + 1) % 2, Nat.mod_lt _ (by omega)⟩

private lemma rev_swapRight_iff {n : ℕ} (heven : Even n) (hn : 2 ≤ n) [NeZero n]
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (x : Fin n) :
    swapRight (revPerm pos) (revSpin s) t (flipOff off) x ↔
      swapRight pos s t off (prevV (revV x)) := by
  dsimp [swapRight, revPerm_apply, revSpin, flipOff]
  have hm1 := revV_val_mod2 heven x
  have hm2 := prevV_val_mod2 heven hn (revV x)
  have hinv : ∀ z : Fin n, (revPerm pos)⁻¹ z = revV (pos⁻¹ (revV z)) := by
    intro z
    rw [Equiv.Perm.inv_def]
    apply (revPerm pos).injective
    simp [Equiv.Perm.inv_def, revPerm_apply, revV_revV]
  simp only [Equiv.Perm.inv_def] at hinv ⊢
  change ((x.val + t + (off.val + 1) % 2) % 2 = 0 ∧
      1 < -s (revV ((revPerm pos).symm x)) - -s (revV ((revPerm pos).symm (nextV x)))) ↔
    ((prevV (revV x)).val + t + off.val) % 2 = 0 ∧
      1 < s (pos.symm (prevV (revV x))) - s (pos.symm (nextV (prevV (revV x))))
  rw [hinv x, hinv (nextV x), revV_revV, revV_revV, revV_nextV hn, nextV_prevV hn]
  have ho := off.isLt
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> omega

private lemma rev_swapLeft_iff {n : ℕ} (heven : Even n) (hn : 2 ≤ n) [NeZero n]
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (x : Fin n) :
    swapLeft (revPerm pos) (revSpin s) t (flipOff off) x ↔
      swapRight pos s t off (revV x) := by
  dsimp [swapLeft]
  rw [rev_swapRight_iff heven hn pos s t off (prevV x), revV_prevV hn, prevV_nextV hn]

private lemma rev_oePair {n : ℕ} (heven : Even n) (hn : 2 ≤ n) [NeZero n]
    (off : Fin 2) (pos0 : Equiv.Perm (Fin n)) (s0 : Fin n → ℤ) (t : ℕ) :
    oePair heven hn (flipOff off) (revPerm pos0) (revSpin s0) t =
      (revPerm (oePair heven hn off pos0 s0 t).1, revSpin (oePair heven hn off pos0 s0 t).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [oePair]
    rw [ih]
    dsimp only
    set pos := (oePair heven hn off pos0 s0 t).1
    set s := (oePair heven hn off pos0 s0 t).2
    ext1
    · apply Equiv.Perm.ext
      intro p
      change stepFun (revPerm pos) (revSpin s) t (flipOff off) (revV (pos (revV p))) =
        revV (stepFun pos s t off (pos (revV p)))
      set x := revV (pos (revV p))
      have hRx : pos (revV p) = revV x := by simp [x, revV_revV]
      rw [hRx]
      dsimp [stepFun]
      simp only [rev_swapRight_iff heven hn, rev_swapLeft_iff heven hn]
      by_cases hL : swapLeft pos s t off (revV x)
      · have hR : ¬ swapRight pos s t off (revV x) :=
          fun h => not_swapRight_and_swapLeft heven hn pos s t off (revV x) ⟨h, hL⟩
        have hLp : swapRight pos s t off (prevV (revV x)) := hL
        simp only [hL, hLp, hR, ite_true, ite_false]
        rw [revV_prevV hn, revV_revV]
      · by_cases hR : swapRight pos s t off (revV x)
        · have hLp : ¬ swapRight pos s t off (prevV (revV x)) :=
            fun h => not_swapRight_and_swapLeft heven hn pos s t off (revV x) ⟨hR, h⟩
          simp only [hL, hLp, hR, ite_true, ite_false]
          rw [revV_nextV hn, revV_revV]
        · have hLp : ¬ swapRight pos s t off (prevV (revV x)) := hL
          simp only [hL, hLp, hR, ite_false, revV_revV]
    · funext p
      dsimp [stepS, revSpin]
      simp only [revPerm_apply, rev_swapRight_iff heven hn, rev_swapLeft_iff heven hn, revV_revV]
      by_cases hR : swapRight pos s t off (pos (revV p))
      · have hL : ¬ swapLeft pos s t off (pos (revV p)) :=
          fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos (revV p)) ⟨hR, h⟩
        have hLp : ¬ swapRight pos s t off (prevV (pos (revV p))) := hL
        simp only [hR, hL, hLp, ite_true, ite_false]; ring
      · by_cases hL : swapLeft pos s t off (pos (revV p))
        · have hLp : swapRight pos s t off (prevV (pos (revV p))) := hL
          simp only [hR, hL, hLp, ite_true, ite_false]; ring
        · have hLp : ¬ swapRight pos s t off (prevV (pos (revV p))) := hL
          simp only [hR, hL, hLp, ite_false]

private def stepDelta {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (p : Fin n) : ℤ :=
  if swapRight pos s t off (pos p) then 1 else if swapLeft pos s t off (pos p) then -1 else 0

private lemma stepS_eq_sub_delta {n : ℕ} (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ)
    (t : ℕ) (off : Fin 2) (p : Fin n) :
    stepS pos s t off p = s p - stepDelta pos s t off p := by
  dsimp [stepS, stepDelta]
  split_ifs <;> ring

private lemma stepPos_modEq_add_delta {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (pos : Equiv.Perm (Fin n)) (s : Fin n → ℤ) (t : ℕ) (off : Fin 2) (p : Fin n) :
    (((stepTau heven hn pos s t off * pos) p).val : ℤ) ≡
      (pos p).val + stepDelta pos s t off p [ZMOD n] := by
  have hpos' : (stepTau heven hn pos s t off * pos) p = stepFun pos s t off (pos p) := rfl
  rw [hpos']
  dsimp [stepFun, stepDelta, Int.ModEq]
  by_cases hR : swapRight pos s t off (pos p)
  · simp only [hR, ite_true, nextV]
    simp
  · simp only [hR, ite_false]
    by_cases hL : swapLeft pos s t off (pos p)
    · simp only [hL, ite_true]
      rw [prevV_val_eq hn]
      have hlt := (pos p).isLt
      split_ifs with hz
      · have h0 : ((pos p).val : ℤ) = 0 := by exact_mod_cast hz
        have h1 : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
        have h2 : (n : ℤ) - 1 = (0 + -1 : ℤ) + 1 * (n : ℤ) := by ring
        rw [h0, h1, h2, Int.add_mul_emod_self_right]
      · have h1 : (((pos p).val - 1 : ℕ) : ℤ) = (pos p).val - 1 := by omega
        rw [h1, sub_eq_add_neg]
    · simp only [hL, ite_false, add_zero]

private def lpos {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) : ℕ → Fin n → ℤ
  | 0, p => (dPlus n a p : ℤ)
  | t + 1, p =>
    let cur := oePair heven hn off 1 s0 t
    lpos heven hn off s0 a t p + stepDelta cur.1 cur.2 t off p

private lemma lpos_modEq {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) (p : Fin n) :
    (((oePair heven hn off 1 s0 t).1 p).val : ℤ) ≡
      (a.val : ℤ) + lpos heven hn off s0 a t p [ZMOD n] := by
  induction t with
  | zero =>
    simp only [oePair, Equiv.Perm.one_apply, lpos]
    exact (dPlus_modEq a p).symm
  | succ t ih =>
    simp only [oePair, lpos]
    have hstep := stepPos_modEq_add_delta heven hn
      (oePair heven hn off 1 s0 t).1 (oePair heven hn off 1 s0 t).2 t off p
    have ih' := ih.add_right (stepDelta (oePair heven hn off 1 s0 t).1
      (oePair heven hn off 1 s0 t).2 t off p)
    have h1 := hstep.trans ih'
    simpa [add_assoc] using h1

private lemma even_modEq_mod2 {n : ℕ} (heven : Even n) {x y : ℤ} (h : x ≡ y [ZMOD n]) :
    x % 2 = y % 2 := by
  rcases heven with ⟨m, rfl⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have h2 : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
  have hy : y - x = 2 * ((m : ℤ) * k) := by rw [hk, h2]; ring
  omega

private lemma lpos_mod2_eq {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) (p : Fin n) :
    (((oePair heven hn off 1 s0 t).1 p).val : ℤ) % 2 =
      ((a.val : ℤ) + lpos heven hn off s0 a t p) % 2 :=
  even_modEq_mod2 heven (lpos_modEq heven hn off s0 a t p)

private lemma lpos_add_s_eq {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) (p : Fin n) :
    lpos heven hn off s0 a t p + (oePair heven hn off 1 s0 t).2 p =
      (dPlus n a p : ℤ) + s0 p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [oePair, lpos]
    rw [stepS_eq_sub_delta]
    linarith

private lemma lpos_sub_a_eq_dPlus {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a p : Fin n) (t : ℕ)
    (hpgt : pgt (oePair heven (by omega) off 1 s0 t).1
      (oePair heven (by omega) off 1 s0 t).2 a p) :
    1 ≤ lpos heven (by omega) off s0 a t p - lpos heven (by omega) off s0 a t a ∧
      lpos heven (by omega) off s0 a t p - lpos heven (by omega) off s0 a t a ≤ n - 1 ∧
      lpos heven (by omega) off s0 a t p - lpos heven (by omega) off s0 a t a =
        dPlus n ((oePair heven (by omega) off 1 s0 t).1 a)
          ((oePair heven (by omega) off 1 s0 t).1 p) := by
  let hn : 2 ≤ n := by omega
  induction t with
  | zero =>
    simp only [oePair, Equiv.Perm.one_apply, lpos, dPlus_self, Nat.cast_zero, sub_zero]
    have hpgt0 : pgt 1 s0 a p := hpgt
    have hap : a ≠ p := fun h => by subst h; exact pgt_irrefl 1 s0 a hpgt0
    have hd_pos := dPlus_pos_of_ne hap
    have hd_lt := dPlus_lt a p
    refine ⟨by omega, by omega, trivial⟩
  | succ t ih =>
    let pos := (oePair heven hn off 1 s0 t).1
    let s := (oePair heven hn off 1 s0 t).2
    have hval := oePair_valid heven hn off hs0 t
    have hstep := (stepOE_pgt_iff heven hn6 hval t off a p).mp hpgt
    obtain ⟨hlo, hhi, heqd⟩ := ih hstep.1
    let pos' := (oePair heven hn off 1 s0 (t + 1)).1
    have hap : a ≠ p := fun h => by subst h; exact pgt_irrefl pos s a hstep.1
    have hne' : pos' a ≠ pos' p := pos'.injective.ne hap
    have hd'_pos := dPlus_pos_of_ne hne'
    have hd'_lt := dPlus_lt (pos' a) (pos' p)
    have hda : -1 ≤ stepDelta pos s t off a ∧ stepDelta pos s t off a ≤ 1 := by
      dsimp [stepDelta]; split_ifs <;> omega
    have hdp : -1 ≤ stepDelta pos s t off p ∧ stepDelta pos s t off p ≤ 1 := by
      dsimp [stepDelta]; split_ifs <;> omega
    have hmod_a := lpos_modEq heven hn off s0 a (t + 1) a
    have hmod_p := lpos_modEq heven hn off s0 a (t + 1) p
    have hmod_d := dPlus_modEq (pos' a) (pos' p)
    have hmod_diff : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a ≡
        (dPlus n (pos' a) (pos' p) : ℤ) [ZMOD n] := by
      have h1 := hmod_p.sub hmod_a
      have h2 : ((pos' p).val : ℤ) - (pos' a).val ≡
          (dPlus n (pos' a) (pos' p) : ℤ) [ZMOD n] := by
        have hsub := hmod_d.symm.sub_right ((pos' a).val : ℤ)
        simpa [add_sub_cancel_left] using hsub
      have h3 : (a.val : ℤ) + lpos heven hn off s0 a (t + 1) p -
          ((a.val : ℤ) + lpos heven hn off s0 a (t + 1) a) =
          lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a := by ring
      rw [h3] at h1
      exact h1.symm.trans h2
    have hl_step : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a =
        (lpos heven hn off s0 a t p - lpos heven hn off s0 a t a) +
          (stepDelta pos s t off p - stepDelta pos s t off a) := by
      simp only [lpos]; ring
    have heqd' : lpos heven hn off s0 a t p - lpos heven hn off s0 a t a =
        (dPlus n (pos a) (pos p) : ℤ) := heqd
    have hno_neg1 : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a ≠ -1 := by
      intro hm1
      have h1 : dPlus n (pos a) (pos p) = 1 := by omega
      have h2 : stepDelta pos s t off a = 1 := by omega
      have hnx := (dPlus_eq_one_iff hn (pos a) (pos p)).mp h1
      have hRa : swapRight pos s t off (pos a) := by
        dsimp [stepDelta] at h2
        split_ifs at h2 with hR hL <;> simp_all
      exact hstep.2 ⟨hnx, hRa⟩
    have hno_np1 :
        lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a ≠ n + 1 := by
      intro hnp1
      have h1 : dPlus n (pos a) (pos p) = n - 1 := by omega
      have h2 : stepDelta pos s t off a = -1 := by omega
      have h3 : stepDelta pos s t off p = 1 := by omega
      have hsym := dPlus_add_symm (pos.injective.ne hap)
      have hdpa : dPlus n (pos p) (pos a) = 1 := by omega
      have hnx := (dPlus_eq_one_iff hn (pos p) (pos a)).mp hdpa
      have hRp : swapRight pos s t off (pos p) := by
        dsimp [stepDelta] at h3
        split_ifs at h3 with hR hL <;> simp_all
      have hltp := hRp.2
      simp only [Equiv.Perm.inv_def] at hltp
      rw [← hnx, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hltp
      have hltw := hstep.1
      dsimp [pgt] at hltw
      change (dPlus n (pos a) (pos p) : ℤ) < s a - s p at hltw
      omega
    have hz_mod :
        ((lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a) : ℤ) % n =
        (dPlus n (pos' a) (pos' p) : ℤ) := by
      dsimp [Int.ModEq] at hmod_diff
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hd'_lt)] at hmod_diff
      exact hmod_diff
    have hz_ge1 : 1 ≤ lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a := by
      by_contra hlt1
      have hle0 : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a = 0 := by
        omega
      rw [hle0, Int.zero_emod] at hz_mod
      omega
    have hz_le : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a ≤ n - 1 := by
      by_contra hgt
      have hgn : lpos heven hn off s0 a (t + 1) p - lpos heven hn off s0 a (t + 1) a = n := by
        omega
      rw [hgn, Int.emod_self] at hz_mod
      omega
    refine ⟨hz_ge1, hz_le, ?_⟩
    rw [← hz_mod, Int.emod_eq_of_lt (by omega) (by omega)]

private def wSet {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p =>
    pgt (oePair heven hn off 1 s0 t).1 (oePair heven hn off 1 s0 t).2 a p)

private def uSet {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p =>
    pgt (oePair heven hn off 1 s0 t).1 (oePair heven hn off 1 s0 t).2 p a)

private lemma wSet_succ_subset {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    wSet heven (by omega) off s0 a (t + 1) ⊆ wSet heven (by omega) off s0 a t := by
  intro p hp
  simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ((stepOE_pgt_iff heven hn6 (oePair_valid heven (by omega) off hs0 t) t off a p).mp hp).1

private lemma uSet_succ_subset {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    uSet heven (by omega) off s0 a (t + 1) ⊆ uSet heven (by omega) off s0 a t := by
  intro p hp
  simp only [uSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ((stepOE_pgt_iff heven hn6 (oePair_valid heven (by omega) off hs0 t) t off p a).mp hp).1

private lemma wSet_antitone {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    wSet heven (by omega) off s0 a t ⊆ wSet heven (by omega) off s0 a 0 := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact (wSet_succ_subset heven hn6 off hs0 a t).trans ih

private lemma uSet_antitone {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    uSet heven (by omega) off s0 a t ⊆ uSet heven (by omega) off s0 a 0 := by
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih => exact (uSet_succ_subset heven hn6 off hs0 a t).trans ih

private lemma lpos_a_eq_card_diff {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    lpos heven (by omega) off s0 a t a =
      (((wSet heven (by omega) off s0 a 0).card : ℤ) -
          (wSet heven (by omega) off s0 a t).card) -
        (((uSet heven (by omega) off s0 a 0).card : ℤ) -
          (uSet heven (by omega) off s0 a t).card) := by
  let hn : 2 ≤ n := by omega
  induction t with
  | zero => simp [lpos, dPlus_self]
  | succ t ih =>
    let pos := (oePair heven hn off 1 s0 t).1
    let s := (oePair heven hn off 1 s0 t).2
    have hval := oePair_valid heven hn off hs0 t
    have hw_sub := wSet_succ_subset heven hn6 off hs0 a t
    have hu_sub := uSet_succ_subset heven hn6 off hs0 a t
    have hw_card_le := Finset.card_le_card hw_sub
    have hu_card_le := Finset.card_le_card hu_sub
    have hw_drop : ((wSet heven hn off s0 a t).card : ℤ) -
        (wSet heven hn off s0 a (t + 1)).card =
        if swapRight pos s t off (pos a) then 1 else 0 := by
      by_cases hR : swapRight pos s t off (pos a)
      · let w := pos⁻¹ (nextV (pos a))
        have hw_pos : pos w = nextV (pos a) := by
          dsimp [w]; simp only [Equiv.apply_symm_apply]
        have hw_in : w ∈ wSet heven hn off s0 a t := by
          simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [pgt]
          rw [hw_pos, (dPlus_eq_one_iff hn _ _).mpr rfl]
          have hlt := hR.2
          have hpa : pos⁻¹ (pos a) = a := Equiv.symm_apply_apply pos a
          have hpw : pos⁻¹ (nextV (pos a)) = w := rfl
          rw [hpa, hpw] at hlt
          exact hlt
        have hw_eq : wSet heven hn off s0 a (t + 1) = (wSet heven hn off s0 a t).erase w := by
          ext q
          simp only [wSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) a q ↔
            q ≠ w ∧ pgt pos s a q
          rw [stepOE_pgt_iff heven hn6 hval t off a q]
          constructor
          · rintro ⟨hq, hnot⟩
            refine ⟨fun h => hnot ⟨by rw [h, hw_pos], hR⟩, hq⟩
          · rintro ⟨hne, hq⟩
            refine ⟨hq, fun h => hne (pos.injective (h.1.trans hw_pos.symm))⟩
        rw [hw_eq, Finset.card_erase_of_mem hw_in]
        have hpos_card : 0 < (wSet heven hn off s0 a t).card := Finset.card_pos.mpr ⟨w, hw_in⟩
        simp only [hR, ite_true]; omega
      · have hw_eq : wSet heven hn off s0 a (t + 1) = wSet heven hn off s0 a t := by
          ext q
          simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) a q ↔ pgt pos s a q
          rw [stepOE_pgt_iff heven hn6 hval t off a q]
          exact ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, hs⟩ => hR hs⟩⟩
        rw [hw_eq]
        simp only [hR, ite_false, sub_self]
    have hu_drop : ((uSet heven hn off s0 a t).card : ℤ) -
        (uSet heven hn off s0 a (t + 1)).card =
        if swapLeft pos s t off (pos a) then 1 else 0 := by
      by_cases hL : swapLeft pos s t off (pos a)
      · let u := pos⁻¹ (prevV (pos a))
        have hu_pos : pos u = prevV (pos a) := by
          dsimp [u]; simp only [Equiv.apply_symm_apply]
        have hnext_u : pos a = nextV (pos u) := by rw [hu_pos, nextV_prevV hn]
        have hu_R : swapRight pos s t off (pos u) := by rw [hu_pos]; exact hL
        have hu_in : u ∈ uSet heven hn off s0 a t := by
          simp only [uSet, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp [pgt]
          rw [(dPlus_eq_one_iff hn _ _).mpr hnext_u]
          have hlt := hu_R.2
          have hpa : pos⁻¹ (nextV (pos u)) = a := by
            rw [← hnext_u]; exact Equiv.symm_apply_apply pos a
          have hpu : pos⁻¹ (pos u) = u := Equiv.symm_apply_apply pos u
          rw [hpa, hpu] at hlt
          exact hlt
        have hu_eq : uSet heven hn off s0 a (t + 1) = (uSet heven hn off s0 a t).erase u := by
          ext q
          simp only [uSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) q a ↔
            q ≠ u ∧ pgt pos s q a
          rw [stepOE_pgt_iff heven hn6 hval t off q a]
          constructor
          · rintro ⟨hq, hnot⟩
            refine ⟨fun h => hnot ⟨by rw [h, hnext_u], by rw [h]; exact hu_R⟩, hq⟩
          · rintro ⟨hne, hq⟩
            refine ⟨hq, fun h => hne (pos.injective (by
              apply (nextV_inj hn); rw [← h.1, hnext_u]))⟩
        rw [hu_eq, Finset.card_erase_of_mem hu_in]
        have hpos_card : 0 < (uSet heven hn off s0 a t).card := Finset.card_pos.mpr ⟨u, hu_in⟩
        simp only [hL, ite_true]; omega
      · have hu_eq : uSet heven hn off s0 a (t + 1) = uSet heven hn off s0 a t := by
          ext q
          simp only [uSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) q a ↔ pgt pos s q a
          rw [stepOE_pgt_iff heven hn6 hval t off q a]
          constructor
          · exact And.left
          · intro hq
            refine ⟨hq, fun h => hL ?_⟩
            dsimp [swapLeft]
            have hp : pos q = prevV (pos a) := by rw [h.1, prevV_nextV hn]
            rw [← hp]; exact h.2
        rw [hu_eq]
        simp only [hL, ite_false, sub_self]
    simp only [lpos]
    rw [ih]
    have hd : stepDelta pos s t off a =
        ((wSet heven hn off s0 a t).card - (wSet heven hn off s0 a (t + 1)).card : ℤ) -
        ((uSet heven hn off s0 a t).card - (uSet heven hn off s0 a (t + 1)).card : ℤ) := by
      rw [hw_drop, hu_drop]
      dsimp [stepDelta]
      by_cases hR : swapRight pos s t off (pos a)
      · have hLn : ¬ swapLeft pos s t off (pos a) :=
          fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos a) ⟨hR, h⟩
        simp [hR, hLn]
      · by_cases hL : swapLeft pos s t off (pos a) <;> simp [hR, hL]
    linarith

private lemma lpos_injOn_wSet {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    Set.InjOn (lpos heven (by omega) off s0 a t) (wSet heven (by omega) off s0 a t) := by
  let hn : 2 ≤ n := by omega
  intro p hp q hq heq
  simp only [Finset.mem_coe, wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hp' := (lpos_sub_a_eq_dPlus heven hn6 off hs0 a p t hp).2.2
  have hq' := (lpos_sub_a_eq_dPlus heven hn6 off hs0 a q t hq).2.2
  set pos := (oePair heven hn off 1 s0 t).1
  have hdeq : dPlus n (pos a) (pos p) = dPlus n (pos a) (pos q) := by
    have : (dPlus n (pos a) (pos p) : ℤ) = dPlus n (pos a) (pos q) := by linarith
    exact_mod_cast this
  have hmod : ((pos p).val : ℤ) ≡ (pos q).val [ZMOD n] :=
    (dPlus_modEq (pos a) (pos p)).symm.trans (by rw [hdeq]; exact dPlus_modEq (pos a) (pos q))
  dsimp [Int.ModEq] at hmod
  have hltp := (pos p).isLt
  have hltq := (pos q).isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltp),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltq)] at hmod
  exact pos.injective (Fin.ext (by exact_mod_cast hmod))

private lemma dPlus_prevV {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (h2 : 2 ≤ dPlus n u v) :
    dPlus n u (prevV v) = dPlus n u v - 1 := by
  have h1 : dPlus n u v ≠ 1 := by omega
  rw [dPlus_eq_ite, dPlus_eq_ite, prevV_val_eq hn] at *
  have hu := u.isLt; have hv := v.isLt
  split_ifs at * <;> omega

private lemma wSet_left_neighbor {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) {w : Fin n} (hw : w ∈ wSet heven (by omega) off s0 a t) :
    let hn : 2 ≤ n := by omega
    let pos := (oePair heven hn off 1 s0 t).1
    let s := (oePair heven hn off 1 s0 t).2
    let y := pos⁻¹ (prevV (pos w))
    (y ∈ wSet heven hn off s0 a t ∧
      lpos heven hn off s0 a t y = lpos heven hn off s0 a t w - 1) ∨
    (((y = a ∧ pos w = nextV (pos a) ∧
        ((lpos heven hn off s0 a t w - 1 + (a.val : ℤ) + t + off.val) % 2 = 0)) →
        w ∉ wSet heven hn off s0 a (t + 1)) ∧
      ((y = a ∧ pos w = nextV (pos a)) ∨
        (y ∉ wSet heven hn off s0 a t ∧ y ≠ a ∧ pgt pos s y w))) := by
  let hn : 2 ≤ n := by omega
  let pos := (oePair heven hn off 1 s0 t).1
  let s := (oePair heven hn off 1 s0 t).2
  let y := pos⁻¹ (prevV (pos w))
  have hw_pgt : pgt pos s a w := by
    simpa [wSet] using hw
  have hy_pos : pos y = prevV (pos w) := by
    dsimp [y]; simp only [Equiv.apply_symm_apply]
  by_cases hya : y = a
  · right
    have hnx : pos w = nextV (pos a) := by
      have := congrArg nextV hy_pos
      rw [hya, nextV_prevV hn] at this
      exact this.symm
    refine ⟨?_, Or.inl ⟨hya, hnx⟩⟩
    rintro ⟨_, _, hpar⟩ hw'
    simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    have hst := (stepOE_pgt_iff heven hn6 (oePair_valid heven hn off hs0 t) t off a w).mp hw'
    refine hst.2 ⟨hnx, ?_⟩
    refine ⟨?_, ?_⟩
    · have hm : (((pos w).val : ℤ) % 2) = ((a.val : ℤ) + lpos heven hn off s0 a t w) % 2 :=
        lpos_mod2_eq heven hn off s0 a t w
      have ha_pos : pos a = prevV (pos w) := by rw [← hya, hy_pos]
      have hm2 : ((prevV (pos w)).val : ℤ) % 2 = (((pos w).val : ℤ) + 1) % 2 := by
        exact_mod_cast prevV_val_mod2 heven hn (pos w)
      rw [ha_pos]
      zify
      omega
    · have hd1 : dPlus n (pos a) (pos w) = 1 := (dPlus_eq_one_iff hn _ _).mpr hnx
      have hpa : pos⁻¹ (pos a) = a := Equiv.symm_apply_apply pos a
      have hpw : pos⁻¹ (nextV (pos a)) = w := by
        rw [← hnx]; exact Equiv.symm_apply_apply pos w
      rw [hpa, hpw]
      have hlt : (dPlus n (pos a) (pos w) : ℤ) < s a - s w := hw_pgt
      dsimp only [s] at *
      omega
  · by_cases hyw : y ∈ wSet heven hn off s0 a t
    · left
      refine ⟨hyw, ?_⟩
      change lpos heven hn off s0 a t y = lpos heven hn off s0 a t w - 1
      have hdw : lpos heven hn off s0 a t w - lpos heven hn off s0 a t a =
          (dPlus n (pos a) (pos w) : ℤ) :=
        (lpos_sub_a_eq_dPlus heven hn6 off hs0 a w t hw_pgt).2.2
      have hdy : lpos heven hn off s0 a t y - lpos heven hn off s0 a t a =
          (dPlus n (pos a) (pos y) : ℤ) :=
        (lpos_sub_a_eq_dPlus heven hn6 off hs0 a y t (by simpa [wSet] using hyw)).2.2
      have hdw_pos : (1 : ℤ) ≤ lpos heven hn off s0 a t w - lpos heven hn off s0 a t a :=
        (lpos_sub_a_eq_dPlus heven hn6 off hs0 a w t hw_pgt).1
      have hdw_ge2 : 2 ≤ dPlus n (pos a) (pos w) := by
        by_contra hlt2
        have hd1 : dPlus n (pos a) (pos w) = 1 := by omega
        have hnx := (dPlus_eq_one_iff hn _ _).mp hd1
        exact hya (pos.injective (by rw [hy_pos, hnx, prevV_nextV hn]))
      have hprev_d : dPlus n (pos a) (pos y) = dPlus n (pos a) (pos w) - 1 := by
        rw [hy_pos]; exact dPlus_prevV hn hdw_ge2
      omega
    · right
      refine ⟨fun h => False.elim (hya h.1), Or.inr ⟨hyw, hya, ?_⟩⟩
      have hdw_bnd := lpos_sub_a_eq_dPlus heven hn6 off hs0 a w t hw_pgt
      have hdw_eq : lpos heven hn off s0 a t w - lpos heven hn off s0 a t a =
          (dPlus n (pos a) (pos w) : ℤ) := hdw_bnd.2.2
      have hdw_pos : (1 : ℤ) ≤ lpos heven hn off s0 a t w - lpos heven hn off s0 a t a :=
        hdw_bnd.1
      have hdw_ge2 : 2 ≤ dPlus n (pos a) (pos w) := by
        by_contra hlt2
        have hd1 : dPlus n (pos a) (pos w) = 1 := by omega
        have hnx := (dPlus_eq_one_iff hn _ _).mp hd1
        exact hya (pos.injective (by rw [hy_pos, hnx, prevV_nextV hn]))
      have hord : dPlus n (pos a) (pos y) < dPlus n (pos a) (pos w) := by
        rw [hy_pos, dPlus_prevV hn hdw_ge2]
        omega
      have hnot_ay : ¬ pgt pos s a y := by
        simpa [wSet] using hyw
      have hcyc := pgt_cyc (oePair_valid heven hn off hs0 t) hord hw_pgt
      exact hcyc.1.resolve_left hnot_ay

private lemma wSet_swapRight_mem {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) {w : Fin n} (hw : w ∈ wSet heven (by omega) off s0 a t)
    (hR : swapRight (oePair heven (by omega) off 1 s0 t).1
      (oePair heven (by omega) off 1 s0 t).2 t off
      ((oePair heven (by omega) off 1 s0 t).1 w)) :
    let hn : 2 ≤ n := by omega
    let pos := (oePair heven hn off 1 s0 t).1
    let w' := pos⁻¹ (nextV (pos w))
    w' ∈ wSet heven hn off s0 a t ∧ w' ∈ wSet heven hn off s0 a (t + 1) ∧
      lpos heven hn off s0 a t w' = lpos heven hn off s0 a t w + 1 ∧
      lpos heven hn off s0 a (t + 1) w' = lpos heven hn off s0 a t w := by
  let hn : 2 ≤ n := by omega
  let pos := (oePair heven hn off 1 s0 t).1
  let s := (oePair heven hn off 1 s0 t).2
  let w' := pos⁻¹ (nextV (pos w))
  have hw_pgt : pgt pos s a w := by simpa [wSet] using hw
  have hw'_pos : pos w' = nextV (pos w) := by
    dsimp [w']; simp only [Equiv.apply_symm_apply]
  have hw'_pgt : pgt pos s w w' := by
    dsimp [pgt]
    rw [hw'_pos, (dPlus_eq_one_iff hn _ _).mpr rfl]
    have hlt : 1 < s (pos⁻¹ (pos w)) - s (pos⁻¹ (nextV (pos w))) := hR.2
    have hpw : pos⁻¹ (pos w) = w := Equiv.symm_apply_apply pos w
    rw [hpw] at hlt
    exact hlt
  have hwa : w' ≠ a := by
    intro h
    rw [h] at hw'_pgt
    have h1 := pgt_trans hw_pgt hw'_pgt
    exact pgt_irrefl pos s a h1
  have haw' : pgt pos s a w' := pgt_trans hw_pgt hw'_pgt
  have hmem_t : w' ∈ wSet heven hn off s0 a t := by simpa [wSet] using haw'
  have hmem_t1 : w' ∈ wSet heven hn off s0 a (t + 1) := by
    simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) a w'
    rw [stepOE_pgt_iff heven hn6 (oePair_valid heven hn off hs0 t) t off a w']
    refine ⟨haw', fun h => ?_⟩
    have hna : nextV (pos a) = nextV (pos w) := h.1.symm.trans hw'_pos
    have haw_eq : a = w := pos.injective (nextV_inj hn hna)
    exact pgt_irrefl pos s a (by rwa [← haw_eq] at hw_pgt)
  have hne_last : dPlus n (pos a) (pos w) ≠ n - 1 := by
    intro heq
    have hne_aw : pos a ≠ pos w :=
      pos.injective.ne (fun h => by subst h; exact pgt_irrefl pos s a hw_pgt)
    have hsym := dPlus_add_symm hne_aw
    have hd1 : dPlus n (pos w) (pos a) = 1 := by omega
    have hnx := (dPlus_eq_one_iff hn (pos w) (pos a)).mp hd1
    exact hwa (pos.injective (hw'_pos.trans hnx.symm))
  have hnext_d : dPlus n (pos a) (nextV (pos w)) = dPlus n (pos a) (pos w) + 1 := by
    rw [dPlus_eq_ite] at hne_last
    rw [dPlus_eq_ite, dPlus_eq_ite, nextV_val_eq]
    have ha_lt := (pos a).isLt; have hw_lt := (pos w).isLt
    split_ifs at * <;> omega
  have hdw : lpos heven hn off s0 a t w - lpos heven hn off s0 a t a =
      (dPlus n (pos a) (pos w) : ℤ) :=
    (lpos_sub_a_eq_dPlus heven hn6 off hs0 a w t hw_pgt).2.2
  have hdw' : lpos heven hn off s0 a t w' - lpos heven hn off s0 a t a =
      (dPlus n (pos a) (pos w') : ℤ) :=
    (lpos_sub_a_eq_dPlus heven hn6 off hs0 a w' t haw').2.2
  rw [← hw'_pos] at hnext_d
  refine ⟨hmem_t, hmem_t1, ?_, ?_⟩
  · change lpos heven hn off s0 a t w' = lpos heven hn off s0 a t w + 1
    omega
  · change lpos heven hn off s0 a (t + 1) w' = lpos heven hn off s0 a t w
    simp only [lpos]
    have hLw' : swapLeft pos s t off (pos w') := by
      dsimp [swapLeft]; rw [hw'_pos, prevV_nextV hn]; exact hR
    have hRw' : ¬ swapRight pos s t off (pos w') :=
      fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos w') ⟨h, hLw'⟩
    have hdl : stepDelta pos s t off w' = -1 := by
      dsimp [stepDelta]; simp [hRw', hLw']
    rw [hdl]
    omega

private def sSet {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) : Finset ℤ :=
  (wSet heven hn off s0 a t).image (lpos heven hn off s0 a t)

private def geCard {n : ℕ} (heven : Even n) (hn : 2 ≤ n) (off : Fin 2)
    (s0 : Fin n → ℤ) (a : Fin n) (t : ℕ) (B : ℤ) : ℕ :=
  ((wSet heven hn off s0 a t).filter (fun w => B ≤ lpos heven hn off s0 a t w)).card

private lemma sSet_parity {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) {z : ℤ} (hz : z ∈ sSet heven (by omega) off s0 a (t + 1))
    (hpar : (z - 1 + (a.val : ℤ) + (t + 1 : ℤ) + off.val) % 2 = 1) :
    (z - 1) ∈ sSet heven (by omega) off s0 a (t + 1) := by
  let hn : 2 ≤ n := by omega
  simp only [sSet, Finset.mem_image] at hz ⊢
  rcases hz with ⟨w, hw1, hzw⟩
  have hwt := wSet_succ_subset heven hn6 off hs0 a t hw1
  let pos := (oePair heven hn off 1 s0 t).1
  let s := (oePair heven hn off 1 s0 t).2
  have hstep : lpos heven hn off s0 a (t + 1) w =
      lpos heven hn off s0 a t w + stepDelta pos s t off w := rfl
  have hdel : stepDelta pos s t off w = -1 ∨ stepDelta pos s t off w = 1 ∨
      stepDelta pos s t off w = 0 := by
    dsimp [stepDelta]; split_ifs <;> omega
  rcases hdel with hd | hd | hd
  · exfalso
    have hL : swapLeft pos s t off (pos w) := by
      dsimp [stepDelta] at hd
      split_ifs at hd with hR hL
      exact hL
    have hm : ((prevV (pos w)).val : ℤ) % 2 = (((pos w).val : ℤ) + 1) % 2 := by
      exact_mod_cast prevV_val_mod2 heven hn (pos w)
    have hpar0 : (((pos w).val : ℤ) + t + off.val) % 2 = 1 := by
      have hp : (((prevV (pos w)).val : ℤ) + t + off.val) % 2 = 0 := by
        exact_mod_cast hL.1
      omega
    have hm2 : (((pos w).val : ℤ) % 2) = ((a.val : ℤ) + lpos heven hn off s0 a t w) % 2 :=
      lpos_mod2_eq heven hn off s0 a t w
    omega
  · have hR : swapRight pos s t off (pos w) := by
      dsimp [stepDelta] at hd
      split_ifs at hd with hR hL <;> simp_all
    have hmem := wSet_swapRight_mem heven hn6 off hs0 a t hwt hR
    refine ⟨pos⁻¹ (nextV (pos w)), hmem.2.1, ?_⟩
    have := hmem.2.2.2
    linarith
  · have htw : lpos heven hn off s0 a t w = z := by linarith
    have hpar0 : (z - 1 + (a.val : ℤ) + t + off.val) % 2 = 0 := by omega
    have hnb := wSet_left_neighbor heven hn6 off hs0 a t hwt
    rcases hnb with ⟨hy, hly⟩ | ⟨hdrop, hkind⟩
    · refine ⟨pos⁻¹ (prevV (pos w)), ?_, ?_⟩
      · simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        change pgt (stepTau heven hn pos s t off * pos) (stepS pos s t off) a _
        rw [stepOE_pgt_iff heven hn6 (oePair_valid heven hn off hs0 t) t off a]
        refine ⟨hy, ?_⟩
        rintro ⟨h1, h2⟩
        have hpos_y : pos (pos⁻¹ (prevV (pos w))) = prevV (pos w) :=
          Equiv.apply_symm_apply pos (prevV (pos w))
        have hpa : pos a = prevV (prevV (pos w)) := by
          have := congrArg prevV h1
          rw [prevV_nextV hn, hpos_y] at this
          exact this.symm
        have hpar_a : (((pos a).val : ℤ) + t + off.val) % 2 = 0 := by
          exact_mod_cast h2.1
        have hm1 : (((pos (pos⁻¹ (prevV (pos w)))).val : ℤ) % 2) =
            ((a.val : ℤ) + lpos heven hn off s0 a t (pos⁻¹ (prevV (pos w)))) % 2 :=
          lpos_mod2_eq heven hn off s0 a t (pos⁻¹ (prevV (pos w)))
        have hm2 : ((prevV (prevV (pos w))).val : ℤ) % 2 =
            (((prevV (pos w)).val : ℤ) + 1) % 2 := by
          exact_mod_cast prevV_val_mod2 heven hn (prevV (pos w))
        rw [hpos_y, hly, htw] at hm1
        rw [hpa] at hpar_a
        omega
      · simp only [lpos]
        have hy_pos : pos (pos⁻¹ (prevV (pos w))) = prevV (pos w) :=
          Equiv.apply_symm_apply pos (prevV (pos w))
        have hnotL : ¬ swapLeft pos s t off (prevV (pos w)) := by
          intro hL
          have hm1 : (((pos (pos⁻¹ (prevV (pos w)))).val : ℤ) % 2) =
              ((a.val : ℤ) + lpos heven hn off s0 a t (pos⁻¹ (prevV (pos w)))) % 2 :=
            lpos_mod2_eq heven hn off s0 a t (pos⁻¹ (prevV (pos w)))
          have hm2 : ((prevV (prevV (pos w))).val : ℤ) % 2 =
              (((prevV (pos w)).val : ℤ) + 1) % 2 := by
            exact_mod_cast prevV_val_mod2 heven hn (prevV (pos w))
          have h1 : (((prevV (prevV (pos w))).val : ℤ) + t + off.val) % 2 = 0 := by
            exact_mod_cast hL.1
          rw [hy_pos, hly, htw] at hm1
          omega
        have hnotR : ¬ swapRight pos s t off (prevV (pos w)) := by
          intro hR
          have hLw : swapLeft pos s t off (pos w) := hR
          have hRw : ¬ swapRight pos s t off (pos w) :=
            fun h => not_swapRight_and_swapLeft heven hn pos s t off (pos w) ⟨h, hLw⟩
          have hd0 : stepDelta pos s t off w = -1 := by
            dsimp [stepDelta]; simp [hRw, hLw]
          omega
        have hd0 : stepDelta pos s t off (pos⁻¹ (prevV (pos w))) = 0 := by
          dsimp [stepDelta]
          have hy_pos' : pos (pos.symm (prevV (pos w))) = prevV (pos w) :=
            Equiv.apply_symm_apply pos (prevV (pos w))
          rw [hy_pos']
          simp [hnotR, hnotL]
        rw [hd0, hly, htw]; ring
    · rcases hkind with ⟨hya, hnx⟩ | ⟨_, _, hyw_pgt⟩
      · exfalso
        exact hdrop ⟨hya, hnx, by rw [htw]; exact hpar0⟩ hw1
      · exfalso
        have hRw : ¬ swapRight pos s t off (pos w) ∧ ¬ swapLeft pos s t off (pos w) := by
          dsimp [stepDelta] at hd
          by_cases h1 : swapRight pos s t off (pos w)
          · simp [h1] at hd
          · by_cases h2 : swapLeft pos s t off (pos w) <;> simp_all
        refine hRw.2 ?_
        have hy_pos : pos (pos⁻¹ (prevV (pos w))) = prevV (pos w) :=
          Equiv.apply_symm_apply pos (prevV (pos w))
        have hm1 : (((pos w).val : ℤ) % 2) = ((a.val : ℤ) + lpos heven hn off s0 a t w) % 2 :=
          lpos_mod2_eq heven hn off s0 a t w
        have hm2 : ((prevV (pos w)).val : ℤ) % 2 = (((pos w).val : ℤ) + 1) % 2 := by
          exact_mod_cast prevV_val_mod2 heven hn (pos w)
        rw [htw] at hm1
        have hpw := Equiv.symm_apply_apply pos w
        dsimp [swapLeft, swapRight]
        refine ⟨by omega, ?_⟩
        rw [nextV_prevV hn, hpw]
        have hd1 : dPlus n (pos (pos⁻¹ (prevV (pos w)))) (pos w) = 1 :=
          (dPlus_eq_one_iff hn _ _).mpr (by rw [hy_pos, nextV_prevV hn])
        have hyw' : (dPlus n (pos (pos⁻¹ (prevV (pos w)))) (pos w) : ℤ) <
            s (pos⁻¹ (prevV (pos w))) - s w := hyw_pgt
        rw [hd1] at hyw'
        exact hyw'

private lemma geCard_le_step {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) (B : ℤ) :
    geCard heven (by omega) off s0 a (t + 1) B ≤
      geCard heven (by omega) off s0 a t B := by
  let hn : 2 ≤ n := by omega
  let pos := (oePair heven hn off 1 s0 t).1
  let s := (oePair heven hn off 1 s0 t).2
  let D := (wSet heven hn off s0 a (t + 1)).filter (fun w => B ≤ lpos heven hn off s0 a (t + 1) w)
  let C := (wSet heven hn off s0 a t).filter (fun w => B ≤ lpos heven hn off s0 a t w)
  let f : Fin n → Fin n := fun w =>
    if lpos heven hn off s0 a t w = B - 1 then pos⁻¹ (nextV (pos w)) else w
  refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w1 hw1 w2 hw2 heq => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hw
    rcases hw with ⟨hw1, hwB⟩
    have hwt := wSet_succ_subset heven hn6 off hs0 a t hw1
    have hstep : lpos heven hn off s0 a (t + 1) w =
        lpos heven hn off s0 a t w + stepDelta pos s t off w := rfl
    have hdl : -1 ≤ stepDelta pos s t off w ∧ stepDelta pos s t off w ≤ 1 := by
      dsimp [stepDelta]; split_ifs <;> omega
    by_cases hbm : lpos heven hn off s0 a t w = B - 1
    · have hd1 : stepDelta pos s t off w = 1 := by omega
      have hR : swapRight pos s t off (pos w) := by
        dsimp [stepDelta] at hd1; split_ifs at hd1 <;> simp_all
      obtain ⟨hmem1, _, hmem_eq, _⟩ := wSet_swapRight_mem heven hn6 off hs0 a t hwt hR
      change _ ∈ wSet heven hn off s0 a t at hmem1
      change lpos heven hn off s0 a t (pos.symm (nextV (pos w))) =
        lpos heven hn off s0 a t w + 1 at hmem_eq
      dsimp [f]; simp only [hbm, ite_true, Finset.mem_coe, Finset.mem_filter]
      exact ⟨hmem1, by omega⟩
    · dsimp [f]; simp only [hbm, ite_false, Finset.mem_coe, Finset.mem_filter]
      exact ⟨hwt, by omega⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
    by_cases h1 : lpos heven hn off s0 a t w1 = B - 1 <;>
      by_cases h2 : lpos heven hn off s0 a t w2 = B - 1
    · dsimp [f] at heq
      simp only [h1, h2, ite_true] at heq
      have heq' : pos.symm (nextV (pos w1)) = pos.symm (nextV (pos w2)) := heq
      exact pos.injective (nextV_inj hn (pos.symm.injective heq'))
    · exfalso
      dsimp [f] at heq
      simp only [h1, h2, ite_true, ite_false] at heq
      have hw1t := wSet_succ_subset heven hn6 off hs0 a t hw1.1
      have hstep : lpos heven hn off s0 a (t + 1) w1 =
          lpos heven hn off s0 a t w1 + stepDelta pos s t off w1 := rfl
      have hdl : -1 ≤ stepDelta pos s t off w1 ∧ stepDelta pos s t off w1 ≤ 1 := by
        dsimp [stepDelta]; split_ifs <;> omega
      have hd1 : stepDelta pos s t off w1 = 1 := by linarith [hw1.2]
      have hR : swapRight pos s t off (pos w1) := by
        dsimp [stepDelta] at hd1; split_ifs at hd1 <;> simp_all
      obtain ⟨_, _, _, hmem_eq⟩ := wSet_swapRight_mem heven hn6 off hs0 a t hw1t hR
      change lpos heven hn off s0 a (t + 1) (pos.symm (nextV (pos w1))) =
        lpos heven hn off s0 a t w1 at hmem_eq
      rw [heq] at hmem_eq
      linarith [hw2.2]
    · exfalso
      dsimp [f] at heq
      simp only [h1, h2, ite_true, ite_false] at heq
      have hw2t := wSet_succ_subset heven hn6 off hs0 a t hw2.1
      have hstep : lpos heven hn off s0 a (t + 1) w2 =
          lpos heven hn off s0 a t w2 + stepDelta pos s t off w2 := rfl
      have hdl : -1 ≤ stepDelta pos s t off w2 ∧ stepDelta pos s t off w2 ≤ 1 := by
        dsimp [stepDelta]; split_ifs <;> omega
      have hd1 : stepDelta pos s t off w2 = 1 := by linarith [hw2.2]
      have hR : swapRight pos s t off (pos w2) := by
        dsimp [stepDelta] at hd1; split_ifs at hd1 <;> simp_all
      obtain ⟨_, _, _, hmem_eq⟩ := wSet_swapRight_mem heven hn6 off hs0 a t hw2t hR
      change lpos heven hn off s0 a (t + 1) (pos.symm (nextV (pos w2))) =
        lpos heven hn off s0 a t w2 at hmem_eq
      rw [← heq] at hmem_eq
      linarith [hw1.2]
    · dsimp [f] at heq
      simp only [h1, h2, ite_false] at heq
      exact heq

private lemma geCard_succ_le_add_one {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) (B : ℤ)
    (hcond : B ∉ sSet heven (by omega) off s0 a t ∨
      (B ∈ sSet heven (by omega) off s0 a t ∧
       (B - 1) ∉ sSet heven (by omega) off s0 a t ∧
       (B - 1 + (a.val : ℤ) + t + off.val) % 2 = 0)) :
    geCard heven (by omega) off s0 a (t + 1) B ≤
      geCard heven (by omega) off s0 a t (B + 1) := by
  let hn : 2 ≤ n := by omega
  let pos := (oePair heven hn off 1 s0 t).1
  let s := (oePair heven hn off 1 s0 t).2
  refine Finset.card_le_card (fun w hw => ?_)
  simp only [Finset.mem_filter] at hw ⊢
  rcases hw with ⟨hw1, hwB⟩
  have hwt := wSet_succ_subset heven hn6 off hs0 a t hw1
  refine ⟨hwt, ?_⟩
  have hstep : lpos heven hn off s0 a (t + 1) w =
      lpos heven hn off s0 a t w + stepDelta pos s t off w := rfl
  have hdl : -1 ≤ stepDelta pos s t off w ∧ stepDelta pos s t off w ≤ 1 := by
    dsimp [stepDelta]; split_ifs <;> omega
  by_contra hlt
  have hleB : lpos heven hn off s0 a t w ≤ B := by omega
  have hgeBm1 : B - 1 ≤ lpos heven hn off s0 a t w := by omega
  by_cases heqm1 : lpos heven hn off s0 a t w = B - 1
  · have hd1 : stepDelta pos s t off w = 1 := by omega
    have hR : swapRight pos s t off (pos w) := by
      dsimp [stepDelta] at hd1; split_ifs at hd1 <;> simp_all
    have hmem := wSet_swapRight_mem heven hn6 off hs0 a t hwt hR
    have hB_mem : B ∈ sSet heven hn off s0 a t := by
      simp only [sSet, Finset.mem_image]
      exact ⟨pos⁻¹ (nextV (pos w)), hmem.1, by linarith [hmem.2.2.1]⟩
    have hBm1_mem : B - 1 ∈ sSet heven hn off s0 a t := by
      simp only [sSet, Finset.mem_image]
      exact ⟨w, hwt, heqm1⟩
    rcases hcond with h1 | ⟨_, h2, _⟩
    · exact h1 hB_mem
    · exact h2 hBm1_mem
  · have heqB : lpos heven hn off s0 a t w = B := by omega
    have hB_mem : B ∈ sSet heven hn off s0 a t := by
      simp only [sSet, Finset.mem_image]
      exact ⟨w, hwt, heqB⟩
    rcases hcond with h1 | ⟨_, hBm1_nmem, hpar⟩
    · exact h1 hB_mem
    · have hd0 : stepDelta pos s t off w ≠ -1 := by omega
      have hnotR : ¬ swapRight pos s t off (pos w) := by
        intro hR
        have hm : (((pos w).val : ℤ) % 2) = ((a.val : ℤ) + lpos heven hn off s0 a t w) % 2 :=
          lpos_mod2_eq heven hn off s0 a t w
        have h1 : (((pos w).val : ℤ) + t + off.val) % 2 = 0 := by
          exact_mod_cast hR.1
        rw [heqB] at hm
        omega
      have hnotL : ¬ swapLeft pos s t off (pos w) := by
        intro hL
        have : stepDelta pos s t off w = -1 := by dsimp [stepDelta]; simp [hnotR, hL]
        exact hd0 this
      have hnb := wSet_left_neighbor heven hn6 off hs0 a t hwt
      rcases hnb with ⟨hy, hly⟩ | ⟨hdrop, hkind⟩
      · apply hBm1_nmem
        simp only [sSet, Finset.mem_image]
        exact ⟨pos⁻¹ (prevV (pos w)), hy, by linarith⟩
      · rcases hkind with ⟨hya, hnx⟩ | ⟨_, _, hyw_pgt⟩
        · exact hdrop ⟨hya, hnx, by rw [heqB]; exact hpar⟩ hw1
        · refine hnotL ?_
          have hy_pos : pos (pos⁻¹ (prevV (pos w))) = prevV (pos w) :=
            Equiv.apply_symm_apply pos (prevV (pos w))
          have hm1 : (((pos w).val : ℤ) % 2) = ((a.val : ℤ) + lpos heven hn off s0 a t w) % 2 :=
            lpos_mod2_eq heven hn off s0 a t w
          have hm2 : ((prevV (pos w)).val : ℤ) % 2 = (((pos w).val : ℤ) + 1) % 2 := by
            exact_mod_cast prevV_val_mod2 heven hn (pos w)
          rw [heqB] at hm1
          have hpw := Equiv.symm_apply_apply pos w
          dsimp [swapLeft, swapRight]
          refine ⟨by omega, ?_⟩
          rw [nextV_prevV hn, hpw]
          have hd1 : dPlus n (pos (pos⁻¹ (prevV (pos w)))) (pos w) = 1 :=
            (dPlus_eq_one_iff hn _ _).mpr (by rw [hy_pos, nextV_prevV hn])
          have hyw' : (dPlus n (pos (pos⁻¹ (prevV (pos w)))) (pos w) : ℤ) <
              s (pos⁻¹ (prevV (pos w))) - s w := hyw_pgt
          rw [hd1] at hyw'
          exact hyw'

private lemma geCard_back_step {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) {B : ℤ} {r : ℕ}
    (hr : 1 ≤ r) (hge : r ≤ geCard heven (by omega) off s0 a (t + 1) B) :
    ∃ B' : ℤ, ∃ r' : ℕ, 1 ≤ r' ∧ r' ≤ geCard heven (by omega) off s0 a t B' ∧
      (B' + 2 * (r' : ℤ) = B + 2 * (r : ℤ) + 1 ∨
       (t = 0 ∧ B' = B ∧ r' = r ∧ B ∈ sSet heven (by omega) off s0 a 0 ∧
         (B + (a.val : ℤ) + off.val) % 2 = 0)) := by
  let hn : 2 ≤ n := by omega
  by_cases hBm : B ∈ sSet heven hn off s0 a t
  · by_cases hBm1 : (B - 1) ∈ sSet heven hn off s0 a t
    · refine ⟨B - 1, r + 1, by omega, ?_, Or.inl (by push_cast; ring)⟩
      have hcard_lt := geCard_le_step heven hn6 off hs0 a t B
      simp only [sSet, Finset.mem_image] at hBm1
      rcases hBm1 with ⟨u, hu_mem, hu_pos⟩
      let S_hi := (wSet heven hn off s0 a t).filter (fun w => B ≤ lpos heven hn off s0 a t w)
      let S_lo := (wSet heven hn off s0 a t).filter (fun w => B - 1 ≤ lpos heven hn off s0 a t w)
      have hsub : insert u S_hi ⊆ S_lo := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp only [S_lo, Finset.mem_filter]
          exact ⟨hu_mem, by omega⟩
        · simp only [S_hi, S_lo, Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, by omega⟩
      have hnot_mem : u ∉ S_hi := by
        simp only [S_hi, Finset.mem_filter]
        intro h
        linarith [h.2]
      have hcard_eq : S_hi.card + 1 ≤ S_lo.card := by
        rw [← Finset.card_insert_of_notMem hnot_mem]
        exact Finset.card_le_card hsub
      have hle_hi : r ≤ S_hi.card := by simpa [geCard, S_hi] using hge.trans hcard_lt
      change r + 1 ≤ S_lo.card
      omega
    · by_cases hpar : (B - 1 + (a.val : ℤ) + t + off.val) % 2 = 0
      · refine ⟨B + 1, r, hr, ?_, Or.inl (by ring)⟩
        exact hge.trans
          (geCard_succ_le_add_one heven hn6 off hs0 a t B (Or.inr ⟨hBm, hBm1, hpar⟩))
      · cases t with
        | zero =>
          refine ⟨B, r, hr, ?_, Or.inr ⟨rfl, rfl, rfl, hBm, by omega⟩⟩
          exact hge.trans (geCard_le_step heven hn6 off hs0 a 0 B)
        | succ k =>
          exfalso
          have hpar1 : (B - 1 + (a.val : ℤ) + ((k : ℤ) + 1) + off.val) % 2 = 1 := by
            have hk : ((Nat.succ k : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
            rw [hk] at hpar
            omega
          exact hBm1 (sSet_parity heven hn6 off hs0 a k hBm hpar1)
  · refine ⟨B + 1, r, hr, ?_, Or.inl (by ring)⟩
    exact hge.trans (geCard_succ_le_add_one heven hn6 off hs0 a t B (Or.inl hBm))

private lemma geCard_back_ind {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (t : ℕ) :
    1 ≤ t → ∀ {B : ℤ} {r : ℕ}, 1 ≤ r → r ≤ geCard heven (by omega) off s0 a t B →
      ∃ B1 : ℤ, ∃ r1 : ℕ, 1 ≤ r1 ∧ r1 ≤ geCard heven (by omega) off s0 a 1 B1 ∧
        B1 + 2 * (r1 : ℤ) = B + 2 * (r : ℤ) + (t - 1 : ℤ) := by
  let hn : 2 ≤ n := by omega
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht B r hr hge
    by_cases ht0 : t = 0
    · subst ht0
      exact ⟨B, r, hr, hge, by ring⟩
    · have ht1 : 1 ≤ t := by omega
      obtain ⟨B', r', hr', hge', hstep⟩ := geCard_back_step heven hn6 off hs0 a t hr hge
      rcases hstep with heq | ⟨htz, _⟩
      · obtain ⟨B1, r1, hr1, hge1, hsum1⟩ := ih ht1 hr' hge'
        refine ⟨B1, r1, hr1, hge1, ?_⟩
        omega
      · exact False.elim (ht0 htz)

private def BadAt (n : ℕ) (s : Fin n → ℤ) (off : Fin 2) (a : Fin n) : Prop :=
  let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
  ∃ w ∈ W0, (W0.card : ℤ) + n ≤
    (dPlus n a w : ℤ) +
      2 * ((W0.filter (fun v => dPlus n a w ≤ dPlus n a v)).card : ℤ) +
      (if ((a.val : ℤ) + dPlus n a w + off.val) % 2 = 0 then 1 else 0) + (U0.card : ℤ)

private lemma badAt_of_wSet_nonempty {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (a : Fin n) (hwT : (wSet heven (by omega) off s0 a (n - 2)).Nonempty) :
    BadAt n s0 off a := by
  let hn : 2 ≤ n := by omega
  let T := n - 2
  have hT1 : 1 ≤ T := by omega
  have hT_eq : (T : ℤ) = (n : ℤ) - 2 := by dsimp [T]; omega
  let BT := lpos heven hn off s0 a T a + 1
  let rT := (wSet heven hn off s0 a T).card
  have hrT : 1 ≤ rT := Finset.card_pos.mpr hwT
  have hgeT : rT ≤ geCard heven hn off s0 a T BT := by
    have hsub : wSet heven hn off s0 a T ⊆
        (wSet heven hn off s0 a T).filter (fun w => BT ≤ lpos heven hn off s0 a T w) := by
      intro w hw
      simp only [Finset.mem_filter]
      refine ⟨hw, ?_⟩
      have hw_pgt : pgt (oePair heven hn off 1 s0 T).1 (oePair heven hn off 1 s0 T).2 a w := by
        simpa [wSet] using hw
      have h1 := (lpos_sub_a_eq_dPlus heven hn6 off hs0 a w T hw_pgt).1
      omega
    exact Finset.card_le_card hsub
  obtain ⟨B1, r1, hr1, hge1, hsum1⟩ := geCard_back_ind heven hn6 off hs0 a T hT1 hrT hgeT
  obtain ⟨B0, r0, hr0, hge0, hstep0⟩ := geCard_back_step heven hn6 off hs0 a 0 hr1 hge1
  have hlpT := lpos_a_eq_card_diff heven hn6 off hs0 a T
  have hu_le : ((uSet heven hn off s0 a 0).card : ℤ) - (uSet heven hn off s0 a T).card ≤
      (uSet heven hn off s0 a 0).card := by
    have : (uSet heven hn off s0 a T).card ≤ (uSet heven hn off s0 a 0).card :=
      Finset.card_le_card (uSet_antitone heven hn6 off hs0 a T)
    omega
  have hW_eq : wSet heven hn off s0 a 0 = Finset.univ.filter (fun p => pgt 1 s0 a p) := rfl
  have hU_eq : uSet heven hn off s0 a 0 = Finset.univ.filter (fun p => pgt 1 s0 p a) := rfl
  have hge0_eq : geCard heven hn off s0 a 0 B0 =
      ((wSet heven hn off s0 a 0).filter (fun w => B0 ≤ (dPlus n a w : ℤ))).card := rfl
  dsimp [BadAt]
  rcases hstep0 with hsum0 | ⟨_, rfl, rfl, hBm0, hpar0⟩
  · let F := (wSet heven hn off s0 a 0).filter (fun w => B0 ≤ (dPlus n a w : ℤ))
    have hge0' : r0 ≤ F.card := by simpa [hge0_eq, F] using hge0
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwF, hw_min⟩ := F.exists_min_image (fun v => dPlus n a v) hF_ne
    have hwF' : w ∈ wSet heven hn off s0 a 0 ∧ B0 ≤ (dPlus n a w : ℤ) := by
      simpa [F] using hwF
    have hsubF :
        F ⊆ (wSet heven hn off s0 a 0).filter (fun v => dPlus n a w ≤ dPlus n a v) := by
      intro v hv
      simp only [F, Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hw_min v (by simp only [F, Finset.mem_filter]; exact hv)⟩
    have hcard_r0 : (r0 : ℤ) ≤
        ((wSet heven hn off s0 a 0).filter (fun v => dPlus n a w ≤ dPlus n a v)).card := by
      exact_mod_cast hge0'.trans (Finset.card_le_card hsubF)
    refine ⟨w, by simpa [hW_eq] using hwF'.1, ?_⟩
    have hpw : (0 : ℤ) ≤ if ((a.val : ℤ) + dPlus n a w + off.val) % 2 = 0 then 1 else 0 := by
      split_ifs <;> omega
    have hrT_pos : (1 : ℤ) ≤ rT := by exact_mod_cast hrT
    have hBT_eq : BT = lpos heven hn off s0 a T a + 1 := rfl
    rw [← hW_eq, ← hU_eq]
    linarith [hwF'.2]
  · simp only [sSet, Finset.mem_image, lpos] at hBm0
    rcases hBm0 with ⟨w, hw0, hdw_eq⟩
    refine ⟨w, by simpa [hW_eq] using hw0, ?_⟩
    have hsubF : (wSet heven hn off s0 a 0).filter (fun v => B0 ≤ (dPlus n a v : ℤ)) ⊆
        (wSet heven hn off s0 a 0).filter (fun v => dPlus n a w ≤ dPlus n a v) := by
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, by omega⟩
    have hge0' :
        r0 ≤ ((wSet heven hn off s0 a 0).filter (fun v => B0 ≤ (dPlus n a v : ℤ))).card := by
      simpa [hge0_eq] using hge0
    have hcard_r0 : (r0 : ℤ) ≤
        ((wSet heven hn off s0 a 0).filter (fun v => dPlus n a w ≤ dPlus n a v)).card := by
      exact_mod_cast hge0'.trans (Finset.card_le_card hsubF)
    have hparw : ((a.val : ℤ) + dPlus n a w + off.val) % 2 = 0 := by
      rw [hdw_eq]; omega
    simp only [hparw, ite_true]
    have hrT_pos : (1 : ℤ) ≤ rT := by exact_mod_cast hrT
    have hBT_eq : BT = lpos heven hn off s0 a T a + 1 := rfl
    rw [← hW_eq, ← hU_eq]
    linarith

private lemma routableIn_of_not_badAt {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (hdir : ∀ a : Fin n, ¬ BadAt n s0 off a) :
    RoutableIn (n - 2) π := by
  let hn : 2 ≤ n := by omega
  refine routableIn_of_oe_done heven hn off hs0 (n - 2) (fun p q hpgt => ?_)
  by_cases hdir_ne : (wSet heven hn off s0 p (n - 2)).Nonempty
  · exact hdir p (badAt_of_wSet_nonempty heven hn6 off hs0 p hdir_ne)
  · have hno : q ∉ wSet heven hn off s0 p (n - 2) :=
      fun h => hdir_ne ⟨q, h⟩
    simp only [wSet, Finset.mem_filter, Finset.mem_univ, true_and] at hno
    exact hno hpgt

private lemma routableIn_rev_of_not_badAt {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (off : Fin 2)
    {π : Equiv.Perm (Fin n)} {s0 : Fin n → ℤ} (hs0 : ValidState n π 1 s0)
    (hdir : ∀ a : Fin n, ¬ BadAt n (revSpin s0) off a) :
    RoutableIn (n - 2) π := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ValidState n (revPerm π) 1 (revSpin s0) := by
    simpa [revPerm_one] using rev_valid hs0
  exact routableIn_revPerm (by omega) (routableIn_of_not_badAt heven hn6 off h1 hdir)

private lemma dPlus_inj_right {n : ℕ} (a : Fin n) : Function.Injective (dPlus n a) := by
  intro p q heq
  have hmod : ((p.val : ℤ)) ≡ (q.val : ℤ) [ZMOD n] := by
    have h1 := dPlus_modEq a p
    have h2 := dPlus_modEq a q
    rw [← heq] at h2
    exact h1.symm.trans h2
  dsimp [Int.ModEq] at hmod
  have hp := p.isLt; have hq := q.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hp),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)] at hmod
  exact Fin.ext (by exact_mod_cast hmod)

private lemma dPlus_inj_left {n : ℕ} (a : Fin n) :
    Function.Injective (fun p : Fin n => dPlus n p a) := by
  intro p q heq
  dsimp only at heq
  rw [dPlus_eq_ite, dPlus_eq_ite] at heq
  have ha := a.isLt; have hp := p.isLt; have hq := q.isLt
  apply Fin.ext
  split_ifs at heq <;> omega

private lemma dPlus_step_add {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) (hk : k < n) :
    dPlus n a ⟨(a.val + k) % n, Nat.mod_lt _ a.pos⟩ = k := by
  have ha := a.isLt
  have hv : (⟨(a.val + k) % n, Nat.mod_lt _ a.pos⟩ : Fin n).val =
      if a.val + k < n then a.val + k else a.val + k - n := by
    rw [Fin.val_mk]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h1 : (a.val + k) % n = ((a.val + k - n) + n) % n := congrArg (· % n) (by omega)
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [dPlus_eq_ite, hv]
  split_ifs <;> omega

private lemma dPlus_prevV_prevV {n : ℕ} (hn6 : 6 ≤ n) (a : Fin n) :
    dPlus n a (prevV (prevV a)) = n - 2 := by
  have hn2 : 2 ≤ n := by omega
  rw [dPlus_eq_ite, prevV_val_eq hn2, prevV_val_eq hn2]
  have ha := a.isLt
  split_ifs <;> omega

private lemma dPlus_card_ge {n : ℕ} [NeZero n] (a : Fin n) {d : ℕ} (hd : d ≤ n) :
    (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).card = n - d := by
  let S := Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)
  let I := Finset.Icc d (n - 1)
  have him : S.image (dPlus n a) = I := by
    ext k
    simp only [S, I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, by have := dPlus_lt a v; omega⟩
    · rintro ⟨h1, h2⟩
      have hk : k < n := by have := a.pos; omega
      refine ⟨⟨(a.val + k) % n, Nat.mod_lt _ a.pos⟩, ?_, dPlus_step_add a k hk⟩
      rw [dPlus_step_add a k hk]
      exact h1
  have hinj : Set.InjOn (dPlus n a) S := fun x _ y _ h => dPlus_inj_right a h
  have hcard := Finset.card_image_of_injOn hinj
  rw [him, Nat.card_Icc] at hcard
  have hpos := a.pos
  change S.card = n - d
  omega

private lemma badAt_extract {n : ℕ} {s : Fin n → ℤ}
    (off : Fin 2) (a : Fin n) (hbad : BadAt n s off a) :
    ∃ w ∈ Finset.univ.filter (fun p => pgt 1 s a p),
      let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
      let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
      let d := dPlus n a w
      let R := W0.filter (fun v => d ≤ dPlus n a v)
      let L := W0.filter (fun v => dPlus n a v < d)
      let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter
        (fun v => v ∉ W0)
      let par : ℤ := if ((a.val : ℤ) + d + off.val) % 2 = 0 then 1 else 0
      1 ≤ d ∧ d ≤ n - 1 ∧ 1 ≤ R.card ∧ R.card + Ge.card = n - d ∧
        L.card + R.card = W0.card ∧
        (L.card : ℤ) + (Ge.card : ℤ) ≤ par + (U0.card : ℤ) ∧
        (W0.card : ℤ) + n ≤ (d : ℤ) + 2 * (R.card : ℤ) + par + (U0.card : ℤ) := by
  dsimp [BadAt] at hbad
  rcases hbad with ⟨w, hwW, hineq⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  have hpgt : pgt 1 s a w := (Finset.mem_filter.mp hwW).2
  have haw : a ≠ w := fun h => by subst h; exact pgt_irrefl 1 s a hpgt
  have hd_pos : 1 ≤ dPlus n a w := dPlus_pos_of_ne haw
  have hd_lt : dPlus n a w < n := dPlus_lt a w
  let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
  let d := dPlus n a w
  let R := W0.filter (fun v => d ≤ dPlus n a v)
  let L := W0.filter (fun v => dPlus n a v < d)
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter (fun v => v ∉ W0)
  have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwW, le_rfl⟩⟩
  have hLR : L.card + R.card = W0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := W0)
      (p := fun v => dPlus n a v < d)
    have hR_eq : W0.filter (fun v => ¬ dPlus n a v < d) = R := by
      ext v; simp only [R, Finset.mem_filter, not_lt]
    rwa [hR_eq] at h
  have hRG : R.card + Ge.card = n - d := by
    let D := Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := fun v => v ∈ W0)
    have h1 : D.filter (fun v => v ∈ W0) = R := by
      ext v
      simp only [D, R, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have h2 : D.filter (fun v => ¬ v ∈ W0) = Ge := rfl
    rw [h1, h2, dPlus_card_ge a (by omega)] at h
    exact h
  have hLG : (L.card : ℤ) + (Ge.card : ℤ) ≤
      (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) + (U0.card : ℤ) := by
    have hd_le_n : d ≤ n := by omega
    have h1 : (L.card : ℤ) + R.card = W0.card := by exact_mod_cast hLR
    have h2 : (R.card : ℤ) + Ge.card = (n : ℤ) - d := by
      have hRGz := hRG
      zify [hd_le_n] at hRGz
      exact hRGz
    change (W0.card : ℤ) + n ≤ (d : ℤ) + 2 * (R.card : ℤ) +
      (if ((a.val : ℤ) + d + off.val) % 2 = 0 then 1 else 0) + (U0.card : ℤ) at hineq
    omega
  refine ⟨w, hwW, hd_pos, by omega, hR_pos, hRG, hLR, hLG, hineq⟩

private lemma diff_lt_n_badAt_imp {n : ℕ} (hn6 : 6 ≤ n)
    {s : Fin n → ℤ} (hlt : ∀ p q : Fin n, s p - s q < n)
    (off : Fin 2) (a : Fin n) (hbad : BadAt n s off a) :
    ∃ w ∈ Finset.univ.filter (fun p => pgt 1 s a p),
      let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
      let d := dPlus n a w
      (∀ x ∈ W0, d ≤ dPlus n a x) ∧
      (∀ v : Fin n, d ≤ dPlus n a v → dPlus n a v ≤ n - 2 → v ∈ W0) ∧
      ((a.val : ℤ) + d + off.val) % 2 = 0 ∧
      s a - s (prevV (prevV a)) = n - 1 := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
  obtain ⟨w, hwW, hd_pos, _, hR_pos, _, _, _, hineq⟩ := badAt_extract off a hbad
  let d := dPlus n a w
  let R := W0.filter (fun v => d ≤ dPlus n a v)
  change (W0.card : ℤ) + n ≤ (d : ℤ) + 2 * (R.card : ℤ) +
    (if ((a.val : ℤ) + d + off.val) % 2 = 0 then 1 else 0) + (U0.card : ℤ) at hineq
  have hU0_empty : U0 = ∅ := by
    by_contra hne
    have hne' : U0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨zm, hzmU, hzm_max⟩ := U0.exists_max_image (fun z => dPlus n z a) hne'
    have hU_le : U0.card ≤ dPlus n zm a := by
      have him : U0.image (fun z => dPlus n z a) ⊆ Finset.Icc 1 (dPlus n zm a) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨z, hzU, rfl⟩
        have hz_pgt : pgt 1 s z a := (Finset.mem_filter.mp hzU).2
        have hza : z ≠ a := fun h => by rw [h] at hz_pgt; exact pgt_irrefl 1 s a hz_pgt
        exact Finset.mem_Icc.mpr ⟨dPlus_pos_of_ne hza, hzm_max z hzU⟩
      have hinj : Set.InjOn (fun z => dPlus n z a) U0 := fun x _ y _ h => dPlus_inj_left a h
      have hcard := Finset.card_le_card him
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
      omega
    have hzm_pgt : pgt 1 s zm a := (Finset.mem_filter.mp hzmU).2
    have hzm_diff : (dPlus n zm a : ℤ) + 1 ≤ s zm - s a := by
      dsimp [pgt] at hzm_pgt; omega
    have hR_im : R.image (dPlus n a) ⊆ Finset.Icc d (n - 3 - dPlus n zm a) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hvR, rfl⟩
      rcases Finset.mem_filter.mp hvR with ⟨hvW, hv_ge⟩
      have hv_pgt : pgt 1 s a v := (Finset.mem_filter.mp hvW).2
      have h_sv : (dPlus n a v : ℤ) + 1 ≤ s a - s v := by dsimp [pgt] at hv_pgt; omega
      have h_zm_v := hlt zm v
      have hle : dPlus n a v ≤ n - 3 - dPlus n zm a := by omega
      exact Finset.mem_Icc.mpr ⟨hv_ge, hle⟩
    have hdw_le : d ≤ n - 3 - dPlus n zm a := by
      have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hwW, le_rfl⟩
      have := hR_im (Finset.mem_image_of_mem _ hwR)
      exact (Finset.mem_Icc.mp this).2
    have hR_le_n : (R.card : ℤ) ≤ (n : ℤ) - 2 - d - U0.card := by
      have hinj : Set.InjOn (dPlus n a) R := fun x _ y _ h => dPlus_inj_right a h
      have hcard := Finset.card_le_card hR_im
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
      have hsum_le : d + dPlus n zm a + 3 ≤ n := by omega
      have hnat : R.card ≤ (n - 3 - dPlus n zm a) + 1 - d := hcard
      have hnat2 : (R.card : ℤ) ≤ (n : ℤ) - 2 - d - dPlus n zm a := by omega
      have hU_z : (U0.card : ℤ) ≤ dPlus n zm a := by exact_mod_cast hU_le
      omega
    have hR_le_W : R.card ≤ W0.card := Finset.card_le_card (Finset.filter_subset _ W0)
    have hpar_le : (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) ≤ 1 := by
      split_ifs <;> omega
    omega
  have hw_pgt : pgt 1 s a w := (Finset.mem_filter.mp hwW).2
  have hd_le_n2 : d ≤ n - 2 := by
    have hlt_aw := hlt a w
    dsimp [pgt] at hw_pgt
    change (d : ℤ) < s a - s w at hw_pgt
    omega
  let S := Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v ∧ dPlus n a v ≤ n - 2)
  have hRS : R ⊆ S := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvW, hv_ge⟩
    have hv_pgt : pgt 1 s a v := (Finset.mem_filter.mp hvW).2
    have hv_lt := hlt a v
    dsimp [pgt] at hv_pgt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ge, by omega⟩
  have hS_le : S.card ≤ n - 1 - d := by
    have him : S.image (dPlus n a) ⊆ Finset.Icc d (n - 2) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hvS, rfl⟩
      have h := (Finset.mem_filter.mp hvS).2
      exact Finset.mem_Icc.mpr h
    have hinj : Set.InjOn (dPlus n a) S := fun x _ y _ h => dPlus_inj_right a h
    have hcard := Finset.card_le_card him
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
    have hnat : (n - 2) + 1 - d = n - 1 - d := by omega
    omega
  have hR_le_n1d : (R.card : ℤ) ≤ (n : ℤ) - 1 - d := by
    have hle : R.card ≤ n - 1 - d := (Finset.card_le_card hRS).trans hS_le
    have hdn : d ≤ n - 1 := by omega
    omega
  have hR_le_W : R.card ≤ W0.card := Finset.card_le_card (Finset.filter_subset _ W0)
  have hU0_card : U0.card = 0 := by rw [hU0_empty, Finset.card_empty]
  have hpar_le : (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> omega
  have hRW_eq : R = W0 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ W0) (by omega)
  have hS_card_le : S.card ≤ R.card := by
    have h1 : (R.card : ℤ) = (n : ℤ) - 1 - d := by omega
    have hdn : d ≤ n - 1 := by omega
    have h2 : R.card = n - 1 - d := by omega
    omega
  have hRS_eq : R = S := Finset.eq_of_subset_of_card_le hRS hS_card_le
  have hpar_eq : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
    by_contra hne
    have hpar0 : (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) = 0 := by
      simp [hne]
    rw [hpar0, hU0_card] at hineq
    omega
  have hv_mem : ∀ v : Fin n, d ≤ dPlus n a v → dPlus n a v ≤ n - 2 → v ∈ W0 := by
    intro v h1 h2
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1, h2⟩
    rw [← hRS_eq] at hvS
    exact (Finset.mem_filter.mp hvS).1
  have hx_mem : ∀ x ∈ W0, d ≤ dPlus n a x := by
    intro x hx
    rw [← hRW_eq] at hx
    exact (Finset.mem_filter.mp hx).2
  have hv0W : prevV (prevV a) ∈ W0 := hv_mem _
    (by rw [dPlus_prevV_prevV hn6 a]; exact hd_le_n2) (le_of_eq (dPlus_prevV_prevV hn6 a))
  have hv0_pgt : pgt 1 s a (prevV (prevV a)) := (Finset.mem_filter.mp hv0W).2
  have hv0_diff : s a - s (prevV (prevV a)) = n - 1 := by
    have hlt0 := hlt a (prevV (prevV a))
    dsimp [pgt] at hv0_pgt
    rw [dPlus_prevV_prevV hn6 a] at hv0_pgt
    omega
  exact ⟨w, hwW, hx_mem, hv_mem, hpar_eq, hv0_diff⟩

private lemma routableIn_of_diff_lt_n {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ} (hs : ValidState n π 1 s)
    (hlt : ∀ p q : Fin n, s p - s q < n) :
    RoutableIn (n - 2) π := by
  by_cases h0 : ∀ a : Fin n, ¬ BadAt n s 0 a
  · exact routableIn_of_not_badAt heven hn6 0 hs h0
  by_cases h1 : ∀ a : Fin n, ¬ BadAt n s 1 a
  · exact routableIn_of_not_badAt heven hn6 1 hs h1
  exfalso
  push Not at h0 h1
  rcases h0 with ⟨a0, hbad0⟩
  rcases h1 with ⟨a1, hbad1⟩
  obtain ⟨w0, hw0, hmin0, hall0, hpar0, hdiff0⟩ := diff_lt_n_badAt_imp hn6 hlt 0 a0 hbad0
  obtain ⟨w1, hw1, hmin1, hall1, hpar1, hdiff1⟩ := diff_lt_n_badAt_imp hn6 hlt 1 a1 hbad1
  by_cases ha_eq : a0 = a1
  · subst ha_eq
    have hd1 : dPlus n a0 w1 ≤ dPlus n a0 w0 := hmin1 w0 hw0
    have hd0 : dPlus n a0 w0 ≤ dPlus n a0 w1 := hmin0 w1 hw1
    have hdeq : dPlus n a0 w0 = dPlus n a0 w1 := le_antisymm hd0 hd1
    have ho0 : ((0 : Fin 2).val : ℤ) = 0 := rfl
    have ho1 : ((1 : Fin 2).val : ℤ) = 1 := rfl
    rw [hdeq, ho0] at hpar0
    rw [ho1] at hpar1
    omega
  · let v0 := prevV (prevV a0)
    let v1 := prevV (prevV a1)
    change s a0 - s v0 = n - 1 at hdiff0
    change s a1 - s v1 = n - 1 at hdiff1
    have hs_eq : s a0 = s a1 := by
      have h1' := hlt a0 v1
      have h2' := hlt a1 v0
      omega
    have hdiff01 : s a0 - s v1 = n - 1 := by omega
    have hdiff10 : s a1 - s v0 = n - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    have hd01_pos := dPlus_pos_of_ne ha_eq
    have hd01_lt := dPlus_lt a0 a1
    have hnot1 : dPlus n a0 a1 ≠ 1 := by
      intro hd1
      have hnx := (dPlus_eq_one_iff hn2 a0 a1).mp hd1
      have hv1_eq : v1 = prevV a0 := by dsimp [v1]; rw [hnx, prevV_nextV hn2]
      have hd_prev : dPlus n a0 (prevV a0) = n - 1 := by
        rw [dPlus_eq_ite, prevV_val_eq hn2]
        have ha := a0.isLt
        split_ifs <;> omega
      have hv1_ne : a0 ≠ v1 := by
        intro h; rw [← h, sub_self] at hdiff01; omega
      have hne := pgt_ne_dPlus hs hv1_ne
      simp only [Equiv.Perm.one_apply] at hne
      rw [hv1_eq, hd_prev] at hne
      rw [hv1_eq] at hdiff01
      exact hne (by omega)
    have hnot_n1 : dPlus n a0 a1 ≠ n - 1 := by
      intro hdn1
      have hsym := dPlus_add_symm ha_eq
      have hd1 : dPlus n a1 a0 = 1 := by omega
      have hnx := (dPlus_eq_one_iff hn2 a1 a0).mp hd1
      have hv0_eq : v0 = prevV a1 := by dsimp [v0]; rw [hnx, prevV_nextV hn2]
      have hd_prev : dPlus n a1 (prevV a1) = n - 1 := by
        rw [dPlus_eq_ite, prevV_val_eq hn2]
        have ha := a1.isLt
        split_ifs <;> omega
      have hv0_ne : a1 ≠ v0 := by
        intro h; rw [← h, sub_self] at hdiff10; omega
      have hne := pgt_ne_dPlus hs hv0_ne
      simp only [Equiv.Perm.one_apply] at hne
      rw [hv0_eq, hd_prev] at hne
      rw [hv0_eq] at hdiff10
      exact hne (by omega)
    have hd01_ge2 : 2 ≤ dPlus n a0 a1 := by omega
    have hd01_le_n2 : dPlus n a0 a1 ≤ n - 2 := by omega
    have hd_a0_v1 : dPlus n a0 v1 = dPlus n a0 a1 - 2 := by
      dsimp [v1]
      have hmid : dPlus n a0 (prevV a1) = dPlus n a0 a1 - 1 := dPlus_prevV hn2 hd01_ge2
      have hge1 : 2 ≤ dPlus n a0 (prevV a1) := by
        have := hd01_ge2
        by_contra hlt2
        have hd2 : dPlus n a0 a1 = 2 := by omega
        have ha1_eq := dPlus_eq_two_imp (by omega) hd2
        have hv1_eq : v1 = a0 := by dsimp [v1]; rw [ha1_eq, prevV_nextV hn2]
        rw [hv1_eq, sub_self] at hdiff01
        omega
      rw [dPlus_prevV hn2 hge1, hmid]
      omega
    have hv1_pos : 1 ≤ dPlus n a0 v1 := by
      by_cases h0' : dPlus n a0 v1 = 0
      · have heq := (dPlus_eq_zero_iff a0 v1).mp h0'
        rw [← heq, sub_self] at hdiff01
        omega
      · omega
    have hv1_W : v1 ∈ Finset.univ.filter (fun p => pgt 1 s a0 p) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v1, ?_⟩
      dsimp [pgt]
      omega
    have ha1_W : a1 ∈ Finset.univ.filter (fun p => pgt 1 s a0 p) :=
      hall0 a1 (by
        by_contra hlt_d
        have hd_a1_le : dPlus n a0 w0 ≤ dPlus n a0 v1 := hmin0 v1 hv1_W
        omega) hd01_le_n2
    have ha1_pgt : pgt 1 s a0 a1 := (Finset.mem_filter.mp ha1_W).2
    dsimp [pgt] at ha1_pgt
    omega

private lemma finRotate_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (p : Fin n) :
    ((finRotate n ^ k) p).val = (p.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt p.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
    have hv1 : (1 : Fin n).val = 1 % n := rfl
    have hmod : (((finRotate n ^ k) p + 1 : Fin n).val) =
        (((finRotate n ^ k) p).val + 1) % n := by
      rw [Fin.val_add, hv1, Nat.add_mod_mod]
    rw [hmod, ih, Nat.mod_add_mod]
    simp [add_assoc]

private lemma finRotate_pow_one {n : ℕ} : finRotate n ^ 1 = finRotate n :=
  pow_one (finRotate n)

private lemma finRotate_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    finRotate n ^ (n - 1) = (finRotate n)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  apply Equiv.Perm.ext
  intro p
  apply (finRotate n).injective
  have h1 : (finRotate n) (((finRotate n)⁻¹) p) = p := Equiv.apply_symm_apply (finRotate n) p
  rw [h1, ← Equiv.Perm.mul_apply, ← pow_succ', show (n - 1) + 1 = n by omega]
  apply Fin.ext
  rw [finRotate_pow_apply]
  have hp := p.isLt
  have h2 : (p.val + n) % n = p.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  exact h2

private lemma revV_val_modEq {n : ℕ} (x : Fin n) :
    ((revV x).val : ℤ) ≡ -(x.val : ℤ) [ZMOD n] := by
  rw [revV_val_eq]
  split_ifs with hx
  · rw [hx]; simp
  · dsimp [Int.ModEq]
    have h1 : (((n - x.val : ℕ) : ℤ)) = -(x.val : ℤ) + 1 * (n : ℤ) := by
      have := x.isLt; omega
    rw [h1, Int.add_mul_emod_self_right]

private lemma revPerm_finRotate_pow {n : ℕ} [NeZero n] (k : ℕ) (hk : k ≤ n) :
    revPerm (finRotate n ^ k) = finRotate n ^ (n - k) := by
  apply Equiv.Perm.ext
  intro p
  apply Fin.ext
  rw [revPerm_apply]
  have h1 := revV_val_modEq ((finRotate n ^ k) (revV p))
  have h2 : (((finRotate n ^ k) (revV p)).val : ℤ) ≡ ((revV p).val : ℤ) + k [ZMOD n] := by
    rw [finRotate_pow_apply]
    dsimp [Int.ModEq]
    rw [Int.emod_emod]
  have h3 := revV_val_modEq p
  have h4 : (((finRotate n ^ (n - k)) p).val : ℤ) ≡ (p.val : ℤ) + (n - k : ℕ) [ZMOD n] := by
    rw [finRotate_pow_apply]
    dsimp [Int.ModEq]
    rw [Int.emod_emod]
  have h5 : -(((revV p).val : ℤ) + k) ≡ (p.val : ℤ) + (n - k : ℕ) [ZMOD n] := by
    have ha := (Int.ModEq.neg h3).sub_right (k : ℤ)
    have hb : (p.val : ℤ) - (k : ℤ) =
        ((p.val : ℤ) + (n - k : ℕ)) + (-1) * (n : ℤ) := by
      have : (k : ℤ) ≤ n := by exact_mod_cast hk
      omega
    have hc : ((p.val : ℤ) + (n - k : ℕ)) + (-1) * (n : ℤ) ≡
        (p.val : ℤ) + (n - k : ℕ) [ZMOD n] := by
      dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
    have hd : -(((revV p).val : ℤ) + k) = -((revV p).val : ℤ) - k := by ring
    rw [hd]
    have hha : - -(p.val : ℤ) - k = (p.val : ℤ) - k := by ring
    rw [hha] at ha
    exact ha.trans (hb ▸ hc)
  have hmod : ((revV ((finRotate n ^ k) (revV p))).val : ℤ) ≡
      (((finRotate n ^ (n - k)) p).val : ℤ) [ZMOD n] :=
    (h1.trans (Int.ModEq.neg h2)).trans (h5.trans h4.symm)
  dsimp [Int.ModEq] at hmod
  have ha := (revV ((finRotate n ^ k) (revV p))).isLt
  have hb := ((finRotate n ^ (n - k)) p).isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at hmod
  exact_mod_cast hmod

private lemma routableIn_finRotate_pow_half {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkh : k ≤ n / 2) :
    RoutableIn (n - 2) (finRotate n ^ k) := by
  have : NeZero n := ⟨by omega⟩
  let sbase : Fin n → ℤ := fun p => if p.val < n - k then (k : ℤ) else (k : ℤ) - n
  have hbase_sum : ∑ p : Fin n, sbase p = 0 := by
    have h1 : ∀ p : Fin n, sbase p = (k : ℤ) - if p.val < n - k then 0 else (n : ℤ) := by
      intro p; dsimp [sbase]; split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k)).card = k := by
      have him : (Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k)).image Fin.val =
          Finset.Icc (n - k) (n - 1) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · rintro ⟨p, hp, rfl⟩; have := p.isLt; omega
        · rintro ⟨hlo, hhi⟩
          exact ⟨⟨i, by omega⟩, by rw [Fin.val_mk]; omega, Fin.val_mk _⟩
      have hcard := Finset.card_image_of_injective
        (Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k)) Fin.val_injective
      rw [him, Nat.card_Icc] at hcard
      omega
    have hsub : ∑ p : Fin n, (if p.val < n - k then (0 : ℤ) else n) = (k : ℤ) * n := by
      have hfilter : ∑ p : Fin n, (if p.val < n - k then (0 : ℤ) else (n : ℤ)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k), (n : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin n => ¬ p.val < n - k)]
        have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin n => ¬ ¬ p.val < n - k),
            (if p.val < n - k then (0 : ℤ) else (n : ℤ)) = 0 := by
          apply Finset.sum_eq_zero; intro p hp
          have := (Finset.mem_filter.mp hp).2
          simp [not_not.mp this]
        have hone : ∑ p ∈ Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k),
            (if p.val < n - k then (0 : ℤ) else (n : ℤ)) =
            ∑ _p ∈ Finset.univ.filter (fun p : Fin n => ¬ p.val < n - k), (n : ℤ) := by
          apply Finset.sum_congr rfl; intro p hp
          have := (Finset.mem_filter.mp hp).2
          simp [this]
        rw [hone, hzero, add_zero]
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, hcnt]
    rw [hsub]; ring
  have hbase_valid : ValidState n (finRotate n ^ k) 1 sbase := by
    refine ⟨⟨hbase_sum, fun p => ?_, fun p => ?_, fun p => ?_⟩, fun p q => ?_⟩
    · simp only [Equiv.Perm.one_apply, finRotate_pow_apply]
      have hmod : (((p.val + k) % n : ℕ) : ℤ) ≡ (p.val : ℤ) + k [ZMOD n] := by
        dsimp [Int.ModEq]; rw [Int.emod_emod]
      refine (Int.ModEq.trans ?_ hmod.symm)
      dsimp [sbase]
      split_ifs
      · rfl
      · have heq : (p.val : ℤ) + ((k : ℤ) - n) = ((p.val : ℤ) + k) + (-1) * (n : ℤ) := by
          ring
        rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
    · dsimp [sbase]; split_ifs <;> omega
    · dsimp [sbase]; split_ifs <;> omega
    · dsimp [sbase]; split_ifs <;> omega
  let p1 : Fin n := ⟨1, by omega⟩
  let qnk : Fin n := ⟨n - k, by omega⟩
  have hp1_v : p1.val = 1 := Fin.val_mk _
  have hqnk_v : qnk.val = n - k := Fin.val_mk _
  have hpq : p1 ≠ qnk := by intro h; have := congrArg Fin.val h; omega
  have hdiff : sbase p1 - sbase qnk = n := by
    dsimp [sbase]
    have h1 : p1.val < n - k := by omega
    have h2 : ¬ qnk.val < n - k := by omega
    simp only [h1, h2, ite_true, ite_false]
    ring
  let s0 := flipSpin n sbase p1 qnk
  have hs0 : ValidState n (finRotate n ^ k) 1 s0 := flip_valid hbase_valid hpq hdiff
  let off : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by omega)⟩
  have hoff_v : off.val = k % 2 := Fin.val_mk _
  refine routableIn_of_not_badAt heven hn6 off hs0 (fun a hbad => ?_)
  have hs0_val : ∀ x : Fin n, s0 x =
      if x.val = 0 ∨ (2 ≤ x.val ∧ x.val ≤ n - k) then (k : ℤ) else (k : ℤ) - n := by
    intro x
    dsimp [s0, flipSpin, sbase]
    have hx := x.isLt
    by_cases hx1 : x = p1
    · have hv : x.val = 1 := by rw [hx1, hp1_v]
      have hlt : p1.val < n - k := by omega
      simp only [hx1, ite_true, hlt]
      omega
    · by_cases hxnk : x = qnk
      · have hv : x.val = n - k := by rw [hxnk, hqnk_v]
        have hnot : ¬ qnk.val < n - k := by omega
        simp only [hxnk, ite_false, ite_true, hnot]
        omega
      · have hv1 : x.val ≠ 1 := fun h => hx1 (Fin.ext (by omega))
        have hvnk : x.val ≠ n - k := fun h => hxnk (Fin.ext (by omega))
        simp only [hx1, hxnk, ite_false]
        split_ifs <;> first | rfl | omega
  let W0 := Finset.univ.filter (fun p => pgt 1 s0 a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s0 p a)
  obtain ⟨w, hwW, hd_pos, hd_lt, hR_pos, hRG, hLR, hLG, _⟩ := badAt_extract off a hbad
  have ha_in_P : a.val = 0 ∨ (2 ≤ a.val ∧ a.val ≤ n - k) := by
    by_contra hQ
    have hsa : s0 a = (k : ℤ) - n := by rw [hs0_val a]; split_ifs; omega
    have hw_pgt : pgt 1 s0 a w := (Finset.mem_filter.mp hwW).2
    dsimp [pgt] at hw_pgt
    have hsw : (k : ℤ) - n ≤ s0 w := by rw [hs0_val w]; split_ifs <;> omega
    omega
  have hU0_card : U0.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    dsimp [pgt]
    have hsa : s0 a = (k : ℤ) := by rw [hs0_val a]; split_ifs; omega
    have hsp : s0 p ≤ (k : ℤ) := by rw [hs0_val p]; split_ifs <;> omega
    omega
  have hW0_iff : ∀ p : Fin n, p ∈ W0 ↔ (p.val = 1 ∨ n - k + 1 ≤ p.val) := by
    intro p
    simp only [W0, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [pgt]
    have hsa : s0 a = (k : ℤ) := by rw [hs0_val a]; split_ifs; omega
    have hsp := hs0_val p
    have hp := p.isLt
    by_cases hP : p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ n - k)
    · have hsp_k : s0 p = (k : ℤ) := by rw [hsp]; split_ifs; omega
      rw [hsa, hsp_k]
      constructor <;> intro h <;> omega
    · have hsp_kn : s0 p = (k : ℤ) - n := by rw [hsp]; split_ifs; omega
      rw [hsa, hsp_kn]
      have hlt_ap := dPlus_lt a p
      constructor <;> intro h <;> omega
  have hw_in_Q : w.val = 1 ∨ n - k + 1 ≤ w.val := (hW0_iff w).mp hwW
  let d := dPlus n a w
  let L := W0.filter (fun v => dPlus n a v < d)
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter (fun v => v ∉ W0)
  change L.card + Ge.card ≤
      (if ((a.val : ℤ) + (d : ℤ) + off.val) % 2 = 0 then (1 : ℤ) else 0) + (U0.card : ℤ)
      at hLG
  have hLG' : L.card + Ge.card ≤
      if ((a.val : ℤ) + d + off.val) % 2 = 0 then 1 else 0 := by
    rw [hU0_card, Nat.cast_zero, add_zero] at hLG
    by_cases hpar : ((a.val : ℤ) + d + off.val) % 2 = 0
    · simp only [hpar, ite_true] at hLG ⊢; omega
    · simp only [hpar, ite_false] at hLG ⊢; omega
  let v0 : Fin n := ⟨0, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let vnk : Fin n := ⟨n - k, by omega⟩
  let vnk1 : Fin n := ⟨n - k + 1, by omega⟩
  have hv0_v : v0.val = 0 := Fin.val_mk _
  have hv2_v : v2.val = 2 := Fin.val_mk _
  have hvnk_v : vnk.val = n - k := Fin.val_mk _
  have hvnk1_v : vnk1.val = n - k + 1 := Fin.val_mk _
  rcases ha_in_P with ha0 | ⟨ha2, hank⟩
  · have ha_eq : a = v0 := Fin.ext (by omega)
    have hd_val : ∀ v : Fin n, dPlus n a v = v.val := by
      intro v; rw [ha_eq, dPlus_eq_ite, hv0_v]; simp
    have hp2 : v2 ∉ W0 := by rw [hW0_iff, hv2_v]; omega
    have hpnk : vnk ∉ W0 := by rw [hW0_iff, hvnk_v]; omega
    rcases hw_in_Q with hw1 | hwnk
    · have hd1 : d = 1 := by dsimp [d]; rw [hd_val w, hw1]
      have hG2 : 2 ≤ Ge.card := by
        have hsub : ({v2, vnk} : Finset (Fin n)) ⊆ Ge := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp only [Ge, Finset.mem_filter, Finset.mem_univ, true_and]
          · exact ⟨by rw [hd_val, hv2_v, hd1]; omega, hp2⟩
          · exact ⟨by rw [hd_val, hvnk_v, hd1]; omega, hpnk⟩
        have hne : v2 ≠ vnk := by intro h; have := congrArg Fin.val h; omega
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this
        exact this
      split_ifs at hLG' <;> omega
    · have hdw_ge : n - k + 1 ≤ d := by dsimp [d]; rw [hd_val w]; exact hwnk
      have h1L : p1 ∈ L := by
        simp only [L, Finset.mem_filter, hW0_iff, hd_val, hp1_v]
        exact ⟨Or.inl trivial, by omega⟩
      by_cases hdw_eq : d = n - k + 1
      · have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨_, h1L⟩
        have hpar : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
          by_contra h
          simp [h] at hLG'
          omega
        rcases heven with ⟨m, hm⟩
        have hn_ev : (n : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
        have hk_div : ((k % 2 : ℕ) : ℤ) + (k : ℤ) =
            2 * (k : ℤ) - 2 * ((k / 2 : ℕ) : ℤ) := by
          omega
        have ho : (off.val : ℤ) = ((k % 2 : ℕ) : ℤ) := by rw [hoff_v]
        rw [ha0, hdw_eq, ho] at hpar
        omega
      · have hnk1L : vnk1 ∈ L := by
          simp only [L, Finset.mem_filter, hW0_iff, hd_val, hvnk1_v]
          exact ⟨Or.inr (by omega), by omega⟩
        have hne : p1 ≠ vnk1 := by intro h; have := congrArg Fin.val h; omega
        have hL2 : 2 ≤ L.card := by
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨h1L, Finset.singleton_subset_iff.mpr hnk1L⟩)
          rw [Finset.card_pair hne] at this
          exact this
        split_ifs at hLG' <;> omega
  · have hd_le : ∀ v : Fin n, a.val ≤ v.val → dPlus n a v = v.val - a.val := by
      intro v hv; rw [dPlus_eq_ite]; simp [hv]
    have hd_gt : ∀ v : Fin n, v.val < a.val → dPlus n a v = v.val + n - a.val := by
      intro v hv; rw [dPlus_eq_ite]; split_ifs with h
      · omega
      · rfl
    have hp0_notW : v0 ∉ W0 := by rw [hW0_iff, hv0_v]; omega
    rcases hw_in_Q with hw1 | hwnk
    · have hdw : d = 1 + n - a.val := by dsimp [d]; rw [hd_gt w (by omega), hw1]
      have hnk1_L : vnk1 ∈ L := by
        simp only [L, Finset.mem_filter, hW0_iff, hvnk1_v]
        exact ⟨Or.inr (by omega), by rw [hd_le _ (by omega), hvnk1_v, hdw]; omega⟩
      by_cases hk3 : 3 ≤ k
      · let vnk2 : Fin n := ⟨n - k + 2, by omega⟩
        have hvnk2_v : vnk2.val = n - k + 2 := Fin.val_mk _
        have hnk2_L : vnk2 ∈ L := by
          simp only [L, Finset.mem_filter, hW0_iff, hvnk2_v]
          exact ⟨Or.inr (by omega), by rw [hd_le _ (by omega), hvnk2_v, hdw]; omega⟩
        have hne : vnk1 ≠ vnk2 := by intro h; have := congrArg Fin.val h; omega
        have hL2 : 2 ≤ L.card := by
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hnk1_L, Finset.singleton_subset_iff.mpr hnk2_L⟩)
          rw [Finset.card_pair hne] at this
          exact this
        split_ifs at hLG' <;> omega
      · have hk_eq : k = 2 := by omega
        have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨_, hnk1_L⟩
        by_cases ha3 : 3 ≤ a.val
        · have hp2_notW : v2 ∉ W0 := by rw [hW0_iff, hv2_v]; omega
          have hp2_G : v2 ∈ Ge := by
            simp only [Ge, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hd_gt _ (by omega), hv2_v, hdw]; omega, hp2_notW⟩
          have hG1 : 1 ≤ Ge.card := Finset.card_pos.mpr ⟨_, hp2_G⟩
          split_ifs at hLG' <;> omega
        · have ha_eq2 : a.val = 2 := by omega
          have hpar : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
            by_contra h
            simp [h] at hLG'
            omega
          rcases heven with ⟨m, hm⟩
          have hn_ev : (n : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
          have ho : (off.val : ℤ) = ((k % 2 : ℕ) : ℤ) := by rw [hoff_v]
          rw [ha_eq2, hdw, ha_eq2, ho, hk_eq] at hpar
          omega
    · have hdw : d = w.val - a.val := by dsimp [d]; rw [hd_le w (by omega)]
      have hp0_G : v0 ∈ Ge := by
        simp only [Ge, Finset.mem_filter, Finset.mem_univ, true_and]
        have := w.isLt
        exact ⟨by rw [hd_gt _ (by omega), hv0_v, hdw]; omega, hp0_notW⟩
      have hG1 : 1 ≤ Ge.card := Finset.card_pos.mpr ⟨_, hp0_G⟩
      by_cases ha3 : 3 ≤ a.val
      · have hp2_notW : v2 ∉ W0 := by rw [hW0_iff, hv2_v]; omega
        have hp2_G : v2 ∈ Ge := by
          simp only [Ge, Finset.mem_filter, Finset.mem_univ, true_and]
          have := w.isLt
          exact ⟨by rw [hd_gt _ (by omega), hv2_v, hdw]; omega, hp2_notW⟩
        have hne : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; omega
        have hG2 : 2 ≤ Ge.card := by
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hp0_G, Finset.singleton_subset_iff.mpr hp2_G⟩)
          rw [Finset.card_pair hne] at this
          exact this
        split_ifs at hLG' <;> omega
      · have ha_eq2 : a.val = 2 := by omega
        by_cases hw_min : w.val = n - k + 1
        · have hpar : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
            by_contra h
            simp [h] at hLG'
            omega
          rcases heven with ⟨m, hm⟩
          have hn_ev : (n : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
          have ho : (off.val : ℤ) = ((k % 2 : ℕ) : ℤ) := by rw [hoff_v]
          have hk_div : ((k % 2 : ℕ) : ℤ) + (k : ℤ) =
              2 * (k : ℤ) - 2 * ((k / 2 : ℕ) : ℤ) := by
            omega
          rw [ha_eq2, hdw, hw_min, ha_eq2, ho] at hpar
          omega
        · have hnk1_L : vnk1 ∈ L := by
            simp only [L, Finset.mem_filter, hW0_iff, hvnk1_v]
            exact ⟨Or.inr (by omega), by rw [hd_le _ (by omega), hvnk1_v, hdw]; omega⟩
          have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨_, hnk1_L⟩
          split_ifs at hLG' <;> omega

private lemma routableIn_finRotate_pow {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {k : ℕ} (hk : k = 0 ∨ (2 ≤ k ∧ k ≤ n - 2)) :
    RoutableIn (n - 2) (finRotate n ^ k) := by
  have : NeZero n := ⟨by omega⟩
  rcases hk with rfl | ⟨hk2, hkn2⟩
  · refine ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h), by simp⟩
  · by_cases hkh : k ≤ n / 2
    · exact routableIn_finRotate_pow_half heven hn6 hk2 hkh
    · have hrev := routableIn_finRotate_pow_half heven hn6 (k := n - k) (by omega) (by omega)
      rw [← revPerm_finRotate_pow k (by omega)] at hrev
      exact routableIn_revPerm (by omega) hrev

private lemma z_injOn_of_modEq {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (a : Fin n) {A : Finset (Fin n)} {z : Fin n → ℤ}
    (hmod : ∀ p ∈ A, z p ≡ (dPlus n a p : ℤ) + s p [ZMOD n]) :
    Set.InjOn z A := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  intro p hp q hq heq
  have h1 : (dPlus n a p : ℤ) + s p ≡ (dPlus n a q : ℤ) + s q [ZMOD n] := by
    have ha := (hmod p hp).symm
    rw [heq] at ha
    exact ha.trans (hmod q hq)
  have h2 := h1.add_left (a.val : ℤ)
  have hp_mod : (a.val : ℤ) + ((dPlus n a p : ℤ) + s p) ≡ ((π p).val : ℤ) [ZMOD n] := by
    have hadd : (a.val : ℤ) + ((dPlus n a p : ℤ) + s p) =
        ((a.val : ℤ) + dPlus n a p) + s p := by ring
    rw [hadd]
    have hdp := (dPlus_modEq a p).add_right (s p)
    have hsp := hs.mod_eq p
    simp only [Equiv.Perm.one_apply] at hsp
    exact hdp.trans hsp
  have hq_mod : (a.val : ℤ) + ((dPlus n a q : ℤ) + s q) ≡ ((π q).val : ℤ) [ZMOD n] := by
    have hadd : (a.val : ℤ) + ((dPlus n a q : ℤ) + s q) =
        ((a.val : ℤ) + dPlus n a q) + s q := by ring
    rw [hadd]
    have hdp := (dPlus_modEq a q).add_right (s q)
    have hsq := hs.mod_eq q
    simp only [Equiv.Perm.one_apply] at hsq
    exact hdp.trans hsq
  have hpi := (hp_mod.symm.trans h2).trans hq_mod
  dsimp [Int.ModEq] at hpi
  have hltp := (π p).isLt; have hltq := (π q).isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltp),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltq)] at hpi
  exact π.injective (Fin.ext (by exact_mod_cast hpi))

private lemma sum_eq_sum_of_range_image {ι : Type*} (A : Finset ι) (z t : ι → ℤ) (L : ℤ)
    (hz_inj : Set.InjOn z A) (ht_inj : Set.InjOn t A)
    (hz_bnd : ∀ p ∈ A, L ≤ z p ∧ z p < L + A.card)
    (ht_bnd : ∀ p ∈ A, L ≤ t p ∧ t p < L + A.card) :
    ∑ p ∈ A, z p = ∑ p ∈ A, t p := by
  let f : ℕ → ℤ := fun j => L + (j : ℤ)
  let tgt := (Finset.range A.card).image f
  have hf_inj : Function.Injective f := fun i j h => by dsimp [f] at h; omega
  have hcard_tgt : tgt.card = A.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hz_sub : A.image z ⊆ tgt := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hb := hz_bnd p hp
    refine Finset.mem_image.mpr ⟨(z p - L).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [f]; omega
  have ht_sub : A.image t ⊆ tgt := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hb := ht_bnd p hp
    refine Finset.mem_image.mpr ⟨(t p - L).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [f]; omega
  have hz_eq : A.image z = tgt := by
    apply Finset.eq_of_subset_of_card_le hz_sub
    rw [hcard_tgt, Finset.card_image_of_injOn hz_inj]
  have ht_eq : A.image t = tgt := by
    apply Finset.eq_of_subset_of_card_le ht_sub
    rw [hcard_tgt, Finset.card_image_of_injOn ht_inj]
  rw [← Finset.sum_image (f := fun x : ℤ => x) (by simpa using hz_inj), hz_eq, ← ht_eq,
    Finset.sum_image (f := fun x : ℤ => x) (by simpa using ht_inj)]

private lemma eq_const_of_sum_le {ι : Type*} (A : Finset ι) (s : ι → ℤ) (c : ℤ)
    (hle : ∀ p ∈ A, s p ≤ c) (hsum : ∑ p ∈ A, s p = (A.card : ℤ) * c) :
    ∀ p ∈ A, s p = c := by
  have hzero : ∑ p ∈ A, (c - s p) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p hp => by have := hle p hp; omega)] at hzero
  intro p hp
  have := hzero p hp
  omega

private lemma eq_const_of_le_sum {ι : Type*} (A : Finset ι) (s : ι → ℤ) (c : ℤ)
    (hle : ∀ p ∈ A, c ≤ s p) (hsum : ∑ p ∈ A, s p = (A.card : ℤ) * c) :
    ∀ p ∈ A, s p = c := by
  have hzero : ∑ p ∈ A, (s p - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p hp => by have := hle p hp; omega)] at hzero
  intro p hp
  have := hzero p hp
  omega

private lemma routableIn_or_rot_of_X_empty {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ} (hs : ValidState n π 1 s)
    (p0 q0 : Fin n) (M : ℤ) (hp0 : s p0 = M) (hq0 : s q0 = M - n)
    (hX : ∀ r : Fin n, s r = M ∨ s r = M - n) :
    RoutableIn (n - 2) π ∨ π = finRotate n ∨ π = (finRotate n)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  let Q := Finset.univ.filter (fun r : Fin n => s r = M - n)
  have hs_rew : ∀ r : Fin n, s r = M - if r ∈ Q then (n : ℤ) else 0 := by
    intro r
    by_cases hr : r ∈ Q
    · have := (Finset.mem_filter.mp hr).2
      simp [hr, this]
    · have hneq : s r ≠ M - n := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
      have := (hX r).resolve_right hneq
      simp [hr, this]
  have hsum_Q : ∑ r : Fin n, (if r ∈ Q then (n : ℤ) else 0) = (Q.card : ℤ) * n := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : (n : ℤ) * M - (Q.card : ℤ) * n = 0 := by
    have h := hs.sum_zero
    simp_rw [hs_rew] at h
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_Q] at h
    exact h
  let k : ℕ := Q.card
  have hM_eq : M = (k : ℤ) := by
    have h1 : (n : ℤ) * (M - (k : ℤ)) = 0 := by dsimp [k]; linarith
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    have := mul_eq_zero.mp h1
    omega
  have hq0_in : q0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ q0, hq0⟩
  have hp0_not : p0 ∉ Q := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨q0, hq0_in⟩
  have hk_lt : k < n := by
    have : Q ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (by
      intro hall; exact hp0_not (hall ▸ Finset.mem_univ p0))
    have := Finset.card_lt_card this
    rwa [Finset.card_fin] at this
  have hpi_eq : π = finRotate n ^ k := by
    apply Equiv.Perm.ext
    intro r
    apply Fin.ext
    have hmod_r : s r ≡ (k : ℤ) [ZMOD n] := by
      rw [hs_rew r, hM_eq]
      split_ifs
      · have heq : (k : ℤ) - n = (k : ℤ) + (-1) * (n : ℤ) := by ring
        rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
      · simp [Int.ModEq]
    have hm := hs.mod_eq r
    simp only [Equiv.Perm.one_apply] at hm
    have h1 : (r.val : ℤ) + k ≡ ((π r).val : ℤ) [ZMOD n] :=
      ((Int.ModEq.refl (r.val : ℤ)).add hmod_r).symm.trans hm
    have h2 : (((finRotate n ^ k) r).val : ℤ) ≡ (r.val : ℤ) + k [ZMOD n] := by
      rw [finRotate_pow_apply]
      dsimp [Int.ModEq]; rw [Int.emod_emod]
    have h3 := h2.trans h1
    dsimp [Int.ModEq] at h3
    have ha := ((finRotate n ^ k) r).isLt
    have hb := (π r).isLt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ha),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hb)] at h3
    exact_mod_cast h3.symm
  by_cases hk1 : k = 1
  · right; left; rw [hpi_eq, hk1, finRotate_pow_one]
  · by_cases hkn1 : k = n - 1
    · right; right; rw [hpi_eq, hkn1, finRotate_pow_sub_one (by omega)]
    · left; rw [hpi_eq]; exact routableIn_finRotate_pow heven hn6 (Or.inr ⟨by omega, by omega⟩)

private lemma P_bad_structure {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (hX : ∃ x : Fin n, M - n < s x ∧ s x < M)
    (off : Fin 2) (a : Fin n) (haP : s a = M) (hbad : BadAt n s off a) :
    ∃ w ∈ Finset.univ.filter (fun p => pgt 1 s a p),
      let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
      let d := dPlus n a w
      let L := W0.filter (fun v => dPlus n a v < d)
      let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter
        (fun v => v ∉ W0)
      ((a.val : ℤ) + d + off.val) % 2 = 0 ∧
      (∀ p : Fin n, s p = M → p ≠ a → dPlus n a p < d) ∧
      ((Ge.card = 0 ∧ L.card = 1 ∧ (∀ v : Fin n, d ≤ dPlus n a v → s v = M - n)) ∨
       (Ge.card = 1 ∧ L.card = 0 ∧
         ∃ g : Fin n, d ≤ dPlus n a g ∧ g ∉ W0 ∧ M - n < s g ∧ s g < M ∧
           ∀ v : Fin n, d ≤ dPlus n a v → v ≠ g → v ∈ W0)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
  obtain ⟨w, hwW, hd_pos, hd_lt, hR_pos, hRG, hLR, hLG, _⟩ := badAt_extract off a hbad
  let d := dPlus n a w
  let L := W0.filter (fun v => dPlus n a v < d)
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter (fun v => v ∉ W0)
  have hU0_empty : U0.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    dsimp [pgt]
    have hsp := (hbnd p).2
    omega
  change (L.card : ℤ) + (Ge.card : ℤ) ≤
    (if ((a.val : ℤ) + (d : ℤ) + off.val) % 2 = 0 then (1 : ℤ) else 0) +
      (U0.card : ℤ) at hLG
  rw [hU0_empty, Nat.cast_zero, add_zero] at hLG
  have hLG_le : L.card + Ge.card ≤ 1 := by split_ifs at hLG <;> omega
  have hall_L_eq_M : L.card = 0 →
      ∀ v : Fin n, dPlus n a v < d → s v = M := by
    intro hL0 v hvd
    let A2 := Finset.univ.filter (fun p : Fin n => dPlus n a p < d)
    have hA2_card : A2.card = d := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun p : Fin n => dPlus n a p < d)
      have hnot : {p ∈ (Finset.univ : Finset (Fin n)) | ¬ dPlus n a p < d} =
          Finset.univ.filter (fun p : Fin n => d ≤ dPlus n a p) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hnot, dPlus_card_ge a (by omega), Finset.card_fin] at hc
      change A2.card + (n - d) = n at hc
      omega
    have hnotW : ∀ p ∈ A2, p ∉ W0 := by
      intro p hp hpW
      have hpL : p ∈ L := Finset.mem_filter.mpr ⟨hpW, (Finset.mem_filter.mp hp).2⟩
      have hpos : 0 < L.card := Finset.card_pos.mpr ⟨p, hpL⟩
      omega
    let z : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + s p
    let t : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + M
    have hz_bnd : ∀ p ∈ A2, M ≤ z p ∧ z p < M + A2.card := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      have hsp := hbnd p
      by_cases hpa : p = a
      · subst hpa; dsimp [z]; rw [dPlus_self, haP]; omega
      · have hnp := hnotW p hp
        have hnot_pgt : ¬ pgt 1 s a p := fun h =>
          hnp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        dsimp [pgt] at hnot_pgt
        have hne := pgt_ne_dPlus hs (Ne.symm hpa)
        simp only [Equiv.Perm.one_apply] at hne
        dsimp [z]
        omega
    have hz_inj : Set.InjOn z A2 :=
      z_injOn_of_modEq hs a fun p _ => Int.ModEq.refl _
    have ht_inj : Set.InjOn t A2 := fun p _ q _ heq =>
      dPlus_inj_right a (by
        dsimp [t] at heq; exact_mod_cast (by omega : (dPlus n a p : ℤ) = dPlus n a q))
    have ht_bnd : ∀ p ∈ A2, M ≤ t p ∧ t p < M + A2.card := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      dsimp [t]; omega
    have hsum := sum_eq_sum_of_range_image A2 z t M hz_inj ht_inj hz_bnd ht_bnd
    have hsum_s : ∑ p ∈ A2, s p = (A2.card : ℤ) * M := by
      have hz' : ∑ p ∈ A2, z p = (∑ p ∈ A2, (dPlus n a p : ℤ)) + ∑ p ∈ A2, s p := by
        dsimp [z]; rw [Finset.sum_add_distrib]
      have ht' : ∑ p ∈ A2, t p = (∑ p ∈ A2, (dPlus n a p : ℤ)) + (A2.card : ℤ) * M := by
        dsimp [t]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      omega
    exact eq_const_of_sum_le A2 s M (fun p _ => (hbnd p).2) hsum_s v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvd⟩)
  have hG0_Q : Ge.card = 0 → ∀ v : Fin n, d ≤ dPlus n a v → s v = M - n := by
    intro hG0 v hvd
    let A1 := Finset.univ.filter (fun p : Fin n => d ≤ dPlus n a p)
    have hA1_card : A1.card = n - d := dPlus_card_ge a (by omega)
    have hsubW : ∀ p ∈ A1, p ∈ W0 := by
      intro p hp
      by_contra hnp
      have hpG : p ∈ Ge := Finset.mem_filter.mpr ⟨hp, hnp⟩
      have hpos : 0 < Ge.card := Finset.card_pos.mpr ⟨p, hpG⟩
      omega
    let z : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + s p
    let t : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + (M - n)
    have hz_bnd : ∀ p ∈ A1, M - n + d ≤ z p ∧ z p < (M - n + d) + A1.card := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      have hp_pgt : pgt 1 s a p := (Finset.mem_filter.mp (hsubW p hp)).2
      have hsp := hbnd p
      dsimp [pgt] at hp_pgt
      dsimp [z]
      omega
    have hz_inj : Set.InjOn z A1 :=
      z_injOn_of_modEq hs a fun p _ => Int.ModEq.refl _
    have ht_inj : Set.InjOn t A1 := fun p _ q _ heq =>
      dPlus_inj_right a (by
        dsimp [t] at heq; exact_mod_cast (by omega : (dPlus n a p : ℤ) = dPlus n a q))
    have ht_bnd : ∀ p ∈ A1, M - n + d ≤ t p ∧ t p < (M - n + d) + A1.card := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      have := dPlus_lt a p
      dsimp [t]; omega
    have hsum := sum_eq_sum_of_range_image A1 z t (M - n + d) hz_inj ht_inj hz_bnd ht_bnd
    have hsum_s : ∑ p ∈ A1, s p = (A1.card : ℤ) * (M - n) := by
      have hz' : ∑ p ∈ A1, z p = (∑ p ∈ A1, (dPlus n a p : ℤ)) + ∑ p ∈ A1, s p := by
        dsimp [z]; rw [Finset.sum_add_distrib]
      have ht' : ∑ p ∈ A1, t p =
          (∑ p ∈ A1, (dPlus n a p : ℤ)) + (A1.card : ℤ) * (M - n) := by
        dsimp [t]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      omega
    exact eq_const_of_le_sum A1 s (M - n) (fun p _ => (hbnd p).1) hsum_s v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvd⟩)
  have hnot_both0 : ¬ (Ge.card = 0 ∧ L.card = 0) := by
    rintro ⟨hG0, hL0⟩
    rcases hX with ⟨x, hxlo, hxhi⟩
    by_cases hdx : d ≤ dPlus n a x
    · have := hG0_Q hG0 x hdx; omega
    · have := hall_L_eq_M hL0 x (by omega); omega
  have hpar_eq : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
    by_contra hne
    have h0 : L.card + Ge.card ≤ 0 := by
      simp only [hne, ite_false] at hLG
      omega
    exact hnot_both0 ⟨by omega, by omega⟩
  by_cases hG0 : Ge.card = 0
  · have hL1 : L.card = 1 := by omega
    have hQ_all := hG0_Q hG0
    have hP_lt : ∀ p : Fin n, s p = M → p ≠ a → dPlus n a p < d := by
      intro p hpM hpa
      by_contra hge
      have := hQ_all p (by omega)
      omega
    exact ⟨w, hwW, hpar_eq, hP_lt, Or.inl ⟨hG0, hL1, hQ_all⟩⟩
  · have hG1 : Ge.card = 1 := by omega
    have hL0 : L.card = 0 := by omega
    obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.mp hG1
    have hg_mem : g ∈ Ge := hg_eq ▸ Finset.mem_singleton_self g
    rcases Finset.mem_filter.mp hg_mem with ⟨hgA1, hg_notW⟩
    have hg_ge : d ≤ dPlus n a g := (Finset.mem_filter.mp hgA1).2
    have hP_lt_eq := hall_L_eq_M hL0
    have hg_ne_lo : M - n < s g := by
      by_contra hle
      have hsg_eq : s g = M - n := by have := (hbnd g).1; omega
      apply hg_notW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      dsimp [pgt]
      have := dPlus_lt a g
      omega
    have hg_ne_M : s g < M := by
      by_contra hge
      have hsg_eq : s g = M := by have := (hbnd g).2; omega
      let A1 := Finset.univ.filter (fun p : Fin n => d ≤ dPlus n a p)
      have hA1_card : A1.card = n - d := dPlus_card_ge a (by omega)
      have hgA1' : g ∈ A1 := hgA1
      have hW_sub : ∀ p ∈ A1, p ≠ g → p ∈ W0 := by
        intro p hp hpne
        by_contra hnp
        have hpG : p ∈ Ge := Finset.mem_filter.mpr ⟨hp, hnp⟩
        rw [hg_eq, Finset.mem_singleton] at hpG
        exact hpne hpG
      let z : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + s p - if p = g then (n : ℤ) else 0
      let t : Fin n → ℤ := fun p => (dPlus n a p : ℤ) + (M - n)
      have hz_mod : ∀ p ∈ A1, z p ≡ (dPlus n a p : ℤ) + s p [ZMOD n] := by
        intro p _
        dsimp [z]
        split_ifs
        · have heq :
              (dPlus n a p : ℤ) + s p - n = ((dPlus n a p : ℤ) + s p) + (-1) * (n : ℤ) := by
            ring
          rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
        · simp only [sub_zero]; exact Int.ModEq.refl _
      have hz_inj : Set.InjOn z A1 := z_injOn_of_modEq hs a hz_mod
      have ht_inj : Set.InjOn t A1 := fun p _ q _ heq =>
        dPlus_inj_right a (by
          dsimp [t] at heq; exact_mod_cast (by omega : (dPlus n a p : ℤ) = dPlus n a q))
      have hz_bnd : ∀ p ∈ A1, M - n + d ≤ z p ∧ z p < (M - n + d) + A1.card := by
        intro p hp
        have hpd := (Finset.mem_filter.mp hp).2
        have hp_lt := dPlus_lt a p
        dsimp [z]
        split_ifs with hpg
        · subst hpg; rw [hsg_eq]; omega
        · have hpW := hW_sub p hp hpg
          have hp_pgt : pgt 1 s a p := (Finset.mem_filter.mp hpW).2
          have hsp := hbnd p
          dsimp [pgt] at hp_pgt
          omega
      have ht_bnd : ∀ p ∈ A1, M - n + d ≤ t p ∧ t p < (M - n + d) + A1.card := by
        intro p hp
        have hpd := (Finset.mem_filter.mp hp).2
        have := dPlus_lt a p
        dsimp [t]; omega
      have hsum := sum_eq_sum_of_range_image A1 z t (M - n + d) hz_inj ht_inj hz_bnd ht_bnd
      have hsum_ite : ∑ p ∈ A1, (if p = g then (n : ℤ) else 0) = n := by
        rw [Finset.sum_ite_eq']
        simp only [hgA1', ite_true]
      have hz' : ∑ p ∈ A1, z p =
          (∑ p ∈ A1, (dPlus n a p : ℤ)) + (∑ p ∈ A1, s p) - n := by
        dsimp [z]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_ite]
      have ht' : ∑ p ∈ A1, t p =
          (∑ p ∈ A1, (dPlus n a p : ℤ)) + (A1.card : ℤ) * (M - n) := by
        dsimp [t]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsum_erase : ∑ p ∈ A1.erase g, s p = ((A1.erase g).card : ℤ) * (M - n) := by
        have h1 := Finset.add_sum_erase A1 s hgA1'
        have h2 : ((A1.erase g).card : ℤ) = (A1.card : ℤ) - 1 := by
          rw [Finset.card_erase_of_mem hgA1']
          have hA1_pos : 0 < A1.card := Finset.card_pos.mpr ⟨g, hgA1'⟩
          omega
        rw [h2]
        have hsub_eq : ∑ p ∈ A1, s p - s g = (A1.card : ℤ) * (M - n) - (M - n) := by omega
        linarith
      have hall_erase :=
        eq_const_of_le_sum (A1.erase g) s (M - n) (fun p _ => (hbnd p).1) hsum_erase
      rcases hX with ⟨x, hxlo, hxhi⟩
      by_cases hdx : d ≤ dPlus n a x
      · have hxg : x ≠ g := fun h => by subst h; omega
        have hx_in : x ∈ A1.erase g :=
          Finset.mem_erase.mpr ⟨hxg, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdx⟩⟩
        have := hall_erase x hx_in; omega
      · have := hP_lt_eq x (by omega); omega
    have hP_lt : ∀ p : Fin n, s p = M → p ≠ a → dPlus n a p < d := by
      intro p hpM hpa
      by_contra hge
      have hpg : p ≠ g := fun h => by subst h; omega
      have hpG : p ∉ Ge := by rw [hg_eq, Finset.mem_singleton]; exact hpg
      have hpW : p ∈ W0 := by
        by_contra hnp
        exact hpG
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩, hnp⟩)
      have hp_pgt : pgt 1 s a p := (Finset.mem_filter.mp hpW).2
      dsimp [pgt] at hp_pgt
      omega
    have hW_other : ∀ v : Fin n, d ≤ dPlus n a v → v ≠ g → v ∈ W0 := by
      intro v hvd hvg
      by_contra hnp
      have hvG : v ∈ Ge := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvd⟩, hnp⟩
      rw [hg_eq, Finset.mem_singleton] at hvG
      exact hvg hvG
    exact ⟨w, hwW, hpar_eq, hP_lt,
      Or.inr ⟨hG1, hL0, g, hg_ge, hg_notW, hg_ne_lo, hg_ne_M, hW_other⟩⟩

private lemma X_bad_structure {n : ℕ} (hn6 : 6 ≤ n)
    {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (off : Fin 2) (a : Fin n) (halo : M - n < s a) (hahi : s a < M) (hbad : BadAt n s off a) :
    ∃ w ∈ Finset.univ.filter (fun p => pgt 1 s a p),
      let K : ℕ := (M - s a).toNat
      let d := dPlus n a w
      let xstar : Fin n := ⟨(a.val + (n - K)) % n, Nat.mod_lt _ a.pos⟩
      1 ≤ K ∧ K ≤ n - 1 ∧ 1 ≤ d ∧ d ≤ n - K - 1 ∧
      M = (n : ℤ) - K - d + 1 ∧
      ((a.val : ℤ) + d + off.val) % 2 = 0 ∧
      (∀ p : Fin n, n - K + 1 ≤ dPlus n a p → s p = M) ∧
      (∀ p : Fin n, d ≤ dPlus n a p → dPlus n a p ≤ n - K - 1 → s p = M - n) ∧
      dPlus n a xstar = n - K ∧ M - n < s xstar ∧ s xstar < M ∧
      M ≤ ((n - K : ℕ) : ℤ) + s xstar ∧ ((n - K : ℕ) : ℤ) + s xstar < M + d ∧
      (d = 1 → s xstar = 0) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  let W0 := Finset.univ.filter (fun p => pgt 1 s a p)
  let U0 := Finset.univ.filter (fun p => pgt 1 s p a)
  obtain ⟨w, hwW, hd_pos, hd_lt, hR_pos, _, _, _, hineq⟩ := badAt_extract off a hbad
  let K : ℕ := (M - s a).toNat
  have hK_eq : (K : ℤ) = M - s a := Int.toNat_of_nonneg (by omega)
  have hK_pos : 1 ≤ K := by omega
  have hK_lt : K ≤ n - 1 := by omega
  let d := dPlus n a w
  let R := W0.filter (fun v => d ≤ dPlus n a v)
  change (W0.card : ℤ) + n ≤ (d : ℤ) + 2 * (R.card : ℤ) +
    (if ((a.val : ℤ) + d + off.val) % 2 = 0 then 1 else 0) + (U0.card : ℤ) at hineq
  let AU := Finset.univ.filter (fun p : Fin n => n - K + 1 ≤ dPlus n a p)
  have hU_sub : U0 ⊆ AU := by
    intro u hu
    have hu_pgt : pgt 1 s u a := (Finset.mem_filter.mp hu).2
    have hua : u ≠ a := fun h => by rw [h] at hu_pgt; exact pgt_irrefl 1 s a hu_pgt
    have hsu := (hbnd u).2
    have hdu_ua : (dPlus n u a : ℤ) < K := by dsimp [pgt] at hu_pgt; omega
    have hsym := dPlus_add_symm hua
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    omega
  have hAU_card : AU.card = K - 1 := by
    have := dPlus_card_ge a (d := n - K + 1) (by omega)
    change AU.card = n - (n - K + 1) at this
    omega
  have hU_le : U0.card ≤ K - 1 := (Finset.card_le_card hU_sub).trans (le_of_eq hAU_card)
  let AW := Finset.univ.filter (fun p : Fin n => d ≤ dPlus n a p ∧ dPlus n a p ≤ n - K - 1)
  have hR_sub : R ⊆ AW := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvW, hv_ge⟩
    have hv_pgt : pgt 1 s a v := (Finset.mem_filter.mp hvW).2
    have hsv := (hbnd v).1
    dsimp [pgt] at hv_pgt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ge, ?_⟩
    omega
  have hdw_le : d ≤ n - K - 1 := by
    have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hwW, le_rfl⟩
    exact (Finset.mem_filter.mp (hR_sub hwR)).2.2
  have hAW_card : AW.card = n - K - d := by
    have him : AW.image (dPlus n a) = Finset.Icc d (n - K - 1) := by
      ext m
      simp only [AW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · rintro ⟨h1, h2⟩
        have hm_lt : m < n := by omega
        refine ⟨⟨(a.val + m) % n, Nat.mod_lt _ a.pos⟩, ?_, dPlus_step_add a m hm_lt⟩
        rw [dPlus_step_add a m hm_lt]
        exact ⟨h1, h2⟩
    have hinj : Set.InjOn (dPlus n a) AW := fun x _ y _ h => dPlus_inj_right a h
    have hcard := Finset.card_image_of_injOn hinj
    rw [him, Nat.card_Icc] at hcard
    omega
  have hR_le_AW : (R.card : ℤ) ≤ (n : ℤ) - K - d := by
    have hle : R.card ≤ n - K - d := (Finset.card_le_card hR_sub).trans (le_of_eq hAW_card)
    have h1 : K + d ≤ n := by omega
    omega
  have hR_le_W : R.card ≤ W0.card := Finset.card_le_card (Finset.filter_subset _ W0)
  have hpar_le : (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> omega
  have hU_eq_card : U0.card = K - 1 := by omega
  have hR_eq_W : R = W0 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ W0) (by omega)
  have hAW_le_R : AW.card ≤ R.card := by
    have h1 : (R.card : ℤ) = (n : ℤ) - K - d := by omega
    have h2 : K + d ≤ n := by omega
    omega
  have hR_eq_AW : R = AW := Finset.eq_of_subset_of_card_le hR_sub hAW_le_R
  have hU_eq_AU : U0 = AU := Finset.eq_of_subset_of_card_le hU_sub (by omega)
  have hpar_eq : ((a.val : ℤ) + d + off.val) % 2 = 0 := by
    by_contra hne
    have h0 : (if ((a.val : ℤ) + d + off.val) % 2 = 0 then (1 : ℤ) else 0) = 0 := by simp [hne]
    rw [h0] at hineq
    omega
  have hU_P : ∀ p : Fin n, n - K + 1 ≤ dPlus n a p → s p = M := by
    intro p hp_ge
    let z : Fin n → ℤ := fun u => (dPlus n a u : ℤ) - n + s u
    let t : Fin n → ℤ := fun u => (dPlus n a u : ℤ) - n + M
    have hz_bnd : ∀ u ∈ AU, (s a + 1) ≤ z u ∧ z u < (s a + 1) + AU.card := by
      intro u hu
      have huU : u ∈ U0 := hU_eq_AU ▸ hu
      have hu_pgt : pgt 1 s u a := (Finset.mem_filter.mp huU).2
      have hua : u ≠ a := fun h => by rw [h] at hu_pgt; exact pgt_irrefl 1 s a hu_pgt
      have hsym := dPlus_add_symm hua
      have hdu := (Finset.mem_filter.mp hu).2
      have hdu_pos := dPlus_pos_of_ne hua
      have hsu := (hbnd u).2
      dsimp [pgt] at hu_pgt
      dsimp [z]
      rw [hAU_card]
      omega
    have hz_mod : ∀ u ∈ AU, z u ≡ (dPlus n a u : ℤ) + s u [ZMOD n] := by
      intro u _
      dsimp [z]
      have heq :
          (dPlus n a u : ℤ) - n + s u = ((dPlus n a u : ℤ) + s u) + (-1) * (n : ℤ) := by
        ring
      rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
    have hz_inj : Set.InjOn z AU := z_injOn_of_modEq hs a hz_mod
    have ht_inj : Set.InjOn t AU := fun u _ v _ heq =>
      dPlus_inj_right a (by
        dsimp [t] at heq; exact_mod_cast (by omega : (dPlus n a u : ℤ) = dPlus n a v))
    have ht_bnd : ∀ u ∈ AU, (s a + 1) ≤ t u ∧ t u < (s a + 1) + AU.card := by
      intro u hu
      have hdu := (Finset.mem_filter.mp hu).2
      have hlt_u := dPlus_lt a u
      dsimp [t]; rw [hAU_card]; omega
    have hsum := sum_eq_sum_of_range_image AU z t (s a + 1) hz_inj ht_inj hz_bnd ht_bnd
    have hsum_s : ∑ u ∈ AU, s u = (AU.card : ℤ) * M := by
      have hz' :
          ∑ u ∈ AU, z u = (∑ u ∈ AU, ((dPlus n a u : ℤ) - n)) + ∑ u ∈ AU, s u := by
        have h1 : ∀ u, z u = ((dPlus n a u : ℤ) - n) + s u := fun u => by dsimp [z]
        simp_rw [h1, Finset.sum_add_distrib]
      have ht' :
          ∑ u ∈ AU, t u = (∑ u ∈ AU, ((dPlus n a u : ℤ) - n)) + (AU.card : ℤ) * M := by
        have h1 : ∀ u, t u = ((dPlus n a u : ℤ) - n) + M := fun u => by dsimp [t]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      omega
    exact eq_const_of_sum_le AU s M (fun u _ => (hbnd u).2) hsum_s p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_ge⟩)
  have hW_Q : ∀ p : Fin n, d ≤ dPlus n a p → dPlus n a p ≤ n - K - 1 → s p = M - n := by
    intro p h1 h2
    let z : Fin n → ℤ := fun v => (dPlus n a v : ℤ) + s v
    let t : Fin n → ℤ := fun v => (dPlus n a v : ℤ) + (M - n)
    have hz_bnd : ∀ v ∈ AW, (M - n + d) ≤ z v ∧ z v < (M - n + d) + AW.card := by
      intro v hv
      have hvR : v ∈ R := hR_eq_AW ▸ hv
      have hvW : v ∈ W0 := (Finset.mem_filter.mp hvR).1
      have hv_pgt : pgt 1 s a v := (Finset.mem_filter.mp hvW).2
      have hdv := (Finset.mem_filter.mp hv).2
      have hsv := (hbnd v).1
      dsimp [pgt] at hv_pgt
      dsimp [z]; rw [hAW_card]; omega
    have hz_inj : Set.InjOn z AW := z_injOn_of_modEq hs a fun v _ => Int.ModEq.refl _
    have ht_inj : Set.InjOn t AW := fun u _ v _ heq =>
      dPlus_inj_right a (by
        dsimp [t] at heq; exact_mod_cast (by omega : (dPlus n a u : ℤ) = dPlus n a v))
    have ht_bnd : ∀ v ∈ AW, (M - n + d) ≤ t v ∧ t v < (M - n + d) + AW.card := by
      intro v hv
      have hdv := (Finset.mem_filter.mp hv).2
      dsimp [t]; rw [hAW_card]; omega
    have hsum := sum_eq_sum_of_range_image AW z t (M - n + d) hz_inj ht_inj hz_bnd ht_bnd
    have hsum_s : ∑ v ∈ AW, s v = (AW.card : ℤ) * (M - n) := by
      have hz' : ∑ v ∈ AW, z v = (∑ v ∈ AW, (dPlus n a v : ℤ)) + ∑ v ∈ AW, s v := by
        dsimp [z]; rw [Finset.sum_add_distrib]
      have ht' :
          ∑ v ∈ AW, t v = (∑ v ∈ AW, (dPlus n a v : ℤ)) + (AW.card : ℤ) * (M - n) := by
        dsimp [t]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      omega
    exact eq_const_of_le_sum AW s (M - n) (fun v _ => (hbnd v).1) hsum_s p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1, h2⟩)
  let xstar : Fin n := ⟨(a.val + (n - K)) % n, Nat.mod_lt _ a.pos⟩
  have hxstar_d : dPlus n a xstar = n - K := dPlus_step_add a (n - K) (by omega)
  have hxstar_ne_a : xstar ≠ a := fun h => by
    have := congrArg (dPlus n a) h
    rw [hxstar_d, dPlus_self] at this
    omega
  have hxstar_gt_lo : M - n < s xstar := by
    by_contra hle
    have hsq : s xstar = M - n := by have := (hbnd xstar).1; omega
    have hne := pgt_ne_dPlus hs hxstar_ne_a.symm
    simp only [Equiv.Perm.one_apply] at hne
    rw [hxstar_d] at hne
    omega
  have hxstar_lt_M : s xstar < M := by
    by_contra hge
    have hsM : s xstar = M := by have := (hbnd xstar).2; omega
    have hsym := dPlus_add_symm hxstar_ne_a
    have hdx_a : dPlus n xstar a = K := by omega
    have hne := pgt_ne_dPlus hs hxstar_ne_a
    simp only [Equiv.Perm.one_apply] at hne
    rw [hdx_a] at hne
    omega
  let AL := Finset.univ.filter
    (fun p : Fin n => (1 ≤ dPlus n a p ∧ dPlus n a p < d) ∨ p = xstar)
  have hAL_card : AL.card = d := by
    have him : AL.image (dPlus n a) = insert (n - K) (Finset.Icc 1 (d - 1)) := by
      ext m
      simp only [AL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨p, hp | rfl, rfl⟩
        · exact Or.inr ⟨hp.1, by omega⟩
        · exact Or.inl hxstar_d
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨xstar, Or.inr rfl, hxstar_d⟩
        · have hm_lt : m < n := by omega
          refine ⟨⟨(a.val + m) % n, Nat.mod_lt _ a.pos⟩,
            Or.inl ?_, dPlus_step_add a m hm_lt⟩
          rw [dPlus_step_add a m hm_lt]
          omega
    have hinj : Set.InjOn (dPlus n a) AL := fun x _ y _ h => dPlus_inj_right a h
    have hnot_mem : (n - K) ∉ Finset.Icc 1 (d - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hcard := Finset.card_image_of_injOn hinj
    rw [him, Finset.card_insert_of_notMem hnot_mem, Nat.card_Icc] at hcard
    omega
  let zL : Fin n → ℤ := fun p => if p = xstar then ((n - K : ℕ) : ℤ) + s xstar else
    (dPlus n a p : ℤ) + s p
  let tL : Fin n → ℤ := fun p => if p = xstar then M else (dPlus n a p : ℤ) + M
  have hdisj_AU : ∀ p ∈ AL, ∀ u ∈ insert a AU, zL p ≠ (dPlus n a u : ℤ) -
      (if u = a then 0 else (n : ℤ)) + s u := by
    intro p hp u hu heq
    have hpi : π p = π u := by
      have hz_eq_mod : zL p ≡ (dPlus n a p : ℤ) + s p [ZMOD n] := by
        dsimp [zL]; split_ifs with hp_x
        · subst hp_x; rw [hxstar_d]
        · exact Int.ModEq.refl _
      have hu_eq_mod : ((dPlus n a u : ℤ) - (if u = a then 0 else (n : ℤ)) + s u) ≡
          (dPlus n a u : ℤ) + s u [ZMOD n] := by
        split_ifs
        · simp only [sub_zero]; exact Int.ModEq.refl _
        · have h1 :
              (dPlus n a u : ℤ) - n + s u = ((dPlus n a u : ℤ) + s u) + (-1) * (n : ℤ) := by
            ring
          rw [h1]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
      have h1 := hz_eq_mod.symm.trans (heq ▸ hu_eq_mod)
      have h2 := h1.add_left (a.val : ℤ)
      have hp_m : (a.val : ℤ) + ((dPlus n a p : ℤ) + s p) ≡ ((π p).val : ℤ) [ZMOD n] := by
        have hadd : (a.val : ℤ) + ((dPlus n a p : ℤ) + s p) =
            ((a.val : ℤ) + dPlus n a p) + s p := by ring
        rw [hadd]; have hs_p := hs.mod_eq p; simp only [Equiv.Perm.one_apply] at hs_p
        exact ((dPlus_modEq a p).add_right (s p)).trans hs_p
      have hu_m : (a.val : ℤ) + ((dPlus n a u : ℤ) + s u) ≡ ((π u).val : ℤ) [ZMOD n] := by
        have hadd : (a.val : ℤ) + ((dPlus n a u : ℤ) + s u) =
            ((a.val : ℤ) + dPlus n a u) + s u := by ring
        rw [hadd]; have hs_u := hs.mod_eq u; simp only [Equiv.Perm.one_apply] at hs_u
        exact ((dPlus_modEq a u).add_right (s u)).trans hs_u
      have hpi_mod := (hp_m.symm.trans h2).trans hu_m
      dsimp [Int.ModEq] at hpi_mod
      have hltp := (π p).isLt; have hltu := (π u).isLt
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltp),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hltu)] at hpi_mod
      exact Fin.ext (by exact_mod_cast hpi_mod)
    rcases Finset.mem_filter.mp hp with ⟨_, hp1 | rfl⟩
    · have hp_ne_a : p ≠ a := fun h => by rw [h, dPlus_self] at hp1; omega
      rcases Finset.mem_insert.mp hu with rfl | huAU
      · exact hp_ne_a (π.injective hpi)
      · have hdu := (Finset.mem_filter.mp huAU).2
        have hp_lt := hp1.2
        have : p = u := π.injective hpi
        subst this; omega
    · rcases Finset.mem_insert.mp hu with rfl | huAU
      · exact hxstar_ne_a (π.injective hpi)
      · have hdu := (Finset.mem_filter.mp huAU).2
        have : xstar = u := π.injective hpi
        rw [← this, hxstar_d] at hdu; omega
  have hnot_in_mid : ∀ p ∈ AL, ¬ (s a ≤ zL p ∧ zL p ≤ M - 1) := by
    intro p hp ⟨hlo, hhi⟩
    by_cases heq : zL p = s a
    · refine hdisj_AU p hp a (Finset.mem_insert_self a AU) ?_
      simp only [ite_true]
      rw [dPlus_self, Nat.cast_zero, sub_zero, zero_add]
      exact heq
    · have hm : s a < zL p ∧ zL p ≤ M - 1 := ⟨by omega, hhi⟩
      let j := (zL p - s a).toNat
      have hj_lo : 1 ≤ j := by omega
      have hj_hi : j ≤ K - 1 := by omega
      let m := n - K + j
      have hm_lt : m < n := by omega
      let u : Fin n := ⟨(a.val + m) % n, Nat.mod_lt _ a.pos⟩
      have hdu : dPlus n a u = m := dPlus_step_add a m hm_lt
      have hu_AU : u ∈ AU := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [hdu]; omega⟩
      have hsu : s u = M := hU_P u (by rw [hdu]; omega)
      have hua : u ≠ a := fun h => by
        have := congrArg (dPlus n a) h
        rw [hdu, dPlus_self] at this
        omega
      refine hdisj_AU p hp u (Finset.mem_insert_of_mem hu_AU) ?_
      simp only [hua, ite_false]
      rw [hdu, hsu]
      dsimp [m]; omega
  have hzL_bnd : ∀ p ∈ AL, M ≤ zL p ∧ zL p < M + AL.card := by
    intro p hp
    have hnotin := hnot_in_mid p hp
    rw [hAL_card]
    rcases Finset.mem_filter.mp hp with ⟨_, hp1 | rfl⟩
    · have hp_ne_x : p ≠ xstar := fun h => by rw [h, hxstar_d] at hp1; omega
      have hp_notW : p ∉ W0 := fun hpW => by
        have hpR : p ∈ R := Finset.mem_filter.mpr
          ⟨hpW, by rw [← hR_eq_W] at hpW; exact (Finset.mem_filter.mp hpW).2⟩
        rw [hR_eq_AW] at hpR
        have := (Finset.mem_filter.mp hpR).2
        omega
      have hnot_pgt : ¬ pgt 1 s a p :=
        fun h => hp_notW (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      dsimp [pgt] at hnot_pgt
      have hsp := (hbnd p).2
      have hzp_eq : zL p = (dPlus n a p : ℤ) + s p := by dsimp [zL]; simp [hp_ne_x]
      rw [hzp_eq]
      have : s a ≤ (dPlus n a p : ℤ) + s p := by omega
      have : M ≤ (dPlus n a p : ℤ) + s p := by
        by_contra hlt
        exact hnotin (by rw [hzp_eq]; omega)
      omega
    · have hzp_eq : zL xstar = ((n - K : ℕ) : ℤ) + s xstar := by dsimp [zL]; simp
      rw [hzp_eq]
      have h1 : s a ≤ ((n - K : ℕ) : ℤ) + s xstar := by omega
      have h2 : M ≤ ((n - K : ℕ) : ℤ) + s xstar := by
        by_contra hlt
        exact hnotin (by rw [hzp_eq]; omega)
      have h3 : ((n - K : ℕ) : ℤ) + s xstar < M + d := by
        by_contra hge
        have hlt_hi : ((n - K : ℕ) : ℤ) + s xstar < M + (n - K : ℕ) := by omega
        let j := (((n - K : ℕ) : ℤ) + s xstar - M).toNat
        have hj_lo : d ≤ j := by omega
        have hj_hi : j ≤ n - K - 1 := by omega
        let v : Fin n := ⟨(a.val + j) % n, Nat.mod_lt _ a.pos⟩
        have hdv : dPlus n a v = j := dPlus_step_add a j (by omega)
        have hsv : s v = M - n := hW_Q v (by rw [hdv]; exact hj_lo) (by rw [hdv]; exact hj_hi)
        have hveq : (dPlus n a v : ℤ) + s v = (dPlus n a xstar : ℤ) + s xstar - n := by
          rw [hdv, hsv, hxstar_d]; omega
        have hmod : (dPlus n a v : ℤ) + s v ≡ (dPlus n a xstar : ℤ) + s xstar [ZMOD n] := by
          rw [hveq]
          have h1' : (dPlus n a xstar : ℤ) + s xstar - n =
              ((dPlus n a xstar : ℤ) + s xstar) + (-1) * (n : ℤ) := by ring
          rw [h1']; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
        have hvx := z_injOn_of_modEq hs a (A := {v, xstar})
          (z := fun q => (dPlus n a q : ℤ) + s q)
          (fun _ _ => Int.ModEq.refl _) (Finset.mem_insert_self v _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self xstar))
          (by
            have hmod2 := hmod.add_left (a.val : ℤ)
            have hv_m : (a.val : ℤ) + ((dPlus n a v : ℤ) + s v) ≡
                ((π v).val : ℤ) [ZMOD n] := by
              have ha' : (a.val : ℤ) + ((dPlus n a v : ℤ) + s v) =
                  ((a.val : ℤ) + dPlus n a v) + s v := by ring
              rw [ha']; have hs_v := hs.mod_eq v; simp only [Equiv.Perm.one_apply] at hs_v
              exact ((dPlus_modEq a v).add_right (s v)).trans hs_v
            have hx_m : (a.val : ℤ) + ((dPlus n a xstar : ℤ) + s xstar) ≡
                ((π xstar).val : ℤ) [ZMOD n] := by
              have ha' : (a.val : ℤ) + ((dPlus n a xstar : ℤ) + s xstar) =
                  ((a.val : ℤ) + dPlus n a xstar) + s xstar := by ring
              rw [ha']; have hs_x := hs.mod_eq xstar; simp only [Equiv.Perm.one_apply] at hs_x
              exact ((dPlus_modEq a xstar).add_right (s xstar)).trans hs_x
            have hpi_m := (hv_m.symm.trans hmod2).trans hx_m
            dsimp [Int.ModEq] at hpi_m
            have hlt1 := (π v).isLt; have hlt2 := (π xstar).isLt
            rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt1),
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt2)] at hpi_m
            have hpiv : π v = π xstar := Fin.ext (by exact_mod_cast hpi_m)
            have hvx' : v = xstar := π.injective hpiv
            have : j = n - K := by rw [← hdv, hvx', hxstar_d]
            omega)
        have : j = n - K := by rw [← hdv, hvx, hxstar_d]
        omega
      omega
  have hzL_mod : ∀ p ∈ AL, zL p ≡ (dPlus n a p : ℤ) + s p [ZMOD n] := by
    intro p _
    dsimp [zL]; split_ifs with hp
    · subst hp; rw [hxstar_d]
    · exact Int.ModEq.refl _
  have hzL_inj : Set.InjOn zL AL := z_injOn_of_modEq hs a hzL_mod
  have htL_inj : Set.InjOn tL AL := by
    intro p hp q hq heq
    dsimp [tL] at heq
    by_cases hpx : p = xstar <;> by_cases hqx : q = xstar
    · rw [hpx, hqx]
    · simp only [hpx, hqx, ite_true, ite_false] at heq
      rcases Finset.mem_filter.mp hq with ⟨_, hq1 | hq2⟩
      · omega
      · exact False.elim (hqx hq2)
    · simp only [hpx, hqx, ite_true, ite_false] at heq
      rcases Finset.mem_filter.mp hp with ⟨_, hp1 | hp2⟩
      · omega
      · exact False.elim (hpx hp2)
    · simp only [hpx, hqx, ite_false] at heq
      exact dPlus_inj_right a (by exact_mod_cast (by omega : (dPlus n a p : ℤ) = dPlus n a q))
  have htL_bnd : ∀ p ∈ AL, M ≤ tL p ∧ tL p < M + AL.card := by
    intro p hp
    rw [hAL_card]
    dsimp [tL]
    rcases Finset.mem_filter.mp hp with ⟨_, hp1 | rfl⟩
    · split_ifs <;> omega
    · simp only [ite_true]; omega
  have hsum_AL := sum_eq_sum_of_range_image AL zL tL M hzL_inj htL_inj hzL_bnd htL_bnd
  have hxstar_in_AL : xstar ∈ AL := Finset.mem_filter.mpr ⟨Finset.mem_univ xstar, Or.inr rfl⟩
  have hsum_AL_s : ((n - K : ℕ) : ℤ) + ∑ p ∈ AL, s p = (AL.card : ℤ) * M := by
    have h1 : ∀ p : Fin n, zL p =
        s p + (if p = xstar then ((n - K : ℕ) : ℤ) else (dPlus n a p : ℤ)) := by
      intro p; dsimp [zL]; split_ifs with hp
      · rw [hp]; ring
      · ring
    have h2 : ∀ p : Fin n, tL p =
        M + (if p = xstar then (0 : ℤ) else (dPlus n a p : ℤ)) := by
      intro p; dsimp [tL]; split_ifs <;> ring
    have hdiff_c :
        ∑ p ∈ AL, (if p = xstar then ((n - K : ℕ) : ℤ) else (dPlus n a p : ℤ)) =
        ((n - K : ℕ) : ℤ) +
          ∑ p ∈ AL, (if p = xstar then (0 : ℤ) else (dPlus n a p : ℤ)) := by
      have ha1 := Finset.add_sum_erase AL
        (fun p => if p = xstar then ((n - K : ℕ) : ℤ) else (dPlus n a p : ℤ)) hxstar_in_AL
      have ha2 := Finset.add_sum_erase AL
        (fun p => if p = xstar then (0 : ℤ) else (dPlus n a p : ℤ)) hxstar_in_AL
      have hcongr : ∑ p ∈ AL.erase xstar,
            (if p = xstar then ((n - K : ℕ) : ℤ) else (dPlus n a p : ℤ)) =
          ∑ p ∈ AL.erase xstar,
            (if p = xstar then (0 : ℤ) else (dPlus n a p : ℤ)) := by
        apply Finset.sum_congr rfl; intro p hp
        have hpne : p ≠ xstar := (Finset.mem_erase.mp hp).1
        simp [hpne]
      simp only [ite_true] at ha1 ha2
      omega
    simp_rw [h1, h2, Finset.sum_add_distrib] at hsum_AL
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_AL
    omega
  have hpart_univ : Finset.univ = insert a AU ∪ AW ∪ AL := by
    ext p
    simp only [Finset.mem_univ, true_iff]
    by_cases hpa : p = a
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_insert.mpr (Or.inl hpa)))))
    · have hdp_pos := dPlus_pos_of_ne (Ne.symm hpa)
      have hdp_lt := dPlus_lt a p
      by_cases h1 : dPlus n a p < d
      · exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl ⟨hdp_pos, h1⟩⟩))
      · by_cases h2 : dPlus n a p ≤ n - K - 1
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨by omega, h2⟩⟩))))
        · by_cases h3 : dPlus n a p = n - K
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ p, Or.inr (dPlus_inj_right a (h3.trans hxstar_d.symm))⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
              (Finset.mem_insert.mpr (Or.inr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩))))))
  have hdisj1 : Disjoint (insert a AU) AW := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_insert.mp hp1 with rfl | hpAU
    · rw [dPlus_self] at h2; omega
    · have h1 := (Finset.mem_filter.mp hpAU).2; omega
  have hdisj2 : Disjoint (insert a AU ∪ AW) AL := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have hpL := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hpAU' | hpAW
    · rcases Finset.mem_insert.mp hpAU' with rfl | hpAU
      · rcases hpL with h1 | hrx
        · rw [dPlus_self] at h1; omega
        · exact hxstar_ne_a hrx.symm
      · have h1 := (Finset.mem_filter.mp hpAU).2
        rcases hpL with h2 | rfl
        · omega
        · rw [hxstar_d] at h1; omega
    · have h1 := (Finset.mem_filter.mp hpAW).2
      rcases hpL with h2 | rfl
      · omega
      · rw [hxstar_d] at h1; omega
  have ha_notin_AU : a ∉ AU := by
    simp only [AU, Finset.mem_filter, Finset.mem_univ, true_and, dPlus_self]; omega
  have hsum_full := hs.sum_zero
  rw [hpart_univ, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_insert ha_notin_AU] at hsum_full
  have hsum_AU : ∑ p ∈ AU, s p = (AU.card : ℤ) * M := by
    rw [Finset.sum_congr rfl (fun p hp => hU_P p (Finset.mem_filter.mp hp).2),
      Finset.sum_const, nsmul_eq_mul]
  have hsum_AW : ∑ p ∈ AW, s p = (AW.card : ℤ) * (M - n) := by
    rw [Finset.sum_congr rfl (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2; exact hW_Q p h.1 h.2),
      Finset.sum_const, nsmul_eq_mul]
  have hM_rel : M = (n : ℤ) - K - d + 1 := by
    have hK' : s a = M - K := by omega
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    have hnK_z : ((n - K : ℕ) : ℤ) = (n : ℤ) - K := by omega
    rw [hnK_z] at hsum_AL_s
    have hsub_AW : (AW.card : ℤ) = (n : ℤ) - K - d := by
      rw [hAW_card]; omega
    have hsub_AU : (AU.card : ℤ) = (K : ℤ) - 1 := by
      rw [hAU_card]; omega
    have hsub_AL : (AL.card : ℤ) = d := by rw [hAL_card]
    rw [hsub_AL] at hsum_AL_s
    have hprod : (n : ℤ) * (M - ((n : ℤ) - K - d + 1)) = 0 := by
      calc (n : ℤ) * (M - ((n : ℤ) - K - d + 1))
          = (M - K) + ((K : ℤ) - 1) * M + ((n : ℤ) - K - d) * (M - n) +
              (d * M - ((n : ℤ) - K)) := by ring
        _ = s a + ∑ p ∈ AU, s p + ∑ p ∈ AW, s p + ∑ p ∈ AL, s p := by
            rw [hsum_AU, hsum_AW, hsub_AU, hsub_AW]; linarith
        _ = 0 := hsum_full
    have hzero := mul_eq_zero.mp hprod
    rcases hzero with h1 | h2
    · exact absurd h1 hn_ne
    · omega
  have hxstar_bnd := hzL_bnd xstar hxstar_in_AL
  have hzp_eq : zL xstar = ((n - K : ℕ) : ℤ) + s xstar := by dsimp [zL]; simp
  rw [hzp_eq, hAL_card] at hxstar_bnd
  have hd1_s : d = 1 → s xstar = 0 := by
    intro hd1
    have := hzL_bnd xstar hxstar_in_AL
    rw [hzp_eq, hAL_card, hd1] at this
    omega
  exact ⟨w, hwW, hK_pos, hK_lt, hd_pos, hdw_le, hM_rel, hpar_eq, hU_P, hW_Q, hxstar_d,
    hxstar_gt_lo, hxstar_lt_M, hxstar_bnd.1, hxstar_bnd.2, hd1_s⟩

private lemma dPlus_prevV_self {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    dPlus n a (prevV a) = n - 1 := by
  rw [dPlus_eq_ite, prevV_val_eq hn]
  have ha := a.isLt
  split_ifs <;> omega

private lemma dPlus_nextV {n : ℕ} {u v : Fin n} (hlt : dPlus n u v < n - 1) :
    dPlus n u (nextV v) = dPlus n u v + 1 := by
  rw [dPlus_eq_ite, dPlus_eq_ite, nextV_val_eq] at *
  have hu := u.isLt
  have hv := v.isLt
  split_ifs at * <;> omega

private lemma dPlus_nextV_self {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    dPlus n a (nextV a) = 1 := by
  rw [dPlus_nextV (by rw [dPlus_self]; omega), dPlus_self]

private lemma dPlus_sub_of_lt {n : ℕ} {a b p : Fin n}
    (hlt : dPlus n a b < dPlus n a p) :
    dPlus n b p = dPlus n a p - dPlus n a b := by
  rw [dPlus_eq_ite, dPlus_eq_ite, dPlus_eq_ite] at *
  have ha := a.isLt
  have hb := b.isLt
  have hp := p.isLt
  split_ifs at * <;> omega

private lemma dPlus_add_of_lt {n : ℕ} {a b p : Fin n}
    (hpa : p ≠ a) (hlt : dPlus n a p < dPlus n a b) :
    dPlus n b p = dPlus n b a + dPlus n a p := by
  rw [dPlus_eq_ite, dPlus_eq_ite, dPlus_eq_ite] at *
  have ha := a.isLt
  have hb := b.isLt
  have hp := p.isLt
  have hval : p.val ≠ a.val := fun h => hpa (Fin.ext h)
  split_ifs at * <;> omega

private lemma dPlus_mod2 {n : ℕ} (heven : Even n) (a b : Fin n) :
    ((a.val : ℤ) + dPlus n a b) % 2 = (b.val : ℤ) % 2 := by
  have hm := dPlus_modEq a b
  rcases heven with ⟨k, hk⟩
  have hdiv : (2 : ℤ) ∣ (n : ℤ) := ⟨k, by omega⟩
  exact Int.ModEq.of_dvd hdiv hm

private lemma badAt_not_min {n : ℕ} {s : Fin n → ℤ} (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (off : Fin 2) (a : Fin n) (ha : s a = M - n) : ¬ BadAt n s off a := by
  intro hbad
  obtain ⟨w, hwW, _⟩ := badAt_extract off a hbad
  have hpgt := (Finset.mem_filter.mp hwW).2
  dsimp [pgt] at hpgt
  have := (hbnd w).1
  omega

private lemma dPlus_Icc_card {n : ℕ} [NeZero n] (a : Fin n) (lo hi : ℕ)
    (hle : lo ≤ hi) (hhi : hi < n) :
    (Finset.univ.filter (fun p : Fin n => lo ≤ dPlus n a p ∧ dPlus n a p ≤ hi)).card =
      hi - lo + 1 := by
  let S := Finset.univ.filter (fun p : Fin n => lo ≤ dPlus n a p ∧ dPlus n a p ≤ hi)
  have him : S.image (dPlus n a) = Finset.Icc lo hi := by
    ext m
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · rintro ⟨h1, h2⟩
      have hm_lt : m < n := by omega
      refine ⟨⟨(a.val + m) % n, Nat.mod_lt _ a.pos⟩, ?_, dPlus_step_add a m hm_lt⟩
      rw [dPlus_step_add a m hm_lt]
      exact ⟨h1, h2⟩
  have hinj : Set.InjOn (dPlus n a) S := fun x _ y _ h => dPlus_inj_right a h
  have hcard := Finset.card_image_of_injOn hinj
  rw [him, Nat.card_Icc] at hcard
  change hi + 1 - lo =
    (Finset.univ.filter (fun p : Fin n => lo ≤ dPlus n a p ∧ dPlus n a p ≤ hi)).card at hcard
  omega

private lemma X_bad_Q_eq {n : ℕ} (hn6 : 6 ≤ n) {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (off : Fin 2) (a : Fin n) (halo : M - n < s a) (hahi : s a < M)
    (hbad : BadAt n s off a) :
    ∃ w ∈ Finset.univ.filter (fun p => pgt 1 s a p),
      let K : ℕ := (M - s a).toNat
      let d := dPlus n a w
      let xstar : Fin n := ⟨(a.val + (n - K)) % n, Nat.mod_lt _ a.pos⟩
      1 ≤ K ∧ K ≤ n - 1 ∧ 1 ≤ d ∧ d ≤ n - K - 1 ∧
      M = (n : ℤ) - K - d + 1 ∧
      ((a.val : ℤ) + d + off.val) % 2 = 0 ∧
      (∀ p : Fin n, n - K + 1 ≤ dPlus n a p → s p = M) ∧
      (∀ p : Fin n, d ≤ dPlus n a p → dPlus n a p ≤ n - K - 1 → s p = M - n) ∧
      dPlus n a xstar = n - K ∧ M - n < s xstar ∧ s xstar < M ∧
      M ≤ ((n - K : ℕ) : ℤ) + s xstar ∧ ((n - K : ℕ) : ℤ) + s xstar < M + d ∧
      (d = 1 → s xstar = 0) ∧
      (∀ q : Fin n, s q = M - n → d ≤ dPlus n a q ∧ dPlus n a q ≤ n - K - 1) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  obtain ⟨w, hwW, hK1, hKn, hd1, hdK, hM, hpar, hU, hW, hxd, hxlo, hxhi, hx1, hx2, hd1s⟩ :=
    X_bad_structure hn6 hs M hbnd off a halo hahi hbad
  let K : ℕ := (M - s a).toNat
  let d := dPlus n a w
  let xstar : Fin n := ⟨(a.val + (n - K)) % n, Nat.mod_lt _ a.pos⟩
  change 1 ≤ K at hK1
  change K ≤ n - 1 at hKn
  change 1 ≤ d at hd1
  change d ≤ n - K - 1 at hdK
  change M = (n : ℤ) - K - d + 1 at hM
  change ∀ p : Fin n, n - K + 1 ≤ dPlus n a p → s p = M at hU
  change ∀ p : Fin n, d ≤ dPlus n a p → dPlus n a p ≤ n - K - 1 → s p = M - n at hW
  change dPlus n a xstar = n - K at hxd
  change M - n < s xstar at hxlo
  change s xstar < M at hxhi
  refine ⟨w, hwW, hK1, hKn, hd1, hdK, hM, hpar, hU, hW, hxd, hxlo, hxhi, hx1, hx2, hd1s, ?_⟩
  intro q hsq
  by_contra hnot
  let AQ := Finset.univ.filter (fun p : Fin n => d ≤ dPlus n a p ∧ dPlus n a p ≤ n - K - 1)
  have hAQ_card : AQ.card = (n - K - 1) - d + 1 := dPlus_Icc_card a d (n - K - 1) hdK (by omega)
  have hq_notin : q ∉ AQ := by
    simp only [AQ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnot
  let S := insert q AQ
  have hS_card : S.card = AQ.card + 1 := Finset.card_insert_of_notMem hq_notin
  have ha_notin : a ∉ S := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | hAQ
    · omega
    · have hp := (Finset.mem_filter.mp hAQ).2
      rw [dPlus_self] at hp
      omega
  have hx_notin : xstar ∉ S := by
    intro h
    rcases Finset.mem_insert.mp h with hxq | hAQ
    · rw [hxq] at hxlo; omega
    · have hp := (Finset.mem_filter.mp hAQ).2
      have hsp := hW xstar hp.1 hp.2
      omega
  have hax : a ≠ xstar := by
    intro h
    have h1 : dPlus n a a = dPlus n a xstar := congrArg (dPlus n a) h
    rw [dPlus_self, hxd] at h1
    omega
  have hpt : ∀ p : Fin n, s p ≤
      M - (if p ∈ S then (n : ℤ) else 0) - (if p = a then (1 : ℤ) else 0) -
        (if p = xstar then (1 : ℤ) else 0) := by
    intro p
    by_cases hpS : p ∈ S
    · have hpa : p ≠ a := fun h => ha_notin (h ▸ hpS)
      have hpx : p ≠ xstar := fun h => hx_notin (h ▸ hpS)
      have h1 : (if p ∈ S then (n : ℤ) else 0) = n := by simp [hpS]
      have h2 : (if p = a then (1 : ℤ) else 0) = 0 := by simp [hpa]
      have h3 : (if p = xstar then (1 : ℤ) else 0) = 0 := by simp [hpx]
      rw [h1, h2, h3]
      rcases Finset.mem_insert.mp hpS with rfl | hpAQ
      · rw [hsq]; omega
      · have hp := (Finset.mem_filter.mp hpAQ).2
        rw [hW p hp.1 hp.2]; omega
    · have h1 : (if p ∈ S then (n : ℤ) else 0) = 0 := by simp [hpS]
      by_cases hpa : p = a
      · have hpx : p ≠ xstar := fun h => hax (hpa.symm.trans h)
        have h2 : (if p = a then (1 : ℤ) else 0) = 1 := by simp [hpa]
        have h3 : (if p = xstar then (1 : ℤ) else 0) = 0 := by simp [hpx]
        rw [h1, h2, h3, hpa]; omega
      · have h2 : (if p = a then (1 : ℤ) else 0) = 0 := by simp [hpa]
        by_cases hpx : p = xstar
        · have h3 : (if p = xstar then (1 : ℤ) else 0) = 1 := by simp [hpx]
          rw [h1, h2, h3, hpx]; omega
        · have h3 : (if p = xstar then (1 : ℤ) else 0) = 0 := by simp [hpx]
          rw [h1, h2, h3]; have := (hbnd p).2; omega
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpt p)
  rw [hs.sum_zero] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsum
  have hSz : (S.card : ℤ) = M := by rw [hS_card, hAQ_card]; omega
  have hmul : (n : ℤ) * M = M * (n : ℤ) := mul_comm _ _
  rw [hSz] at hsum
  omega

private lemma no_badAt_XX {n : ℕ} (hn6 : 6 ≤ n) {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (offa offb : Fin 2) (hoff : offa ≠ offb) (a b : Fin n)
    (halo : M - n < s a) (hahi : s a < M) (hblo : M - n < s b) (hbhi : s b < M)
    (hbada : BadAt n s offa a) (hbadb : BadAt n s offb b) : False := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨wa, _, hKa1, hKan, hda1, hdaK, hMa, hpara, hUa, hWa, hxa_d, hxalo, _, _, _, _⟩ :=
    X_bad_structure hn6 hs M hbnd offa a halo hahi hbada
  obtain ⟨wb, _, hKb1, hKbn, hdb1, hdbK, hMb, hparb, hUb, hWb, hxb_d, hxblo, _, _, _, _⟩ :=
    X_bad_structure hn6 hs M hbnd offb b hblo hbhi hbadb
  let Ka : ℕ := (M - s a).toNat
  let Kb : ℕ := (M - s b).toNat
  let da := dPlus n a wa
  let db := dPlus n b wb
  let xstara : Fin n := ⟨(a.val + (n - Ka)) % n, Nat.mod_lt _ a.pos⟩
  let xstarb : Fin n := ⟨(b.val + (n - Kb)) % n, Nat.mod_lt _ b.pos⟩
  change 1 ≤ Ka at hKa1; change Ka ≤ n - 1 at hKan
  change 1 ≤ da at hda1; change da ≤ n - Ka - 1 at hdaK
  change M = (n : ℤ) - Ka - da + 1 at hMa
  change ((a.val : ℤ) + da + offa.val) % 2 = 0 at hpara
  change ∀ p : Fin n, n - Ka + 1 ≤ dPlus n a p → s p = M at hUa
  change ∀ p : Fin n, da ≤ dPlus n a p → dPlus n a p ≤ n - Ka - 1 → s p = M - n at hWa
  change dPlus n a xstara = n - Ka at hxa_d
  change M - n < s xstara at hxalo
  change 1 ≤ Kb at hKb1; change Kb ≤ n - 1 at hKbn
  change 1 ≤ db at hdb1; change db ≤ n - Kb - 1 at hdbK
  change M = (n : ℤ) - Kb - db + 1 at hMb
  change ((b.val : ℤ) + db + offb.val) % 2 = 0 at hparb
  change ∀ p : Fin n, n - Kb + 1 ≤ dPlus n b p → s p = M at hUb
  change ∀ p : Fin n, db ≤ dPlus n b p → dPlus n b p ≤ n - Kb - 1 → s p = M - n at hWb
  change dPlus n b xstarb = n - Kb at hxb_d
  change M - n < s xstarb at hxblo
  have hab : a ≠ b := by
    intro h
    subst h
    have hKeq : Ka = Kb := rfl
    have hdeq : da = db := by clear hpara hparb; omega
    have h1 : ((a.val : ℤ) + da + offa.val) % 2 = 0 := hpara
    have h2 : ((a.val : ℤ) + db + offb.val) % 2 = 0 := hparb
    rw [hdeq] at h1
    have h01 : (offa.val : ℤ) % 2 = (offb.val : ℤ) % 2 := by omega
    exact hoff (Fin.ext (by have := offa.isLt; have := offb.isLt; omega))
  by_cases hbx : b = xstara
  · have hdb : dPlus n a b = n - Ka := by rw [hbx, hxa_d]
    let v := prevV b
    have h2_b : 2 ≤ dPlus n a b := by rw [hdb]; clear hpara hparb; omega
    have hdv_a : dPlus n a v = n - Ka - 1 := by
      dsimp [v]
      rw [dPlus_prevV (by omega) h2_b, hdb]
    have hsv : s v = M - n := hWa v (by rw [hdv_a]; omega) (by rw [hdv_a])
    have hdv_b : dPlus n b v = n - 1 := dPlus_prevV_self (by omega) b
    by_cases hKb_eq : Kb = 1
    · have hvb : v = xstarb := dPlus_inj_right b (by rw [hdv_b, hxb_d, hKb_eq])
      rw [hvb] at hsv
      omega
    · have hsM := hUb v (by rw [hdv_b]; omega)
      omega
  · by_cases hax : a = xstarb
    · have hda : dPlus n b a = n - Kb := by rw [hax, hxb_d]
      let v := prevV a
      have h2_a : 2 ≤ dPlus n b a := by rw [hda]; clear hpara hparb; omega
      have hdv_b : dPlus n b v = n - Kb - 1 := by
        dsimp [v]
        rw [dPlus_prevV (by omega) h2_a, hda]
      have hsv : s v = M - n := hWb v (by rw [hdv_b]; omega) (by rw [hdv_b])
      have hdv_a : dPlus n a v = n - 1 := dPlus_prevV_self (by omega) a
      by_cases hKa_eq : Ka = 1
      · have hva : v = xstara := dPlus_inj_right a (by rw [hdv_a, hxa_d, hKa_eq])
        rw [hva] at hsv
        omega
      · have hsM := hUa v (by rw [hdv_a]; omega)
        omega
    · have hab_pos : 0 < dPlus n a b := dPlus_pos_of_ne hab
      have hba_pos : 0 < dPlus n b a := dPlus_pos_of_ne hab.symm
      have hab_lt : dPlus n a b < da := by
        by_contra hge
        by_cases hle : dPlus n a b ≤ n - Ka - 1
        · have := hWa b (by omega) hle; omega
        · by_cases heq : dPlus n a b = n - Ka
          · exact hbx (dPlus_inj_right a (heq.trans hxa_d.symm))
          · have := hUa b (by omega); omega
      have hba_lt : dPlus n b a < db := by
        by_contra hge
        by_cases hle : dPlus n b a ≤ n - Kb - 1
        · have := hWb a (by omega) hle; omega
        · by_cases heq : dPlus n b a = n - Kb
          · exact hax (dPlus_inj_right b (heq.trans hxb_d.symm))
          · have := hUb a (by omega); omega
      let Qa := Finset.univ.filter
        (fun p : Fin n => da ≤ dPlus n a p ∧ dPlus n a p ≤ n - Ka - 1)
      let Qb := Finset.univ.filter
        (fun p : Fin n => db ≤ dPlus n b p ∧ dPlus n b p ≤ n - Kb - 1)
      have hQa_card : Qa.card = (n - Ka - 1) - da + 1 :=
        dPlus_Icc_card a da (n - Ka - 1) hdaK (by omega)
      have hQb_card : Qb.card = (n - Kb - 1) - db + 1 :=
        dPlus_Icc_card b db (n - Kb - 1) hdbK (by omega)
      have hdisj : Disjoint Qa Qb := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        have hlt : dPlus n a b < dPlus n a p := lt_of_lt_of_le hab_lt h1.1
        have hsub := dPlus_sub_of_lt hlt
        have hsym := dPlus_add_symm hab
        have hlt_a := dPlus_lt a p
        clear hpara hparb
        omega
      have ha_notin_Qa : a ∉ Qa := by
        simp only [Qa, Finset.mem_filter, Finset.mem_univ, true_and, dPlus_self]; omega
      have ha_notin_Qb : a ∉ Qb := by
        simp only [Qb, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hb_notin_Qa : b ∉ Qa := by
        simp only [Qa, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hb_notin_Qb : b ∉ Qb := by
        simp only [Qb, Finset.mem_filter, Finset.mem_univ, true_and, dPlus_self]; omega
      have hpt : ∀ p : Fin n, s p ≤
          M - (if p ∈ Qa then (n : ℤ) else 0) - (if p ∈ Qb then (n : ℤ) else 0) -
            (if p = a then (1 : ℤ) else 0) - (if p = b then (1 : ℤ) else 0) := by
        intro p
        by_cases hpQa : p ∈ Qa
        · have hpQb : p ∉ Qb := Finset.disjoint_left.mp hdisj hpQa
          have hpa : p ≠ a := fun h => ha_notin_Qa (h ▸ hpQa)
          have hpb : p ≠ b := fun h => hb_notin_Qa (h ▸ hpQa)
          have h1' : (if p ∈ Qa then (n : ℤ) else 0) = n := by simp [hpQa]
          have h2' : (if p ∈ Qb then (n : ℤ) else 0) = 0 := by simp [hpQb]
          have h3' : (if p = a then (1 : ℤ) else 0) = 0 := by simp [hpa]
          have h4' : (if p = b then (1 : ℤ) else 0) = 0 := by simp [hpb]
          rw [h1', h2', h3', h4']
          have h1 := (Finset.mem_filter.mp hpQa).2
          rw [hWa p h1.1 h1.2]; omega
        · have h1' : (if p ∈ Qa then (n : ℤ) else 0) = 0 := by simp [hpQa]
          by_cases hpQb : p ∈ Qb
          · have hpa : p ≠ a := fun h => ha_notin_Qb (h ▸ hpQb)
            have hpb : p ≠ b := fun h => hb_notin_Qb (h ▸ hpQb)
            have h2' : (if p ∈ Qb then (n : ℤ) else 0) = n := by simp [hpQb]
            have h3' : (if p = a then (1 : ℤ) else 0) = 0 := by simp [hpa]
            have h4' : (if p = b then (1 : ℤ) else 0) = 0 := by simp [hpb]
            rw [h1', h2', h3', h4']
            have h2 := (Finset.mem_filter.mp hpQb).2
            rw [hWb p h2.1 h2.2]; omega
          · have h2' : (if p ∈ Qb then (n : ℤ) else 0) = 0 := by simp [hpQb]
            by_cases hpa : p = a
            · have hpb : p ≠ b := fun h => hab (hpa.symm.trans h)
              have h3' : (if p = a then (1 : ℤ) else 0) = 1 := by simp [hpa]
              have h4' : (if p = b then (1 : ℤ) else 0) = 0 := by simp [hpb]
              rw [h1', h2', h3', h4', hpa]; omega
            · have h3' : (if p = a then (1 : ℤ) else 0) = 0 := by simp [hpa]
              by_cases hpb : p = b
              · have h4' : (if p = b then (1 : ℤ) else 0) = 1 := by simp [hpb]
                rw [h1', h2', h3', h4', hpb]; omega
              · have h4' : (if p = b then (1 : ℤ) else 0) = 0 := by simp [hpb]
                rw [h1', h2', h3', h4']; have := (hbnd p).2; omega
      have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hpt p)
      rw [hs.sum_zero] at hsum
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hsum
      have hQaz : (Qa.card : ℤ) = M - 1 := by rw [hQa_card]; clear hpara hparb; omega
      have hQbz : (Qb.card : ℤ) = M - 1 := by rw [hQb_card]; clear hpara hparb; omega
      rw [hQaz, hQbz] at hsum
      have hM2 : 2 ≤ M := by omega
      have hmul : (n : ℤ) * M = M * (n : ℤ) := mul_comm _ _
      have hprod : (n : ℤ) * (M - 2) ≤ -2 := by linarith
      have hnonneg : 0 ≤ (n : ℤ) * (M - 2) := by positivity
      omega

private lemma no_badAt_PP {n : ℕ} (hn6 : 6 ≤ n) {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (hX : ∃ x : Fin n, M - n < s x ∧ s x < M)
    (off0 off1 : Fin 2) (hoff : off0 ≠ off1) (a0 a1 : Fin n)
    (ha0 : s a0 = M) (ha1 : s a1 = M)
    (hbad0 : BadAt n s off0 a0) (hbad1 : BadAt n s off1 a1) : False := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨w0, hw0W, hpar0, hlt0, hcase0⟩ := P_bad_structure hs M hbnd hX off0 a0 ha0 hbad0
  obtain ⟨w1, hw1W, hpar1, hlt1, hcase1⟩ := P_bad_structure hs M hbnd hX off1 a1 ha1 hbad1
  let W0 := Finset.univ.filter (fun p => pgt 1 s a0 p)
  let W1 := Finset.univ.filter (fun p => pgt 1 s a1 p)
  let d0 := dPlus n a0 w0
  let d1 := dPlus n a1 w1
  have hw0_lt : d0 < n := dPlus_lt a0 w0
  have hw0_pos : 1 ≤ d0 := by
    have hpgt := (Finset.mem_filter.mp hw0W).2
    have hne : a0 ≠ w0 := fun h => by subst h; exact pgt_irrefl 1 s a0 hpgt
    exact dPlus_pos_of_ne hne
  have hw1_lt : d1 < n := dPlus_lt a1 w1
  have hw1_pos : 1 ≤ d1 := by
    have hpgt := (Finset.mem_filter.mp hw1W).2
    have hne : a1 ≠ w1 := fun h => by subst h; exact pgt_irrefl 1 s a1 hpgt
    exact dPlus_pos_of_ne hne
  by_cases ha_eq : a0 = a1
  · subst ha_eq
    by_cases hd_eq : d0 = d1
    · change ((a0.val : ℤ) + d0 + off0.val) % 2 = 0 at hpar0
      change ((a0.val : ℤ) + d1 + off1.val) % 2 = 0 at hpar1
      rw [hd_eq] at hpar0
      have h01 : (off0.val : ℤ) % 2 = (off1.val : ℤ) % 2 := by omega
      exact hoff (Fin.ext (by have := off0.isLt; have := off1.isLt; omega))
    · have hswap : ∀ (oa ob : Fin 2) (wa wb : Fin n),
          wa ∈ W0 → wb ∈ W0 → dPlus n a0 wa < dPlus n a0 wb →
          ((a0.val : ℤ) + dPlus n a0 wa + oa.val) % 2 = 0 →
          ((a0.val : ℤ) + dPlus n a0 wb + ob.val) % 2 = 0 →
          (((Finset.univ.filter (fun v : Fin n => dPlus n a0 wa ≤ dPlus n a0 v)).filter
              (fun v => v ∉ W0)).card = 0 ∧
            (W0.filter (fun v => dPlus n a0 v < dPlus n a0 wa)).card = 1 ∧
            (∀ v : Fin n, dPlus n a0 wa ≤ dPlus n a0 v → s v = M - n) ∨
           ((Finset.univ.filter (fun v : Fin n => dPlus n a0 wa ≤ dPlus n a0 v)).filter
              (fun v => v ∉ W0)).card = 1 ∧
            (W0.filter (fun v => dPlus n a0 v < dPlus n a0 wa)).card = 0 ∧
            ∃ ga : Fin n, dPlus n a0 wa ≤ dPlus n a0 ga ∧ ga ∉ W0 ∧
              M - n < s ga ∧ s ga < M ∧
              ∀ v : Fin n, dPlus n a0 wa ≤ dPlus n a0 v → v ≠ ga → v ∈ W0) →
          (((Finset.univ.filter (fun v : Fin n => dPlus n a0 wb ≤ dPlus n a0 v)).filter
              (fun v => v ∉ W0)).card = 0 ∧
            (W0.filter (fun v => dPlus n a0 v < dPlus n a0 wb)).card = 1 ∧
            (∀ v : Fin n, dPlus n a0 wb ≤ dPlus n a0 v → s v = M - n) ∨
           ((Finset.univ.filter (fun v : Fin n => dPlus n a0 wb ≤ dPlus n a0 v)).filter
              (fun v => v ∉ W0)).card = 1 ∧
            (W0.filter (fun v => dPlus n a0 v < dPlus n a0 wb)).card = 0 ∧
            ∃ gb : Fin n, dPlus n a0 wb ≤ dPlus n a0 gb ∧ gb ∉ W0 ∧
              M - n < s gb ∧ s gb < M ∧
              ∀ v : Fin n, dPlus n a0 wb ≤ dPlus n a0 v → v ≠ gb → v ∈ W0) →
          oa = ob := by
        intro oa ob wa wb hwaW hwbW hlt hpa hpb hca hcb
        let da := dPlus n a0 wa
        let db := dPlus n a0 wb
        let La := W0.filter (fun v => dPlus n a0 v < da)
        let Lb := W0.filter (fun v => dPlus n a0 v < db)
        let Gea := (Finset.univ.filter (fun v : Fin n => da ≤ dPlus n a0 v)).filter
          (fun v => v ∉ W0)
        let Geb := (Finset.univ.filter (fun v : Fin n => db ≤ dPlus n a0 v)).filter
          (fun v => v ∉ W0)
        have hwa_in_Lb : wa ∈ Lb := Finset.mem_filter.mpr ⟨hwaW, hlt⟩
        have hLb_pos : 1 ≤ Lb.card := Finset.card_pos.mpr ⟨wa, hwa_in_Lb⟩
        rcases hcb with ⟨hGeb0, hLb1, _⟩ | ⟨_, hLb0, _⟩
        · change Lb.card = 1 at hLb1
          have hLb_eq : Lb = {wa} := Finset.card_eq_one.mp hLb1 |>.elim fun x hx => by
            have hmem : wa ∈ ({x} : Finset (Fin n)) := hx ▸ hwa_in_Lb
            rw [Finset.mem_singleton] at hmem
            rw [hx, hmem]
          rcases hca with ⟨hGea0, hLa1, _⟩ | ⟨hGea1, _, _⟩
          · change La.card = 1 at hLa1
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 1 ≤ La.card)
            have huW : u ∈ W0 := (Finset.mem_filter.mp hu).1
            have hu_lt : dPlus n a0 u < da := (Finset.mem_filter.mp hu).2
            have hu_in_Lb : u ∈ Lb := Finset.mem_filter.mpr ⟨huW, lt_trans hu_lt hlt⟩
            rw [hLb_eq, Finset.mem_singleton] at hu_in_Lb
            rw [hu_in_Lb] at hu_lt
            exact absurd hu_lt (lt_irrefl _)
          · have hMid : Finset.univ.filter
                (fun v : Fin n => da < dPlus n a0 v ∧ dPlus n a0 v < db) = Gea := by
              ext v
              simp only [Gea, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨le_of_lt h1, fun hvW => ?_⟩
                have hv_in_Lb : v ∈ Lb := Finset.mem_filter.mpr ⟨hvW, h2⟩
                rw [hLb_eq, Finset.mem_singleton] at hv_in_Lb
                rw [hv_in_Lb] at h1
                exact lt_irrefl _ h1
              · rintro ⟨h1, hvW⟩
                have hnot_ge : ¬ db ≤ dPlus n a0 v := by
                  intro hge
                  have hv_in_Geb : v ∈ Geb := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ v, hge⟩, hvW⟩
                  change Geb.card = 0 at hGeb0
                  rw [Finset.card_eq_zero] at hGeb0
                  rw [hGeb0] at hv_in_Geb
                  exact Finset.notMem_empty v hv_in_Geb
                have hne_wa : dPlus n a0 v ≠ da := fun heq => by
                  have hveq : v = wa := dPlus_inj_right a0 heq
                  exact hvW (hveq ▸ hwaW)
                exact ⟨lt_of_le_of_ne h1 hne_wa.symm, lt_of_not_ge hnot_ge⟩
            have hMid_card := congrArg Finset.card hMid
            change da < db at hlt
            change Gea.card = 1 at hGea1
            have hda_lt_db1 : da + 1 < db := by
              by_contra hle
              have hMid_empty : Finset.univ.filter
                  (fun v : Fin n => da < dPlus n a0 v ∧ dPlus n a0 v < db) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun v _ => by
                  clear hpa hpb hpar0 hpar1; omega
              rw [hMid_empty, Finset.card_empty] at hMid_card
              rw [← hMid_card] at hGea1
              exact absurd hGea1 (by omega)
            have hwb_lt_n : db < n := dPlus_lt a0 wb
            have hMid_eq := dPlus_Icc_card a0 (da + 1) (db - 1)
              (by clear hpa hpb hpar0 hpar1; omega) (by clear hpa hpb hpar0 hpar1; omega)
            have hfilt_eq : Finset.univ.filter
                (fun v : Fin n => da < dPlus n a0 v ∧ dPlus n a0 v < db) =
                Finset.univ.filter (fun v : Fin n => da + 1 ≤ dPlus n a0 v ∧
                  dPlus n a0 v ≤ db - 1) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hfilt_eq, hMid_eq] at hMid_card
            have hdiff2 : db = da + 2 := by
              clear hpa hpb hpar0 hpar1 hMid hMid_eq hfilt_eq
              omega
            dsimp [da, db] at hdiff2
            have h01 : (oa.val : ℤ) % 2 = (ob.val : ℤ) % 2 := by
              have hb' : ((a0.val : ℤ) + (dPlus n a0 wa + 2) + ob.val) % 2 = 0 := by
                have heq : (dPlus n a0 wb : ℤ) = (dPlus n a0 wa : ℤ) + 2 := by
                  clear hpa hpb hpar0 hpar1; omega
                rw [← heq]; exact hpb
              clear hGeb0 hLb1 hGea1 hMid hMid_card hMid_eq hfilt_eq hpar0 hpar1 hpb
              omega
            exact Fin.ext (by have := oa.isLt; have := ob.isLt; omega)
        · change Lb.card = 0 at hLb0
          exact absurd hLb_pos (by omega)
      rcases Nat.lt_or_gt_of_ne hd_eq with hlt | hlt
      · exact hoff (hswap off0 off1 w0 w1 hw0W hw1W hlt hpar0 hpar1 hcase0 hcase1)
      · exact hoff (hswap off1 off0 w1 w0 hw1W hw0W hlt hpar1 hpar0 hcase1 hcase0).symm
  · have ha01 : dPlus n a0 a1 < d0 := hlt0 a1 ha1 (Ne.symm ha_eq)
    have ha10 : dPlus n a1 a0 < d1 := hlt1 a0 ha0 ha_eq
    let T0 := Finset.univ.filter (fun v : Fin n => d0 ≤ dPlus n a0 v)
    let T1 := Finset.univ.filter (fun v : Fin n => d1 ≤ dPlus n a1 v)
    let L0 := W0.filter (fun v => dPlus n a0 v < d0)
    let L1 := W1.filter (fun v => dPlus n a1 v < d1)
    have hT1_sub_L0 : ∀ v : Fin n, v ∈ W1 → d1 ≤ dPlus n a1 v → v ∈ L0 := by
      intro v hvW1 hvT1
      have hlt_a1 : dPlus n a1 a0 < dPlus n a1 v := lt_of_lt_of_le ha10 hvT1
      have hsub := dPlus_sub_of_lt hlt_a1
      have hsym := dPlus_add_symm ha_eq
      have hv_lt_d0 : dPlus n a0 v < d0 := by
        have hv_lt_n : dPlus n a1 v < n := dPlus_lt a1 v
        clear hpar0 hpar1
        omega
      have hv_pgt1 := (Finset.mem_filter.mp hvW1).2
      dsimp [pgt] at hv_pgt1
      have hv_pgt0 : pgt 1 s a0 v := by
        dsimp [pgt]; rw [ha0]; rw [ha1] at hv_pgt1; omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pgt0⟩, hv_lt_d0⟩
    have hT0_sub_L1 : ∀ v : Fin n, v ∈ W0 → d0 ≤ dPlus n a0 v → v ∈ L1 := by
      intro v hvW0 hvT0
      have hlt_a0 : dPlus n a0 a1 < dPlus n a0 v := lt_of_lt_of_le ha01 hvT0
      have hsub := dPlus_sub_of_lt hlt_a0
      have hsym := dPlus_add_symm ha_eq
      have hv_lt_d1 : dPlus n a1 v < d1 := by
        have hv_lt_n : dPlus n a0 v < n := dPlus_lt a0 v
        clear hpar0 hpar1
        omega
      have hv_pgt0 := (Finset.mem_filter.mp hvW0).2
      dsimp [pgt] at hv_pgt0
      have hv_pgt1 : pgt 1 s a1 v := by
        dsimp [pgt]; rw [ha1]; rw [ha0] at hv_pgt0; omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pgt1⟩, hv_lt_d1⟩
    have hw1_in_L0 : w1 ∈ L0 := hT1_sub_L0 w1 hw1W le_rfl
    have hw0_in_L1 : w0 ∈ L1 := hT0_sub_L1 w0 hw0W le_rfl
    have hL0_pos : 1 ≤ L0.card := Finset.card_pos.mpr ⟨w1, hw1_in_L0⟩
    have hL1_pos : 1 ≤ L1.card := Finset.card_pos.mpr ⟨w0, hw0_in_L1⟩
    rcases hcase0 with ⟨_, hL0_eq1, hT0_min⟩ | ⟨_, hL0_eq0, _⟩
    · rcases hcase1 with ⟨_, hL1_eq1, hT1_min⟩ | ⟨_, hL1_eq0, _⟩
      · have hT0_sub_L1_set : T0 ⊆ L1 := fun v hv => by
          have hvge := (Finset.mem_filter.mp hv).2
          have hsv := hT0_min v hvge
          have hv_pgt0 : pgt 1 s a0 v := by
            dsimp [pgt]; rw [ha0, hsv]; have := dPlus_lt a0 v; omega
          exact hT0_sub_L1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pgt0⟩) hvge
        have hT1_sub_L0_set : T1 ⊆ L0 := fun v hv => by
          have hvge := (Finset.mem_filter.mp hv).2
          have hsv := hT1_min v hvge
          have hv_pgt1 : pgt 1 s a1 v := by
            dsimp [pgt]; rw [ha1, hsv]; have := dPlus_lt a1 v; omega
          exact hT1_sub_L0 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pgt1⟩) hvge
        have hT0_card : T0.card = n - d0 := by
          have h := dPlus_Icc_card a0 d0 (n - 1) (by omega) (by omega)
          have heq : T0 = Finset.univ.filter
              (fun v : Fin n => d0 ≤ dPlus n a0 v ∧ dPlus n a0 v ≤ n - 1) := by
            ext v; simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and]
            have := dPlus_lt a0 v; omega
          rw [heq, h]; omega
        have hT1_card : T1.card = n - d1 := by
          have h := dPlus_Icc_card a1 d1 (n - 1) (by omega) (by omega)
          have heq : T1 = Finset.univ.filter
              (fun v : Fin n => d1 ≤ dPlus n a1 v ∧ dPlus n a1 v ≤ n - 1) := by
            ext v; simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]
            have := dPlus_lt a1 v; omega
          rw [heq, h]; omega
        change L0.card = 1 at hL0_eq1
        change L1.card = 1 at hL1_eq1
        have hd0_eq : d0 = n - 1 := by
          have hle := Finset.card_le_card hT0_sub_L1_set
          rw [hT0_card, hL1_eq1] at hle
          omega
        have hd1_eq : d1 = n - 1 := by
          have hle := Finset.card_le_card hT1_sub_L0_set
          rw [hT1_card, hL0_eq1] at hle
          omega
        have hw0_eq : w0 = prevV a0 :=
          dPlus_inj_right a0 (by rw [dPlus_prevV_self (by omega) a0]; exact hd0_eq)
        have hw1_eq : w1 = prevV a1 :=
          dPlus_inj_right a1 (by rw [dPlus_prevV_self (by omega) a1]; exact hd1_eq)
        have hsw0 : s w0 = M - n := hT0_min w0 le_rfl
        have hsw1 : s w1 = M - n := hT1_min w1 le_rfl
        have hL0_eq : L0 = {w1} := Finset.card_eq_one.mp hL0_eq1 |>.elim fun x hx => by
          have hmem : w1 ∈ ({x} : Finset (Fin n)) := hx ▸ hw1_in_L0
          rw [Finset.mem_singleton] at hmem
          rw [hx, hmem]
        have hL1_eq : L1 = {w0} := Finset.card_eq_one.mp hL1_eq1 |>.elim fun x hx => by
          have hmem : w0 ∈ ({x} : Finset (Fin n)) := hx ▸ hw0_in_L1
          rw [Finset.mem_singleton] at hmem
          rw [hx, hmem]
        let r := dPlus n a0 a1
        have hr_pos : 1 ≤ r := dPlus_pos_of_ne ha_eq
        have hr_ne1 : r ≠ 1 := by
          intro hr1
          have hsym := dPlus_add_symm ha_eq
          have hda10 : dPlus n a1 a0 = n - 1 := by dsimp [r] at hr1; omega
          have ha0w1 : a0 = w1 := dPlus_inj_right a1 (by
            dsimp [d1] at hd1_eq; rw [hd1_eq]; exact hda10)
          rw [ha0w1, hsw1] at ha0
          omega
        have hr_ge2 : 2 ≤ r := by omega
        have hr_lt : r < n - 1 := by dsimp [r]; rw [← hd0_eq]; exact ha01
        have hS_fill : ∀ (b0 b1 wb_other : Fin n),
            s b0 = M → s b1 = M → b0 ≠ b1 →
            2 ≤ dPlus n b0 b1 → dPlus n b0 b1 < n - 1 →
            wb_other = prevV b1 → s wb_other = M - n →
            (∀ v, dPlus n b0 v < n - 1 → pgt 1 s b0 v → v = wb_other) →
            ∀ p : Fin n, dPlus n b0 p ≤ dPlus n b0 b1 → p ≠ wb_other → s p = M := by
          intro b0 b1 wb_other hsb0 hsb1 _ hb_ge2 hb_lt hwb hswb hL_uniq p hp_le hp_ne
          let rb := dPlus n b0 b1
          let S0 := Finset.univ.filter (fun q : Fin n => dPlus n b0 q ≤ rb)
          have hS0_card : S0.card = rb + 1 := by
            have h := dPlus_Icc_card b0 0 rb (Nat.zero_le rb) (by omega)
            have heq : S0 = Finset.univ.filter
                (fun q : Fin n => 0 ≤ dPlus n b0 q ∧ dPlus n b0 q ≤ rb) := by
              ext q; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
            rw [heq, h]; omega
          let z0 : Fin n → ℤ := fun q =>
            (dPlus n b0 q : ℤ) + s q + (if q = wb_other then (n : ℤ) else 0)
          let t0 : Fin n → ℤ := fun q => (dPlus n b0 q : ℤ) + M
          have hwb_d : dPlus n b0 wb_other = rb - 1 := by
            rw [hwb]; exact dPlus_prevV (by omega) hb_ge2
          have hz_bnd : ∀ q ∈ S0, M ≤ z0 q ∧ z0 q < M + S0.card := by
            intro q hq
            have hqd := (Finset.mem_filter.mp hq).2
            rw [hS0_card]
            by_cases hqw : q = wb_other
            · simp only [z0, hqw, ite_true]
              rw [hwb_d, hswb]
              omega
            · simp only [z0, hqw, ite_false, add_zero]
              by_cases hqb0 : q = b0
              · rw [hqb0, dPlus_self, hsb0]; omega
              · by_cases hqb1 : q = b1
                · rw [hqb1, hsb1]; dsimp [rb]; omega
                · have hnotW : ¬ pgt 1 s b0 q := fun hpgt => hqw (hL_uniq q (by omega) hpgt)
                  dsimp [pgt] at hnotW
                  rw [hsb0] at hnotW
                  have hsq_le := (hbnd q).2
                  omega
          have hz_mod : ∀ q ∈ S0, z0 q ≡ (dPlus n b0 q : ℤ) + s q [ZMOD n] := by
            intro q _
            by_cases hqw : q = wb_other
            · subst hqw
              simp only [z0, ite_true]
              have heq : (dPlus n b0 q : ℤ) + s q + (n : ℤ) =
                  ((dPlus n b0 q : ℤ) + s q) + 1 * (n : ℤ) := by ring
              rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
            · simp only [z0, hqw, ite_false, add_zero]; exact Int.ModEq.refl _
          have hz_inj : Set.InjOn z0 S0 := z_injOn_of_modEq hs b0 hz_mod
          have ht_inj : Set.InjOn t0 S0 := fun x _ y _ heq => by
            dsimp [t0] at heq
            exact dPlus_inj_right b0 ((Nat.cast_inj (R := ℤ)).mp (by omega))
          have ht_bnd : ∀ q ∈ S0, M ≤ t0 q ∧ t0 q < M + S0.card := by
            intro q hq
            have hqd := (Finset.mem_filter.mp hq).2
            dsimp [t0]; rw [hS0_card]; omega
          have hsum := sum_eq_sum_of_range_image S0 z0 t0 M hz_inj ht_inj hz_bnd ht_bnd
          let g : Fin n → ℤ := fun q => s q + (if q = wb_other then (n : ℤ) else 0)
          have hsum_g : ∑ q ∈ S0, g q = (S0.card : ℤ) * M := by
            have h1 : ∀ q, z0 q = (dPlus n b0 q : ℤ) + g q := fun q => by dsimp [z0, g]; ring
            have h2 : ∀ q, t0 q = (dPlus n b0 q : ℤ) + M := fun q => by dsimp [t0]
            simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
            omega
          have hle_g : ∀ q ∈ S0, g q ≤ M := fun q _ => by
            dsimp [g]; split_ifs with hqw
            · rw [hqw, hswb]; omega
            · have := (hbnd q).2; omega
          have hall_eq := eq_const_of_sum_le S0 g M hle_g hsum_g
          have hp_in_S0 : p ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_le⟩
          have hpg := hall_eq p hp_in_S0
          dsimp [g] at hpg
          simp only [hp_ne, ite_false, add_zero] at hpg
          exact hpg
        have hfill01 : ∀ p : Fin n, dPlus n a0 p ≤ r → p ≠ w1 → s p = M :=
          hS_fill a0 a1 w1 ha0 ha1 ha_eq hr_ge2 hr_lt hw1_eq hsw1
            (fun v hv1 hv2 => by
              have hv_in_L0 : v ∈ L0 := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩, by rw [hd0_eq]; exact hv1⟩
              rw [hL0_eq, Finset.mem_singleton] at hv_in_L0
              exact hv_in_L0)
        have hsym := dPlus_add_symm ha_eq
        have hr_eq : r = dPlus n a0 a1 := rfl
        have hr2_ge2 : 2 ≤ dPlus n a1 a0 := by clear hpar0 hpar1; omega
        have hr2_lt : dPlus n a1 a0 < n - 1 := by clear hpar0 hpar1; omega
        have hfill10 : ∀ p : Fin n, dPlus n a1 p ≤ dPlus n a1 a0 → p ≠ w0 → s p = M :=
          hS_fill a1 a0 w0 ha1 ha0 (Ne.symm ha_eq) hr2_ge2 hr2_lt hw0_eq hsw0
            (fun v hv1 hv2 => by
              have hv_in_L1 : v ∈ L1 := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩, by rw [hd1_eq]; exact hv1⟩
              rw [hL1_eq, Finset.mem_singleton] at hv_in_L1
              exact hv_in_L1)
        rcases hX with ⟨x, hxlo, hxhi⟩
        have hxw0 : x ≠ w0 := fun h => by rw [h, hsw0] at hxlo; omega
        have hxw1 : x ≠ w1 := fun h => by rw [h, hsw1] at hxlo; omega
        by_cases hx_le : dPlus n a0 x ≤ r
        · have := hfill01 x hx_le hxw1; omega
        · have hsub := dPlus_sub_of_lt (lt_of_not_ge hx_le : r < dPlus n a0 x)
          have hlt_n := dPlus_lt a0 x
          have hx_le2 : dPlus n a1 x ≤ dPlus n a1 a0 := by omega
          have := hfill10 x hx_le2 hxw0
          omega
      · change L1.card = 0 at hL1_eq0
        exact absurd hL1_pos (by omega)
    · change L0.card = 0 at hL0_eq0
      exact absurd hL0_pos (by omega)

private lemma P_typeB_sum_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (aP gP : Fin n) (haP : s aP = M) (dP : ℕ) (hdP1 : 1 ≤ dP) (hdPn : dP ≤ n - 1)
    (hgP_ge : dP ≤ dPlus n aP gP)
    (hgP_bnd : M - n + dP ≤ (dPlus n aP gP : ℤ) + s gP - n ∧
      (dPlus n aP gP : ℤ) + s gP - n ≤ M - 1)
    (hR : ∀ v : Fin n, dP ≤ dPlus n aP v → v ≠ gP → pgt 1 s aP v) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin n => dP ≤ dPlus n aP v), (s v - (M - n)) = n := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp aP.pos⟩
  let TP := Finset.univ.filter (fun v : Fin n => dP ≤ dPlus n aP v)
  have hTP_card : TP.card = n - dP := by
    have h := dPlus_Icc_card aP dP (n - 1) hdPn (by omega)
    have heq : TP = Finset.univ.filter
        (fun v : Fin n => dP ≤ dPlus n aP v ∧ dPlus n aP v ≤ n - 1) := by
      ext v; simp only [TP, Finset.mem_filter, Finset.mem_univ, true_and]
      have := dPlus_lt aP v; omega
    rw [heq, h]; omega
  let zB : Fin n → ℤ := fun v => (dPlus n aP v : ℤ) + s v - (if v = gP then (n : ℤ) else 0)
  let tB : Fin n → ℤ := fun v => (dPlus n aP v : ℤ) + (M - n)
  have hz_bnd : ∀ v ∈ TP, M - n + dP ≤ zB v ∧ zB v < M - n + dP + TP.card := by
    intro v hv
    have hvd := (Finset.mem_filter.mp hv).2
    rw [hTP_card]
    by_cases hvg : v = gP
    · simp only [zB, hvg, ite_true]
      omega
    · simp only [zB, hvg, ite_false, sub_zero]
      have hv_pgt := hR v hvd hvg
      dsimp [pgt] at hv_pgt
      rw [haP] at hv_pgt
      have hsv := (hbnd v).1
      omega
  have hz_mod : ∀ v ∈ TP, zB v ≡ (dPlus n aP v : ℤ) + s v [ZMOD n] := by
    intro v _
    by_cases hvg : v = gP
    · subst hvg
      simp only [zB, ite_true]
      have heq : (dPlus n aP v : ℤ) + s v - (n : ℤ) =
          ((dPlus n aP v : ℤ) + s v) + (-1) * (n : ℤ) := by ring
      rw [heq]; dsimp [Int.ModEq]; rw [Int.add_mul_emod_self_right]
    · simp only [zB, hvg, ite_false, sub_zero]; exact Int.ModEq.refl _
  have hz_inj : Set.InjOn zB TP := z_injOn_of_modEq hs aP hz_mod
  have ht_inj : Set.InjOn tB TP := fun u _ v _ heq => by
    dsimp [tB] at heq
    exact dPlus_inj_right aP ((Nat.cast_inj (R := ℤ)).mp (by omega))
  have ht_bnd : ∀ v ∈ TP, M - n + dP ≤ tB v ∧ tB v < M - n + dP + TP.card := by
    intro v hv
    have hvd := (Finset.mem_filter.mp hv).2
    have hvlt := dPlus_lt aP v
    dsimp [tB]; rw [hTP_card]; omega
  have hsum := sum_eq_sum_of_range_image TP zB tB (M - n + dP) hz_inj ht_inj hz_bnd ht_bnd
  have hgP_in : gP ∈ TP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP_ge⟩
  have h1 : ∀ v, zB v = (dPlus n aP v : ℤ) + (s v - (if v = gP then (n : ℤ) else 0)) :=
    fun v => by dsimp [zB]; ring
  have h2 : ∀ v, tB v = (dPlus n aP v : ℤ) + (M - n) := fun v => by dsimp [tB]
  simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_ite_eq'] at hsum
  simp only [hgP_in, ite_true] at hsum
  change ∑ v ∈ TP, (s v - (M - n)) = n
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmul : (TP.card : ℤ) * (M - (n : ℤ)) =
      (TP.card : ℤ) * M - (TP.card : ℤ) * n := by ring
  linarith

private lemma parity_flip_impossible {aX aP dX dP m : ℕ} {offX : Fin 2}
    (haX : ((aX : ℤ) + dX + offX.val) % 2 = 0)
    (haP : ((aP : ℤ) + dP + (flipOff offX).val) % 2 = 0)
    (hmod : ((aX : ℤ) + m) % 2 = aP % 2)
    (hdP : (dP : ℤ) = dX - m) : False := by
  have heq : (flipOff offX).val = (offX.val + 1) % 2 := rfl
  by_cases h0 : offX.val = 0
  · have h1 : (flipOff offX).val = 1 := by rw [heq, h0]
    rw [h0] at haX; rw [h1] at haP; omega
  · have h1 : offX.val = 1 := by have := offX.isLt; omega
    have h2 : (flipOff offX).val = 0 := by rw [heq, h1]
    rw [h1] at haX; rw [h2] at haP; omega

private lemma both_fail_XP_structure {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (hX : ∃ x : Fin n, M - n < s x ∧ s x < M)
    (h0 : ∃ a0 : Fin n, BadAt n s 0 a0)
    (h1 : ∃ a1 : Fin n, BadAt n s 1 a1) :
    ∃ (offX : Fin 2) (aX aP xstar : Fin n),
      BadAt n s offX aX ∧ BadAt n s (flipOff offX) aP ∧
      2 ≤ M ∧ M ≤ (n : ℤ) - 2 ∧
      s aX = 2 * M - n ∧ s aP = M ∧ s xstar = 0 ∧
      dPlus n aX xstar = M.toNat ∧ dPlus n aX aP = M.toNat + 1 ∧
      aP = nextV xstar ∧
      (∀ p : Fin n, 1 ≤ dPlus n aX p → dPlus n aX p ≤ M.toNat - 1 → s p = M - n) ∧
      (∀ p : Fin n, M.toNat + 1 ≤ dPlus n aX p → s p = M) ∧
      ((aX.val : ℤ) + 1 + offX.val) % 2 = 0 := by
  have : NeZero n := ⟨by omega⟩
  rcases h0 with ⟨a0, hbad0⟩
  rcases h1 with ⟨a1, hbad1⟩
  have hnot_min0 : s a0 ≠ M - n := fun h => badAt_not_min M hbnd 0 a0 h hbad0
  have hnot_min1 : s a1 ≠ M - n := fun h => badAt_not_min M hbnd 1 a1 h hbad1
  have hsplit : ∃ (offX : Fin 2) (aX aP : Fin n),
      BadAt n s offX aX ∧ BadAt n s (flipOff offX) aP ∧
      M - n < s aX ∧ s aX < M ∧ s aP = M := by
    by_cases h0P : s a0 = M
    · by_cases h1P : s a1 = M
      · exact absurd (no_badAt_PP hn6 hs M hbnd hX 0 1 (by decide) a0 a1 h0P h1P hbad0 hbad1)
          False.elim
      · have h1_lo : M - n < s a1 := by have := (hbnd a1).1; omega
        have h1_hi : s a1 < M := by have := (hbnd a1).2; omega
        exact ⟨1, a1, a0, hbad1, by simpa [flipOff] using hbad0, h1_lo, h1_hi, h0P⟩
    · have h0_lo : M - n < s a0 := by have := (hbnd a0).1; omega
      have h0_hi : s a0 < M := by have := (hbnd a0).2; omega
      by_cases h1P : s a1 = M
      · exact ⟨0, a0, a1, hbad0, by simpa [flipOff] using hbad1, h0_lo, h0_hi, h1P⟩
      · have h1_lo : M - n < s a1 := by have := (hbnd a1).1; omega
        have h1_hi : s a1 < M := by have := (hbnd a1).2; omega
        exact absurd (no_badAt_XX hn6 hs M hbnd 0 1 (by decide) a0 a1 h0_lo h0_hi h1_lo h1_hi
          hbad0 hbad1) False.elim
  rcases hsplit with ⟨offX, aX, aP, hbadX, hbadP, haX_lo, haX_hi, haP_M⟩
  obtain ⟨wX, hwX_W, hK1, hKn, hdX1, hdXK, hM, hparX, hU_X, hW_X, hxd, hxlo, hxhi, hx1, hx2,
      hd1s, hQ_eq⟩ := X_bad_Q_eq hn6 hs M hbnd offX aX haX_lo haX_hi hbadX
  obtain ⟨wP, hwP_W, hparP, hltP, hcaseP⟩ := P_bad_structure hs M hbnd hX (flipOff offX)
    aP haP_M hbadP
  let K : ℕ := (M - s aX).toNat
  let dX := dPlus n aX wX
  let xstar : Fin n := ⟨(aX.val + (n - K)) % n, Nat.mod_lt _ aX.pos⟩
  let W0P := Finset.univ.filter (fun p => pgt 1 s aP p)
  let dP := dPlus n aP wP
  change 1 ≤ K at hK1; change K ≤ n - 1 at hKn
  change 1 ≤ dX at hdX1; change dX ≤ n - K - 1 at hdXK
  change M = (n : ℤ) - K - dX + 1 at hM
  change ((aX.val : ℤ) + dX + offX.val) % 2 = 0 at hparX
  change ∀ p : Fin n, n - K + 1 ≤ dPlus n aX p → s p = M at hU_X
  change ∀ p : Fin n, dX ≤ dPlus n aX p → dPlus n aX p ≤ n - K - 1 → s p = M - n at hW_X
  change dPlus n aX xstar = n - K at hxd
  change M - n < s xstar at hxlo; change s xstar < M at hxhi
  change M ≤ ((n - K : ℕ) : ℤ) + s xstar at hx1
  change ((n - K : ℕ) : ℤ) + s xstar < M + dX at hx2
  change dX = 1 → s xstar = 0 at hd1s
  change ∀ q : Fin n, s q = M - n → dX ≤ dPlus n aX q ∧ dPlus n aX q ≤ n - K - 1 at hQ_eq
  have hdP1 : 1 ≤ dP := by
    have hpgt := (Finset.mem_filter.mp hwP_W).2
    have hne : aP ≠ wP := fun h => by subst h; exact pgt_irrefl 1 s aP hpgt
    exact dPlus_pos_of_ne hne
  have hdPn : dP ≤ n - 1 := by have := dPlus_lt aP wP; omega
  have hM2 : 2 ≤ M := by clear hparX hparP; omega
  have htypeB : ((Finset.univ.filter (fun v : Fin n => dP ≤ dPlus n aP v)).filter
        (fun v => v ∉ W0P)).card = 1 ∧
      (W0P.filter (fun v => dPlus n aP v < dP)).card = 0 ∧
      ∃ gP : Fin n, dP ≤ dPlus n aP gP ∧ gP ∉ W0P ∧ M - n < s gP ∧ s gP < M ∧
        ∀ v : Fin n, dP ≤ dPlus n aP v → v ≠ gP → v ∈ W0P := by
    rcases hcaseP with ⟨_, _, hminP⟩ | hB
    · exfalso
      let v := prevV aP
      have hdv : dPlus n aP v = n - 1 := dPlus_prevV_self (by omega) aP
      have hsv : s v = M - n := hminP v (by rw [hdv]; omega)
      rcases hQ_eq v hsv with ⟨hv1, hv2⟩
      have hap_ne : aP ≠ aX := fun h => by rw [h] at haP_M; omega
      have hnext : nextV v = aP := by
        ext
        rw [nextV_val_eq, prevV_val_eq (by omega : 2 ≤ n)]
        have haP_lt := aP.isLt
        split_ifs <;> omega
      have hlt_n1 : dPlus n aX v < n - 1 := by clear hparX hparP; omega
      have hdn : dPlus n aX aP = dPlus n aX v + 1 := by rw [← hnext]; exact dPlus_nextV hlt_n1
      by_cases hv_top : dPlus n aX v = n - K - 1
      · have haP_x : aP = xstar := dPlus_inj_right aX (by rw [hdn, hv_top, hxd]; omega)
        rw [haP_x] at haP_M; omega
      · have haP_min := hW_X aP (by clear hparX hparP; omega) (by clear hparX hparP; omega)
        omega
    · exact hB
  rcases htypeB with ⟨_, hLP0, gP, hgP_ge, hgP_notW, hgP_lo, hgP_hi, hRP_in⟩
  have haX_ne_aP : aX ≠ aP := fun h => by rw [h] at haX_hi; omega
  have hAQ_P : ∀ v : Fin n, dX ≤ dPlus n aX v → dPlus n aX v ≤ n - K - 1 →
      s v = M - n ∧ v ∈ W0P := by
    intro v h1 h2
    have hsv := hW_X v h1 h2
    refine ⟨hsv, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    dsimp [pgt]; rw [haP_M, hsv]; have := dPlus_lt aP v; omega
  have haP_cases : (1 ≤ dPlus n aX aP ∧ dPlus n aX aP < dX) ∨
      n - K + 1 ≤ dPlus n aX aP := by
    have hap_ne_x : aP ≠ aX := fun h => by rw [h] at haP_M; omega
    have hpos := dPlus_pos_of_ne hap_ne_x.symm
    by_cases h1 : dPlus n aX aP < dX
    · exact Or.inl ⟨hpos, h1⟩
    · by_cases h2 : dPlus n aX aP ≤ n - K - 1
      · have := hW_X aP (by omega) h2; omega
      · by_cases h3 : dPlus n aX aP = n - K
        · have hx : aP = xstar := dPlus_inj_right aX (h3.trans hxd.symm)
          rw [hx] at haP_M; omega
        · exact Or.inr (by omega)
  rcases haP_cases with ⟨hm1, hmd⟩ | hm_ge
  · exfalso
    let m := dPlus n aX aP
    change 1 ≤ m at hm1; change m < dX at hmd
    have hK_eq1 : K = 1 := by
      by_contra hK2
      have hK_ge2 : 2 ≤ K := by clear hparX hparP; omega
      let plast := prevV aX
      have hplast_X : dPlus n aX plast = n - 1 := dPlus_prevV_self (by omega) aX
      have hplast_M : s plast = M := hU_X plast (by rw [hplast_X]; clear hparX hparP; omega)
      have hplast_ne : plast ≠ aP := fun h => by
        have h1' := congrArg (dPlus n aX) h
        rw [hplast_X] at h1'
        clear hparX hparP; omega
      have hplast_lt_P : dPlus n aP plast < dP := hltP plast hplast_M hplast_ne
      have hlt_aP_plast : dPlus n aX aP < dPlus n aX plast := by
        rw [hplast_X]; clear hparX hparP; omega
      have hplast_P : dPlus n aP plast = n - 1 - m := by
        rw [dPlus_sub_of_lt hlt_aP_plast, hplast_X]
      let q0 : Fin n := ⟨(aX.val + dX) % n, Nat.mod_lt _ aX.pos⟩
      have hq0_X : dPlus n aX q0 = dX := dPlus_step_add aX dX (by clear hparX hparP; omega)
      have hq0_AQ := hAQ_P q0 (by rw [hq0_X]) (by rw [hq0_X]; exact hdXK)
      have hq0_P : dPlus n aP q0 = dX - m := by
        rw [dPlus_sub_of_lt (by rw [hq0_X]; exact hmd), hq0_X]
      have hq0_lt_dP : dPlus n aP q0 < dP := by clear hparX hparP; omega
      have hq0_in_L : q0 ∈ W0P.filter (fun v => dPlus n aP v < dP) :=
        Finset.mem_filter.mpr ⟨hq0_AQ.2, hq0_lt_dP⟩
      rw [Finset.card_eq_zero] at hLP0
      rw [hLP0] at hq0_in_L
      exact Finset.notMem_empty q0 hq0_in_L
    let q0 : Fin n := ⟨(aX.val + dX) % n, Nat.mod_lt _ aX.pos⟩
    have hq0_X : dPlus n aX q0 = dX := dPlus_step_add aX dX (by clear hparX hparP; omega)
    have hq0_AQ := hAQ_P q0 (by rw [hq0_X]) (by rw [hq0_X]; exact hdXK)
    have hq0_P : dPlus n aP q0 = dX - m := by
      rw [dPlus_sub_of_lt (by rw [hq0_X]; exact hmd), hq0_X]
    have hdP_le : dP ≤ dX - m := by
      by_contra hlt
      have hq0_in_L : q0 ∈ W0P.filter (fun v => dPlus n aP v < dP) :=
        Finset.mem_filter.mpr ⟨hq0_AQ.2, by clear hparX hparP; omega⟩
      rw [Finset.card_eq_zero] at hLP0
      rw [hLP0] at hq0_in_L
      exact Finset.notMem_empty q0 hq0_in_L
    have haX_P : dPlus n aP aX = n - m := by
      have hsym := dPlus_add_symm haX_ne_aP
      dsimp [m]; clear hparX hparP; omega
    have haX_notW : aX ∉ W0P := by
      intro hmem
      have hpgt := (Finset.mem_filter.mp hmem).2
      dsimp [pgt] at hpgt
      rw [haP_M, haX_P] at hpgt
      have hK' : (K : ℤ) = M - s aX := Int.toNat_of_nonneg (by omega)
      clear hparX hparP; omega
    have hgP_eq : gP = aX := by
      by_contra hne
      exact haX_notW (hRP_in aX (by rw [haX_P]; clear hparX hparP; omega) (Ne.symm hne))
    have haX_bnd : M - n + dP ≤ (dPlus n aP aX : ℤ) + s aX - n ∧
        (dPlus n aP aX : ℤ) + s aX - n ≤ M - 1 := by
      have hK' : (K : ℤ) = M - s aX := Int.toNat_of_nonneg (by omega)
      rw [haX_P]; clear hparX hparP; omega
    have hR_aX : ∀ v : Fin n, dP ≤ dPlus n aP v → v ≠ aX → pgt 1 s aP v := by
      intro v hv hne
      have hvW := hRP_in v hv (by rw [hgP_eq]; exact hne)
      exact (Finset.mem_filter.mp hvW).2
    have hsum_TP := P_typeB_sum_eq hs M hbnd aP aX haP_M dP hdP1 hdPn
      (by rw [haX_P]; clear hparX hparP; omega) haX_bnd hR_aX
    let TP := Finset.univ.filter (fun v : Fin n => dP ≤ dPlus n aP v)
    have haX_in_TP : aX ∈ TP := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [haX_P]; clear hparX hparP; omega⟩
    have hx_P : dPlus n aP xstar = (n - 1) - m := by
      have hlt_x : dPlus n aX aP < dPlus n aX xstar := by rw [hxd]; clear hparX hparP; omega
      rw [dPlus_sub_of_lt hlt_x, hxd, hK_eq1]
    have hx_in_TP : xstar ∈ TP := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hx_P]; clear hparX hparP; omega⟩
    have hx_ne_aX : xstar ≠ aX := fun h => by
      have := congrArg (dPlus n aX) h; rw [hxd, dPlus_self] at this; clear hparX hparP; omega
    have hsum_sub : ∑ v ∈ TP, (s v - (M - n)) =
        (s aX - (M - n)) + (s xstar - (M - n)) +
          ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) := by
      have hx_in2 : xstar ∈ TP.erase aX := Finset.mem_erase.mpr ⟨hx_ne_aX, hx_in_TP⟩
      rw [← Finset.add_sum_erase TP _ haX_in_TP, ← Finset.add_sum_erase (TP.erase aX) _ hx_in2]
      ring
    rw [hsum_sub] at hsum_TP
    have hrem_nn : 0 ≤ ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) :=
      Finset.sum_nonneg (fun v _ => by have := (hbnd v).1; omega)
    have hK' : (K : ℤ) = M - s aX := Int.toNat_of_nonneg (by omega)
    have haX_val : s aX - (M - n) = n - 1 := by clear hparX hparP; omega
    have hx_val_ge : 1 ≤ s xstar - (M - n) := by clear hparX hparP; omega
    have hrem_zero : ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) = 0 := by
      clear hparX hparP; omega
    have hrem_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => by have := (hbnd v).1; omega)).mp hrem_zero
    by_cases hdP_lt : dP < dX - m
    · let u : Fin n := ⟨(aP.val + dP) % n, Nat.mod_lt _ aP.pos⟩
      have hu_P : dPlus n aP u = dP := dPlus_step_add aP dP (by clear hparX hparP; omega)
      have hu_X : dPlus n aX u = m + dP := by
        have hu_lt_P : dPlus n aP u < dPlus n aP aX := by
          rw [hu_P, haX_P]; clear hparX hparP; omega
        have h1' := dPlus_add_of_lt (a := aP) (b := aX) (p := u)
          (fun h => by rw [h, dPlus_self] at hu_P; omega) hu_lt_P
        rw [hu_P] at h1'
        have hsym := dPlus_add_symm haX_ne_aP
        dsimp [m] at hsym ⊢
        clear hparX hparP; omega
      have hu_in_TP : u ∈ TP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu_P]⟩
      have hu_ne_aX : u ≠ aX := fun h => by
        rw [h, dPlus_self] at hu_X; clear hparX hparP; omega
      have hu_ne_x : u ≠ xstar := fun h => by
        rw [h, hxd, hK_eq1] at hu_X; clear hparX hparP; omega
      have hu_in_rem : u ∈ (TP.erase aX).erase xstar :=
        Finset.mem_erase.mpr ⟨hu_ne_x, Finset.mem_erase.mpr ⟨hu_ne_aX, hu_in_TP⟩⟩
      have hsu : s u = M - n := by have := hrem_all u hu_in_rem; clear hparX hparP; omega
      have hu_aq := hQ_eq u hsu
      clear hparX hparP; omega
    · have hdP_eq : dP = dX - m := by clear hparX hparP; omega
      have hdP_z : (dP : ℤ) = (dX : ℤ) - m := by
        rw [hdP_eq, Int.ofNat_sub (le_of_lt hmd)]
      exact parity_flip_impossible hparX hparP (dPlus_mod2 heven aX aP) hdP_z
  · let m := dPlus n aX aP
    change n - K + 1 ≤ m at hm_ge
    have hm_exact : m = n - K + 1 := by
      by_contra hne
      have hm_gt : n - K + 1 < m := by clear hparX hparP; omega
      let plast := prevV aP
      have hplast_P : dPlus n aP plast = n - 1 := dPlus_prevV_self (by omega) aP
      have hplast_X : dPlus n aX plast = m - 1 := by
        dsimp [plast]; exact dPlus_prevV (by omega) (by clear hparX hparP; omega)
      have hplast_M : s plast = M := hU_X plast (by rw [hplast_X]; clear hparX hparP; omega)
      by_cases hplast_g : plast = gP
      · rw [← hplast_g, hplast_M] at hgP_hi; omega
      · have hplast_W := hRP_in plast (by rw [hplast_P]; omega) hplast_g
        have hpgt := (Finset.mem_filter.mp hplast_W).2
        dsimp [pgt] at hpgt
        rw [haP_M, hplast_M] at hpgt
        have := dPlus_lt aP plast; omega
    have hK_ge2 : 2 ≤ K := by have := dPlus_lt aX aP; dsimp [m] at hm_exact; omega
    have hap_ne : aX ≠ aP := fun h => by
      have h1' := congrArg (dPlus n aX) h
      rw [dPlus_self] at h1'
      dsimp [m] at hm_exact; omega
    have hx_P : dPlus n aP xstar = n - 1 := by
      have hsym := dPlus_add_symm hap_ne
      have hdx_lt : dPlus n aX xstar < dPlus n aX aP := by
        rw [hxd]; change n - K < m; clear hparX hparP; omega
      have hx_ne : xstar ≠ aX := fun h => by
        have := congrArg (dPlus n aX) h; rw [hxd, dPlus_self] at this; omega
      have h1 := dPlus_add_of_lt hx_ne hdx_lt
      rw [hxd] at h1
      dsimp [m] at hm_exact
      clear hparX hparP; omega
    have haP_next : aP = nextV xstar := by
      apply dPlus_inj_right aX
      have hlt_x : dPlus n aX xstar < n - 1 := by rw [hxd]; clear hparX hparP; omega
      rw [dPlus_nextV hlt_x, hxd]; exact hm_exact
    have hx_notW : xstar ∉ W0P := by
      intro hmem
      have hpgt := (Finset.mem_filter.mp hmem).2
      dsimp [pgt] at hpgt
      rw [haP_M, hx_P] at hpgt
      clear hparX hparP; omega
    have hgP_eq : gP = xstar := by
      by_contra hne
      exact hx_notW (hRP_in xstar (by rw [hx_P]; omega) (Ne.symm hne))
    have haX_P : dPlus n aP aX = K - 1 := by
      have hsym := dPlus_add_symm hap_ne
      dsimp [m] at hm_exact
      clear hparX hparP; omega
    have haX_in_W : aX ∈ W0P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ aX, ?_⟩
      dsimp [pgt]
      rw [haP_M, haX_P]
      have hK' : (K : ℤ) = M - s aX := Int.toNat_of_nonneg (by omega)
      clear hparX hparP; omega
    have hdP_le : dP ≤ K - 1 := by
      by_contra hlt
      have haX_in_L : aX ∈ W0P.filter (fun v => dPlus n aP v < dP) :=
        Finset.mem_filter.mpr ⟨haX_in_W, by clear hparX hparP; omega⟩
      rw [Finset.card_eq_zero] at hLP0
      rw [hLP0] at haX_in_L
      exact Finset.notMem_empty aX haX_in_L
    have hdP_eq : dP = K - 1 := by
      by_contra hne
      have hdP_lt : dP < K - 1 := by clear hparX hparP; omega
      have hK_ge3 : 3 ≤ K := by clear hparX hparP; omega
      let plast := prevV aX
      have hplast_X : dPlus n aX plast = n - 1 := dPlus_prevV_self (by omega) aX
      have hplast_M : s plast = M := hU_X plast (by rw [hplast_X]; clear hparX hparP; omega)
      have hplast_P : dPlus n aP plast = K - 2 := by
        dsimp [plast]
        rw [dPlus_prevV (by omega) (by rw [haX_P]; omega), haX_P]
        omega
      have hplast_ne : plast ≠ xstar := fun h => by
        rw [h, hx_P] at hplast_P; clear hparX hparP; omega
      have hplast_W := hRP_in plast (by rw [hplast_P]; clear hparX hparP; omega)
        (by rw [hgP_eq]; exact hplast_ne)
      have hpgt := (Finset.mem_filter.mp hplast_W).2
      dsimp [pgt] at hpgt
      rw [haP_M, hplast_M] at hpgt
      omega
    have hx_bnd : M - n + dP ≤ (dPlus n aP xstar : ℤ) + s xstar - n ∧
        (dPlus n aP xstar : ℤ) + s xstar - n ≤ M - 1 := by
      rw [hx_P]; clear hparX hparP; omega
    have hR_x : ∀ v : Fin n, dP ≤ dPlus n aP v → v ≠ xstar → pgt 1 s aP v := by
      intro v hv hne
      have hvW := hRP_in v hv (by rw [hgP_eq]; exact hne)
      exact (Finset.mem_filter.mp hvW).2
    have hsum_TP := P_typeB_sum_eq hs M hbnd aP xstar haP_M dP hdP1 hdPn
      (by rw [hx_P]; clear hparX hparP; omega) hx_bnd hR_x
    let TP := Finset.univ.filter (fun v : Fin n => dP ≤ dPlus n aP v)
    have haX_in_TP : aX ∈ TP := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [haX_P]; clear hparX hparP; omega⟩
    have hx_in_TP : xstar ∈ TP := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hx_P]; clear hparX hparP; omega⟩
    have hx_ne_aX : xstar ≠ aX := fun h => by
      have := congrArg (dPlus n aX) h; rw [hxd, dPlus_self] at this; clear hparX hparP; omega
    have hsum_sub : ∑ v ∈ TP, (s v - (M - n)) =
        (s aX - (M - n)) + (s xstar - (M - n)) +
          ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) := by
      have hx_in2 : xstar ∈ TP.erase aX := Finset.mem_erase.mpr ⟨hx_ne_aX, hx_in_TP⟩
      rw [← Finset.add_sum_erase TP _ haX_in_TP, ← Finset.add_sum_erase (TP.erase aX) _ hx_in2]
      ring
    rw [hsum_sub] at hsum_TP
    have hrem_nn : 0 ≤ ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) :=
      Finset.sum_nonneg (fun v _ => by have := (hbnd v).1; omega)
    have hK' : (K : ℤ) = M - s aX := Int.toNat_of_nonneg (by omega)
    have haX_val : s aX - (M - n) = n - K := by clear hparX hparP; omega
    have hx_val_ge : (K : ℤ) ≤ s xstar - (M - n) := by clear hparX hparP; omega
    have hrem_zero : ∑ v ∈ (TP.erase aX).erase xstar, (s v - (M - n)) = 0 := by
      clear hparX hparP; omega
    have hrem_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => by have := (hbnd v).1; omega)).mp hrem_zero
    have hdX_eq1 : dX = 1 := by
      by_contra hne
      have hdX_ge2 : 2 ≤ dX := by clear hparX hparP; omega
      let u : Fin n := ⟨(aX.val + 1) % n, Nat.mod_lt _ aX.pos⟩
      have hu_X : dPlus n aX u = 1 := dPlus_step_add aX 1 (by clear hparX hparP; omega)
      have hu_ne_aX : u ≠ aX := fun h => by
        rw [h, dPlus_self] at hu_X; clear hparX hparP; omega
      have hu_lt_m : dPlus n aX u < dPlus n aX aP := by
        rw [hu_X]; change 1 < m; clear hparX hparP; omega
      have hu_P : dPlus n aP u = K := by
        have h1' := dPlus_add_of_lt hu_ne_aX hu_lt_m
        rw [haX_P, hu_X] at h1'; clear hparX hparP; omega
      have hu_in_TP : u ∈ TP := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hu_P]; clear hparX hparP; omega⟩
      have hu_ne_x : u ≠ xstar := fun h => by
        rw [h, hxd] at hu_X; clear hparX hparP; omega
      have hu_in_rem : u ∈ (TP.erase aX).erase xstar :=
        Finset.mem_erase.mpr ⟨hu_ne_x, Finset.mem_erase.mpr ⟨hu_ne_aX, hu_in_TP⟩⟩
      have hsu : s u = M - n := by have := hrem_all u hu_in_rem; clear hparX hparP; omega
      have hu_aq := hQ_eq u hsu
      clear hparX hparP; omega
    have hsx_zero : s xstar = 0 := hd1s hdX_eq1
    have hK_eq_nM : (K : ℤ) = n - M := by
      linarith only [hsum_TP, hrem_zero, haX_val, hsx_zero]
    have haX_val2 : s aX = 2 * M - n := by
      linarith only [hK_eq_nM, hK']
    have hK2z : (2 : ℤ) ≤ K := by exact_mod_cast hK_ge2
    have hM_top : M ≤ (n : ℤ) - 2 := by
      linarith only [hK_eq_nM, hK2z]
    have hM_nat : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by linarith only [hM2])
    have hKn' : K ≤ n := le_trans hKn (Nat.sub_le n 1)
    have hx_d2 : dPlus n aX xstar = M.toNat := by
      apply (Nat.cast_inj (R := ℤ)).mp
      rw [hxd, Int.ofNat_sub hKn']
      linarith only [hK_eq_nM, hM_nat]
    have haP_d2 : dPlus n aX aP = M.toNat + 1 := by
      apply (Nat.cast_inj (R := ℤ)).mp
      change (m : ℤ) = (M.toNat : ℤ) + 1
      rw [hm_exact, Nat.cast_add, Nat.cast_one, Int.ofNat_sub hKn']
      linarith only [hK_eq_nM, hM_nat]
    have hnKM : n - K = M.toNat := hxd.symm.trans hx_d2
    have hpar_ax : ((aX.val : ℤ) + 1 + offX.val) % 2 = 0 := by
      have heq1 : (dX : ℤ) = 1 := by exact_mod_cast hdX_eq1
      change ((aX.val : ℤ) + dX + offX.val) % 2 = 0 at hparX
      rw [heq1] at hparX; exact hparX
    refine ⟨offX, aX, aP, xstar, hbadX, hbadP, hM2, hM_top, haX_val2, haP_M, hsx_zero,
      hx_d2, haP_d2, haP_next, ?_, ?_, hpar_ax⟩
    · intro p h1 h2
      exact hW_X p (by rw [hdX_eq1]; exact h1) (by rw [hnKM]; exact h2)
    · intro p h1
      exact hU_X p (by rw [hnKM]; exact h1)

private lemma s'_not_bad_aX {n : ℕ} {s' : Fin n → ℤ} {M : ℤ} {M_nat : ℕ}
    (hM_eq : (M_nat : ℤ) = M) (hM_top : M_nat ≤ n - 2) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M)
    (off' : Fin 2) : ¬ BadAt n s' off' aX := by
  intro hbad
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp aX.pos⟩
  let W0' := Finset.univ.filter (fun p => pgt 1 s' aX p)
  let U0' := Finset.univ.filter (fun p => pgt 1 s' p aX)
  obtain ⟨w, hwW, _, _, _, _, _, _, hineq⟩ := badAt_extract off' aX hbad
  let d := dPlus n aX w
  have hW0_sub : ∀ p ∈ W0', 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1 := by
    intro p hp
    have hpgt := (Finset.mem_filter.mp hp).2
    have hpaX : p ≠ aX := fun h => by
      rw [h] at hpgt
      exact pgt_irrefl 1 s' aX hpgt
    have hp_pos : 0 < dPlus n aX p := dPlus_pos_of_ne hpaX.symm
    dsimp [pgt] at hpgt
    rw [hs'_aX] at hpgt
    by_cases h1' : p = q
    · rw [h1', hq_d, hs'_q] at hpgt; omega
    · by_cases h2' : dPlus n aX p ≤ M_nat - 1
      · refine ⟨?_, h2'⟩
        by_contra hlt2
        have hdp1 : dPlus n aX p = 1 := by omega
        exact h1' (dPlus_inj_right aX (hdp1.trans hq_d.symm))
      · by_cases h3' : dPlus n aX p = M_nat
        · have hx : p = xstar := dPlus_inj_right aX (h3'.trans hx_d.symm)
          rw [h3', hx, hs'_xstar] at hpgt; omega
        · by_cases h4' : p = aP
          · rw [h4', hs'_aP, haP_d] at hpgt; omega
          · have hgt : M_nat + 2 ≤ dPlus n aX p := by
              by_contra hle
              have heq : dPlus n aX p = M_nat + 1 := by omega
              exact h4' (dPlus_inj_right aX (heq.trans haP_d.symm))
            rw [hs'_high p hgt] at hpgt; omega
  have hM3 : 3 ≤ M_nat := by
    have := hW0_sub w hwW
    change 2 ≤ d ∧ d ≤ M_nat - 1 at this
    omega
  have hW0_eq : W0' = Finset.univ.filter
      (fun p : Fin n => 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1) := by
    ext p
    simp only [W0', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp; exact hW0_sub p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
    · rintro ⟨hp1, hp2⟩
      dsimp [pgt]
      rw [hs'_aX, hs'_low p hp1 hp2]
      omega
  have hR_eq : W0'.filter (fun v => d ≤ dPlus n aX v) = Finset.univ.filter
      (fun v : Fin n => d ≤ dPlus n aX v ∧ dPlus n aX v ≤ M_nat - 1) := by
    ext v
    simp only [hW0_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd_sub := hW0_sub w hwW
    change 2 ≤ d ∧ d ≤ M_nat - 1 at hd_sub
    omega
  have hW0_card : W0'.card = M_nat - 2 := by
    rw [hW0_eq, dPlus_Icc_card aX 2 (M_nat - 1) (by omega) (by omega)]; omega
  have hR_card : (W0'.filter (fun v => d ≤ dPlus n aX v)).card = M_nat - d := by
    have hd_sub := hW0_sub w hwW
    change 2 ≤ d ∧ d ≤ M_nat - 1 at hd_sub
    rw [hR_eq, dPlus_Icc_card aX d (M_nat - 1) hd_sub.2 (by omega)]; omega
  have hU0_eq : U0' = Finset.univ.filter
      (fun p : Fin n => M_nat + 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ n - 1) := by
    ext p
    simp only [U0', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpgt
      have hpa : p ≠ aX := fun h => by
        rw [h] at hpgt
        exact pgt_irrefl 1 s' aX hpgt
      dsimp [pgt] at hpgt
      rw [hs'_aX] at hpgt
      have hsym := dPlus_add_symm hpa
      by_cases h1' : dPlus n aX p ≤ M_nat + 1
      · by_cases hpq : p = q
        · rw [hpq, hq_d] at hsym; rw [hpq, hs'_q] at hpgt; omega
        · by_cases hpx : p = xstar
          · rw [hpx, hx_d] at hsym; rw [hpx, hs'_xstar] at hpgt; omega
          · by_cases hpP : p = aP
            · rw [hpP, hs'_aP] at hpgt; omega
            · have hp2 : 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1 := by
                have hpos := dPlus_pos_of_ne hpa.symm
                have : dPlus n aX p ≠ 1 := fun h => hpq (dPlus_inj_right aX (h.trans hq_d.symm))
                have : dPlus n aX p ≠ M_nat :=
                  fun h => hpx (dPlus_inj_right aX (h.trans hx_d.symm))
                have : dPlus n aX p ≠ M_nat + 1 :=
                  fun h => hpP (dPlus_inj_right aX (h.trans haP_d.symm))
                omega
              rw [hs'_low p hp2.1 hp2.2] at hpgt; omega
      · exact ⟨by omega, by have := dPlus_lt aX p; omega⟩
    · rintro ⟨hp1, hp2⟩
      have hpa : p ≠ aX := fun h => by rw [h, dPlus_self] at hp1; omega
      have hsym := dPlus_add_symm hpa
      dsimp [pgt]
      rw [hs'_high p hp1, hs'_aX]
      omega
  have hU0_card : U0'.card = n - M_nat - 2 := by
    by_cases htop : M_nat = n - 2
    · have hU0_empty : U0' = ∅ := by
        rw [hU0_eq, Finset.filter_eq_empty_iff]
        intro p _
        have hlt := dPlus_lt aX p
        clear hineq hW0_eq hR_eq hW0_card hR_card hU0_eq hW0_sub
        omega
      rw [hU0_empty, Finset.card_empty, htop]; omega
    · have hn4 : 4 ≤ n := by clear hineq hW0_eq hR_eq hW0_card hR_card hU0_eq; omega
      rw [hU0_eq, dPlus_Icc_card aX (M_nat + 2) (n - 1)
        (by clear hineq hW0_eq hR_eq hW0_card hR_card hU0_eq; omega)
        (by clear hineq hW0_eq hR_eq hW0_card hR_card hU0_eq; omega)]
      clear hineq hW0_eq hR_eq hW0_card hR_card hU0_eq
      omega
  have hd_sub := hW0_sub w hwW
  change 2 ≤ d ∧ d ≤ M_nat - 1 at hd_sub
  have hW0z : (W0'.card : ℤ) = (M_nat : ℤ) - 2 := by rw [hW0_card]; omega
  have hRz : ((W0'.filter (fun v => d ≤ dPlus n aX v)).card : ℤ) = (M_nat : ℤ) - d := by
    rw [hR_card]; omega
  have hU0z : (U0'.card : ℤ) = (n : ℤ) - M_nat - 2 := by rw [hU0_card]; omega
  change (W0'.card : ℤ) + n ≤ (d : ℤ) +
    2 * ((W0'.filter (fun v => d ≤ dPlus n aX v)).card : ℤ) +
    (if ((aX.val : ℤ) + d + off'.val) % 2 = 0 then (1 : ℤ) else 0) + (U0'.card : ℤ) at hineq
  rw [hW0z, hRz, hU0z] at hineq
  dsimp only [d] at hd_sub hineq
  split_ifs at hineq <;> omega

private lemma s'_not_bad_q {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) {s' : Fin n → ℤ}
    {M : ℤ} {M_nat : ℕ} (hM_eq : (M_nat : ℤ) = M)
    (hM_top : M_nat ≤ n - 2) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M)
    (hbnd' : ∀ p : Fin n, M - n ≤ s' p ∧ s' p ≤ M)
    (offX : Fin 2) (hparX : ((aX.val : ℤ) + 1 + offX.val) % 2 = 0) :
    ¬ BadAt n s'
      (if M = 2 then ⟨aX.val % 2, Nat.mod_lt _ (by omega)⟩
        else ⟨(aX.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) q := by
  intro hbad
  have : NeZero n := ⟨by omega⟩
  let off' : Fin 2 := if M = 2 then ⟨aX.val % 2, Nat.mod_lt _ (by omega)⟩
    else ⟨(aX.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
  let W0' := Finset.univ.filter (fun p => pgt 1 s' q p)
  let U0' := Finset.univ.filter (fun p => pgt 1 s' p q)
  obtain ⟨w, hwW, hd_pos, hd_lt, _, _, _, hLG, _⟩ := badAt_extract off' q hbad
  let d := dPlus n q w
  let L := W0'.filter (fun v => dPlus n q v < d)
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n q v)).filter (fun v => v ∉ W0')
  change 1 ≤ d at hd_pos; change d ≤ n - 1 at hd_lt
  have hU0_zero : U0'.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    dsimp [pgt]; rw [hs'_q]; have := (hbnd' p).2; omega
  have haX_ne_q : aX ≠ q := fun h => by rw [h, dPlus_self] at hq_d; omega
  have hqa_d : dPlus n q aX = n - 1 := by
    have hsym := dPlus_add_symm haX_ne_q
    rw [hq_d] at hsym; omega
  have hW0_all : ∀ p : Fin n, 1 ≤ dPlus n q p → dPlus n q p ≤ M_nat → p ∈ W0' := by
    intro p h1' h2'
    have hpaX : p ≠ aX := fun h => by rw [h, hqa_d] at h2'; omega
    have hp_pos_X : 1 ≤ dPlus n aX p := dPlus_pos_of_ne hpaX.symm
    have hpq : p ≠ q := fun h => by rw [h, dPlus_self] at h1'; omega
    have hlt_qp : dPlus n aX q < dPlus n aX p := by
      rw [hq_d]
      by_contra hle
      have : dPlus n aX p = 1 := by omega
      exact hpq (dPlus_inj_right aX (this.trans hq_d.symm))
    have hp_X : dPlus n aX p = dPlus n q p + 1 := by
      have hsub := dPlus_sub_of_lt hlt_qp
      rw [hq_d] at hsub; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    dsimp [pgt]; rw [hs'_q]
    by_cases hp_le : dPlus n q p ≤ M_nat - 2
    · rw [hs'_low p (by omega) (by omega)]; have := dPlus_lt q p; omega
    · by_cases hp_x : dPlus n q p = M_nat - 1
      · have hpx : p = xstar := dPlus_inj_right aX (by rw [hp_X, hx_d]; omega)
        have hqx : dPlus n q xstar = M_nat - 1 := by rw [← hpx]; exact hp_x
        rw [hpx, hs'_xstar, hqx]; omega
      · have hpp : p = aP := dPlus_inj_right aX (by rw [hp_X, haP_d]; omega)
        rw [hpp, hs'_aP]; have := dPlus_lt q aP; omega
  have haX_notW : aX ∉ W0' := by
    intro hmem
    have hpgt := (Finset.mem_filter.mp hmem).2
    dsimp [pgt] at hpgt
    rw [hs'_q, hs'_aX, hqa_d] at hpgt; omega
  have haX_in_Ge : aX ∈ Ge := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hqa_d]; exact hd_lt⟩, haX_notW⟩
  have hGe_pos : 1 ≤ Ge.card := Finset.card_pos.mpr ⟨aX, haX_in_Ge⟩
  rw [hU0_zero] at hLG
  change (L.card : ℤ) + (Ge.card : ℤ) ≤
    (if ((q.val : ℤ) + d + off'.val) % 2 = 0 then (1 : ℤ) else 0) + (0 : ℕ) at hLG
  have hpar1 : ((q.val : ℤ) + d + off'.val) % 2 = 0 := by
    by_contra hne
    simp only [hne, ite_false] at hLG
    omega
  have hGe1 : Ge.card = 1 := by simp only [hpar1, ite_true] at hLG; omega
  have hL0 : L.card = 0 := by simp only [hpar1, ite_true] at hLG; omega
  have hd_eq1 : d = 1 := by
    by_contra hne
    have hd_ge2 : 2 ≤ d := by omega
    let u : Fin n := ⟨(q.val + 1) % n, Nat.mod_lt _ q.pos⟩
    have hu_q : dPlus n q u = 1 := dPlus_step_add q 1 (by omega)
    have hu_in_W : u ∈ W0' := hW0_all u (by rw [hu_q]) (by rw [hu_q]; omega)
    have hu_in_L : u ∈ L := Finset.mem_filter.mpr ⟨hu_in_W, by rw [hu_q]; omega⟩
    rw [Finset.card_eq_zero] at hL0
    rw [hL0] at hu_in_L
    exact Finset.notMem_empty u hu_in_L
  have hGe_eq : Ge = {aX} := Finset.card_eq_one.mp hGe1 |>.elim fun x hx => by
    have hmem : aX ∈ ({x} : Finset (Fin n)) := hx ▸ haX_in_Ge
    rw [Finset.mem_singleton] at hmem
    rw [hx, hmem]
  have hM_eq_top : M_nat = n - 2 := by
    by_contra hne
    have hM_lt : M_nat ≤ n - 3 := by omega
    let u : Fin n := ⟨(q.val + (M_nat + 1)) % n, Nat.mod_lt _ q.pos⟩
    have hu_q : dPlus n q u = M_nat + 1 := dPlus_step_add q (M_nat + 1) (by omega)
    have hu_ne_aX : u ≠ aX := fun h => by rw [h, hqa_d] at hu_q; omega
    have hu_lt_aX : dPlus n q u < dPlus n q aX := by rw [hu_q, hqa_d]; omega
    have hu_X : dPlus n aX u = M_nat + 2 := by
      have h1' := dPlus_add_of_lt (a := q) (b := aX) (p := u)
        (fun h => by rw [h, dPlus_self] at hu_q; omega) hu_lt_aX
      rw [hq_d, hu_q] at h1'; omega
    have hu_s : s' u = M := hs'_high u (by rw [hu_X])
    have hu_notW : u ∉ W0' := by
      intro hmem
      have hpgt := (Finset.mem_filter.mp hmem).2
      dsimp [pgt] at hpgt; rw [hs'_q, hu_s] at hpgt
      have := dPlus_lt q u; omega
    have hu_in_Ge : u ∈ Ge := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu_q]; omega⟩, hu_notW⟩
    rw [hGe_eq, Finset.mem_singleton] at hu_in_Ge
    exact hu_ne_aX hu_in_Ge
  have hM_gt2 : M ≠ 2 := by clear hpar1 hparX; omega
  have hoff'_val : off'.val = (aX.val + 1) % 2 := by
    dsimp [off']; simp [hM_gt2]
  have hmod2 : ((aX.val : ℤ) + 1) % 2 = (q.val : ℤ) % 2 := by
    have h := dPlus_mod2 heven aX q
    rw [hq_d] at h
    exact h
  have hd_z : (d : ℤ) = 1 := by exact_mod_cast hd_eq1
  rw [hd_z, hoff'_val] at hpar1
  omega

private lemma s'_xstar_W0_eq {n : ℕ} {s' : Fin n → ℤ}
    {M : ℤ} {M_nat : ℕ} (hM_eq : (M_nat : ℤ) = M)
    (hM_top : M_nat ≤ n - 2) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (haP_x : dPlus n xstar aP = 1) (hxa : dPlus n xstar aX = n - M_nat)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M) :
    Finset.univ.filter (fun p => pgt 1 s' xstar p) = {aP} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hpgt
    dsimp [pgt] at hpgt
    rw [hs'_xstar] at hpgt
    by_contra hne
    by_cases h1' : p = xstar
    · rw [h1', hs'_xstar, dPlus_self] at hpgt; omega
    · by_cases h2' : p = q
      · rw [h2', hs'_q] at hpgt; omega
      · by_cases h3' : p = aX
        · rw [h3', hs'_aX, hxa] at hpgt; omega
        · by_cases h4' : M_nat + 2 ≤ dPlus n aX p
          · rw [hs'_high p h4'] at hpgt; omega
          · have hlow_p : 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1 := by
              have hpos := dPlus_pos_of_ne (fun h => h3' h.symm)
              have hne1 : dPlus n aX p ≠ 1 :=
                fun h => h2' (dPlus_inj_right aX (h.trans hq_d.symm))
              have hneM : dPlus n aX p ≠ M_nat :=
                fun h => h1' (dPlus_inj_right aX (h.trans hx_d.symm))
              have hneM1 : dPlus n aX p ≠ M_nat + 1 :=
                fun h => hne (dPlus_inj_right aX (h.trans haP_d.symm))
              clear hpgt hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
              omega
            have hx_p : dPlus n xstar p = n - M_nat + dPlus n aX p := by
              have hlt_x : dPlus n aX p < dPlus n aX xstar := by
                rw [hx_d]; clear hpgt; omega
              have h1'' := dPlus_add_of_lt (a := aX) (b := xstar) (p := p) h3' hlt_x
              rw [hxa] at h1''; exact h1''
            rw [hs'_low p hlow_p.1 hlow_p.2, hx_p] at hpgt
            omega
  · rintro rfl
    dsimp [pgt]
    rw [hs'_xstar, hs'_aP, haP_x]
    omega

private lemma s'_xstar_U0_eq {n : ℕ} {s' : Fin n → ℤ}
    {M : ℤ} {M_nat : ℕ} (hM_eq : (M_nat : ℤ) = M)
    (hM_top : M_nat ≤ n - 2) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M) :
    Finset.univ.filter (fun p => pgt 1 s' p xstar) = {q} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hpgt
    dsimp [pgt] at hpgt
    rw [hs'_xstar] at hpgt
    by_contra hne
    by_cases h1' : p = xstar
    · rw [h1', hs'_xstar, dPlus_self] at hpgt; omega
    · by_cases h2' : p = aP
      · rw [h2', hs'_aP] at hpgt; omega
      · by_cases h3' : p = aX
        · rw [h3', hs'_aX, hx_d] at hpgt; omega
        · by_cases h4' : 2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1
          · rw [hs'_low p h4'.1 h4'.2] at hpgt
            clear hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
            omega
          · have hhi_p : M_nat + 2 ≤ dPlus n aX p := by
              have hpos := dPlus_pos_of_ne (fun h => h3' h.symm)
              have hne1 : dPlus n aX p ≠ 1 :=
                fun h => hne (dPlus_inj_right aX (h.trans hq_d.symm))
              have hneM : dPlus n aX p ≠ M_nat :=
                fun h => h1' (dPlus_inj_right aX (h.trans hx_d.symm))
              have hneM1 : dPlus n aX p ≠ M_nat + 1 :=
                fun h => h2' (dPlus_inj_right aX (h.trans haP_d.symm))
              clear hpgt hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
              omega
            have hpx : dPlus n p xstar = n - (dPlus n aX p - M_nat) := by
              have hsym_px := dPlus_add_symm (fun h => h1' h.symm : xstar ≠ p)
              have hlt_x : dPlus n aX xstar < dPlus n aX p := by
                rw [hx_d]; clear hpgt; omega
              have h1'' := dPlus_sub_of_lt (a := aX) (b := xstar) (p := p) hlt_x
              rw [hx_d] at h1''
              clear hpgt hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
              omega
            rw [hs'_high p hhi_p, hpx] at hpgt
            have := dPlus_lt aX p
            omega
  · intro hp
    rw [hp]
    dsimp [pgt]
    rw [hs'_xstar, hs'_q]
    have hqx : dPlus n q xstar = M_nat - 1 := by
      have h1'' := dPlus_sub_of_lt (a := aX) (b := q) (p := xstar) (by rw [hq_d, hx_d]; omega)
      rw [hq_d, hx_d] at h1''; exact h1''
    rw [hqx]; omega

private lemma s'_not_bad_xstar {n : ℕ} (hn6 : 6 ≤ n) {s' : Fin n → ℤ}
    {M : ℤ} {M_nat : ℕ} (hM_eq : (M_nat : ℤ) = M)
    (hM_top : M_nat ≤ n - 2) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (haP_next : aP = nextV xstar)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M)
    (off' : Fin 2) : ¬ BadAt n s' off' xstar := by
  intro hbad
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp xstar.pos⟩
  have haP_x : dPlus n xstar aP = 1 := by
    rw [haP_next]
    exact dPlus_nextV_self (by omega) xstar
  have hx_ne_aX : xstar ≠ aX := fun h => by rw [h, dPlus_self] at hx_d; omega
  have hxa : dPlus n xstar aX = n - M_nat := by
    have hsym := dPlus_add_symm hx_ne_aX.symm
    rw [hx_d] at hsym; omega
  let W0' := Finset.univ.filter (fun p => pgt 1 s' xstar p)
  let U0' := Finset.univ.filter (fun p => pgt 1 s' p xstar)
  have hW0_eq : W0' = {aP} := s'_xstar_W0_eq hM_eq hM_top hM2 aX q xstar aP hq_d hx_d
    haP_d haP_x hxa hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
  have hU0_eq : U0' = {q} := s'_xstar_U0_eq hM_eq hM_top hM2 aX q xstar aP hq_d hx_d
    haP_d hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high
  obtain ⟨w, hwW, _, _, _, _, _, hLG, _⟩ := badAt_extract off' xstar hbad
  let d := dPlus n xstar w
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n xstar v)).filter
    (fun v => v ∉ W0')
  have hw_eq : w = aP := by rw [← Finset.mem_singleton, ← hW0_eq]; exact hwW
  have hd_eq1 : d = 1 := by dsimp [d]; rw [hw_eq, haP_x]
  have hGe_eq : Ge = Finset.univ.filter (fun v : Fin n => 2 ≤ dPlus n xstar v) := by
    ext v
    simp only [Ge, Finset.mem_filter, Finset.mem_univ, true_and, hW0_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨h1', hne⟩
      rw [hd_eq1] at h1'
      have hne1 : dPlus n xstar v ≠ 1 :=
        fun h => hne (dPlus_inj_right xstar (h.trans haP_x.symm))
      exact Nat.lt_of_le_of_ne h1' hne1.symm
    · intro h1'
      rw [hd_eq1]
      exact ⟨le_trans (by decide : 1 ≤ 2) h1',
        fun h => by rw [h, haP_x] at h1'; exact absurd h1' (by decide)⟩
  have hGe_card : Ge.card = n - 2 := by
    have hn2 : 2 ≤ n - 1 := Nat.le_sub_one_of_lt (lt_of_lt_of_le (by decide : 2 < 6) hn6)
    have hn1 : n - 1 < n := Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 6) hn6) (by decide)
    have h := dPlus_Icc_card xstar 2 (n - 1) hn2 hn1
    have heq : Ge = Finset.univ.filter
        (fun v : Fin n => 2 ≤ dPlus n xstar v ∧ dPlus n xstar v ≤ n - 1) := by
      rw [hGe_eq]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h2 => ⟨h2, Nat.le_sub_one_of_lt (dPlus_lt xstar v)⟩, fun h2 => h2.1⟩
    rw [heq, h, Nat.sub_sub]
    have h12 : (1 : ℕ) + 2 = 3 := rfl
    rw [h12]
    exact ((Nat.sub_eq_iff_eq_add (Nat.le_trans (by decide : 2 ≤ 6) hn6)).mpr
      (by rw [Nat.add_assoc, Nat.sub_add_cancel
        (Nat.le_trans (by decide : 3 ≤ 6) hn6)])).symm
  have hGez : (Ge.card : ℤ) = (n : ℤ) - 2 := by
    rw [hGe_card, Int.ofNat_sub (Nat.le_trans (by decide : 2 ≤ 6) hn6)]; norm_num
  have hU0_card : U0'.card = 1 := by rw [hU0_eq, Finset.card_singleton]
  have hL_nn : (0 : ℤ) ≤ (W0'.filter (fun v => dPlus n xstar v < d)).card := Nat.cast_nonneg _
  have hpar_le : (if ((xstar.val : ℤ) + d + off'.val) % 2 = 0 then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> omega
  change ((W0'.filter (fun v => dPlus n xstar v < d)).card : ℤ) + (Ge.card : ℤ) ≤
    (if ((xstar.val : ℤ) + d + off'.val) % 2 = 0 then (1 : ℤ) else 0) + (U0'.card : ℤ) at hLG
  rw [hGez, hU0_card, Nat.cast_one] at hLG
  have hn6z : (6 : ℤ) ≤ n := by exact_mod_cast hn6
  linarith only [hL_nn, hpar_le, hLG, hn6z]

private lemma s'_not_bad_high {n : ℕ} (heven : Even n) {s' : Fin n → ℤ}
    {M : ℤ} {M_nat : ℕ} (hM_eq : (M_nat : ℤ) = M) (hM2 : 2 ≤ M_nat)
    (aX q xstar aP a : Fin n) (hq_d : dPlus n aX q = 1)
    (hx_d : dPlus n aX xstar = M_nat) (haP_d : dPlus n aX aP = M_nat + 1)
    (hs'_aX : s' aX = 2 * M - n) (hs'_q : s' q = M) (hs'_xstar : s' xstar = 0)
    (hs'_aP : s' aP = M - n)
    (hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 → s' p = M - n)
    (hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M)
    (hbnd' : ∀ p : Fin n, M - n ≤ s' p ∧ s' p ≤ M)
    (hj_hi : M_nat + 2 ≤ dPlus n aX a) :
    ¬ BadAt n s' (if M = 2 then ⟨aX.val % 2, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
      have := aX.isLt; omega))⟩
      else ⟨(aX.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) a := by
  intro hbad
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp a.pos⟩
  let off' : Fin 2 := if M = 2 then ⟨aX.val % 2, Nat.mod_lt _ (by omega)⟩
    else ⟨(aX.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
  let W0' := Finset.univ.filter (fun p => pgt 1 s' a p)
  let U0' := Finset.univ.filter (fun p => pgt 1 s' p a)
  obtain ⟨w, hwW, _, _, _, _, _, hLG, _⟩ := badAt_extract off' a hbad
  let d := dPlus n a w
  let L := W0'.filter (fun v => dPlus n a v < d)
  let Ge := (Finset.univ.filter (fun v : Fin n => d ≤ dPlus n a v)).filter (fun v => v ∉ W0')
  let j := dPlus n aX a
  have hj_lt : j < n := dPlus_lt aX a
  have ha_M : s' a = M := hs'_high a hj_hi
  have hU0_zero : U0'.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    dsimp [pgt]; rw [ha_M]; have := (hbnd' p).2; omega
  have haX_ne_a : aX ≠ a := fun h => by rw [h, dPlus_self] at hj_hi; omega
  have ha_aX : dPlus n a aX = n - j := by
    have hsym := dPlus_add_symm haX_ne_a
    change j + dPlus n a aX = n at hsym; omega
  have ha_q : dPlus n a q = n - j + 1 := by
    have h1' := dPlus_add_of_lt (a := aX) (b := a) (p := q)
      (fun h => by rw [h, dPlus_self] at hq_d; omega) (by rw [hq_d]; change 1 < j; omega)
    rw [hq_d, ha_aX] at h1'; exact h1'
  have ha_x : dPlus n a xstar = n - j + M_nat := by
    have h1' := dPlus_add_of_lt (a := aX) (b := a) (p := xstar)
      (fun h => by rw [h, dPlus_self] at hx_d; omega) (by rw [hx_d]; change M_nat < j; omega)
    rw [hx_d, ha_aX] at h1'; exact h1'
  have ha_P : dPlus n a aP = n - j + M_nat + 1 := by
    have h1' := dPlus_add_of_lt (a := aX) (b := a) (p := aP)
      (fun h => by rw [h, dPlus_self] at haP_d; omega)
      (by rw [haP_d]; change M_nat + 1 < j; omega)
    rw [haP_d, ha_aX] at h1'; exact h1'
  have haX_in_W : aX ∈ W0' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [pgt]; rw [ha_M, hs'_aX, ha_aX]; omega
  have haP_in_W : aP ∈ W0' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [pgt]; rw [ha_M, hs'_aP]
    have := dPlus_lt a aP; omega
  have hq_notW : q ∉ W0' := by
    intro hmem
    have hpgt := (Finset.mem_filter.mp hmem).2
    dsimp [pgt] at hpgt; rw [ha_M, hs'_q] at hpgt; omega
  have hx_notW : xstar ∉ W0' := by
    intro hmem
    have hpgt := (Finset.mem_filter.mp hmem).2
    dsimp [pgt] at hpgt; rw [ha_M, hs'_xstar, ha_x] at hpgt; omega
  rw [hU0_zero] at hLG
  change (L.card : ℤ) + (Ge.card : ℤ) ≤
    (if ((a.val : ℤ) + d + off'.val) % 2 = 0 then (1 : ℤ) else 0) + (0 : ℕ) at hLG
  have hLG1 : L.card + Ge.card ≤ 1 := by split_ifs at hLG <;> omega
  have hw_le_P : d ≤ dPlus n a aP := by
    by_contra hlt
    have haX_L : aX ∈ L := Finset.mem_filter.mpr ⟨haX_in_W, by omega⟩
    have haP_L : aP ∈ L := Finset.mem_filter.mpr ⟨haP_in_W, by omega⟩
    have hne : aX ≠ aP := fun h => by
      have := congrArg (dPlus n aX) h; rw [dPlus_self, haP_d] at this; omega
    have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨haX_L, Finset.singleton_subset_iff.mpr haP_L⟩)
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h2
    omega
  by_cases hd_eq_P : d = dPlus n a aP
  · have haX_L : aX ∈ L := Finset.mem_filter.mpr
      ⟨haX_in_W, by rw [hd_eq_P, ha_P, ha_aX]; clear hLG; omega⟩
    have hM_eq2 : M_nat = 2 := by
      by_contra hne
      have hM3 : 3 ≤ M_nat := by clear hLG; omega
      let u : Fin n := ⟨(aX.val + 2) % n, Nat.mod_lt _ aX.pos⟩
      have hu_X : dPlus n aX u = 2 := dPlus_step_add aX 2 (by clear hLG; omega)
      have hu_W : u ∈ W0' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [pgt]; rw [ha_M, hs'_low u (by rw [hu_X]) (by rw [hu_X]; omega)]
        have := dPlus_lt a u; omega⟩
      have hu_a : dPlus n a u = n - j + 2 := by
        have h1' := dPlus_add_of_lt (a := aX) (b := a) (p := u)
          (fun h => by rw [h, dPlus_self] at hu_X; omega) (by rw [hu_X]; change 2 < j; omega)
        rw [hu_X, ha_aX] at h1'; exact h1'
      have hu_L : u ∈ L := Finset.mem_filter.mpr
        ⟨hu_W, by rw [hd_eq_P, ha_P, hu_a]; clear hLG; omega⟩
      have hne_u : aX ≠ u := fun h => by rw [h, dPlus_self] at hu_X; omega
      have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨haX_L, Finset.singleton_subset_iff.mpr hu_L⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne_u]), Finset.card_singleton] at h2
      clear hLG; omega
    have hj_eq4 : j = 4 := by
      by_contra hne
      have hj5 : 5 ≤ j := by clear hLG; omega
      let u : Fin n := prevV a
      have hu_a : dPlus n a u = n - 1 := dPlus_prevV_self (by omega) a
      have hu_X : dPlus n aX u = j - 1 := by
        dsimp [u]; exact dPlus_prevV (by omega) (by change 2 ≤ j; omega)
      have hu_s : s' u = M := hs'_high u (by rw [hu_X, hM_eq2]; omega)
      have hu_notW : u ∉ W0' := by
        intro hmem
        have hpgt := (Finset.mem_filter.mp hmem).2
        dsimp [pgt] at hpgt; rw [ha_M, hu_s] at hpgt
        have := dPlus_lt a u; omega
      have hu_Ge : u ∈ Ge := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          rw [hd_eq_P, hu_a]; have := dPlus_lt a aP; omega⟩, hu_notW⟩
      have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨aX, haX_L⟩
      have hGe1 : 1 ≤ Ge.card := Finset.card_pos.mpr ⟨u, hu_Ge⟩
      clear hLG; omega
    have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨aX, haX_L⟩
    have hpar1 : ((a.val : ℤ) + d + off'.val) % 2 = 0 := by
      by_contra hne
      simp only [hne, ite_false] at hLG
      omega
    have hM2_eq : M = 2 := by clear hpar1 hLG; omega
    have hoff'_val : off'.val = aX.val % 2 := by dsimp [off']; simp [hM2_eq]
    have hmod2 := dPlus_mod2 heven aX a
    change ((aX.val : ℤ) + j) % 2 = (a.val : ℤ) % 2 at hmod2
    have hd_z : (d : ℤ) = n - 1 := by rw [hd_eq_P, ha_P, hM_eq2, hj_eq4]; clear hpar1 hLG; omega
    rcases heven with ⟨k, hk⟩
    rw [hd_z, hoff'_val] at hpar1
    omega
  · have hd_lt_P : d < dPlus n a aP := by clear hLG; omega
    by_cases hd_le_q : d ≤ dPlus n a q
    · have hq_Ge : q ∈ Ge := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_le_q⟩, hq_notW⟩
      have hx_Ge : xstar ∈ Ge := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [ha_q] at hd_le_q; rw [ha_x]; omega⟩, hx_notW⟩
      have hne : q ≠ xstar := fun h => by
        have := congrArg (dPlus n aX) h; rw [hq_d, hx_d] at this; omega
      have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hq_Ge, Finset.singleton_subset_iff.mpr hx_Ge⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at h2
      clear hLG; omega
    · have haX_L : aX ∈ L := Finset.mem_filter.mpr
        ⟨haX_in_W, by rw [ha_q] at hd_le_q; rw [ha_aX]; omega⟩
      have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨aX, haX_L⟩
      by_cases hd_le_x : d ≤ dPlus n a xstar
      · have hx_Ge : xstar ∈ Ge := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_le_x⟩, hx_notW⟩
        have hGe1 : 1 ≤ Ge.card := Finset.card_pos.mpr ⟨xstar, hx_Ge⟩
        clear hLG; omega
      · have hd_gt_x : dPlus n a xstar < d := by clear hLG; omega
        have hW0_all : ∀ p : Fin n, dPlus n a aX ≤ dPlus n a p →
            dPlus n a p < dPlus n a aP → p ∈ W0' →
            p = aX ∨ (2 ≤ dPlus n aX p ∧ dPlus n aX p ≤ M_nat - 1) := by
          intro p hp1 hp2 hpW
          by_cases hpaX : p = aX
          · exact Or.inl hpaX
          · right
            have hpx : p ≠ xstar := fun h => by rw [h] at hpW; exact hx_notW hpW
            have hpq : p ≠ q := fun h => by rw [h] at hpW; exact hq_notW hpW
            have hlt_aX : j < dPlus n aX p ∨ dPlus n aX p < j := by
              have := dPlus_pos_of_ne (fun h => hpaX h.symm)
              by_contra hcon
              have heq : dPlus n aX p = j := by clear hLG; omega
              have hpa : p = a := dPlus_inj_right aX heq
              rw [hpa, dPlus_self] at hp1
              clear hLG; omega
            rcases hlt_aX with hgt | hlt
            · have hsub := dPlus_sub_of_lt (a := aX) (b := a) (p := p) hgt
              have hpgt := (Finset.mem_filter.mp hpW).2
              dsimp [pgt] at hpgt
              have h1'' : M_nat + 2 ≤ dPlus n aX p := by clear hLG; omega
              rw [ha_M, hs'_high p h1''] at hpgt
              clear hLG; omega
            · have h1'' := dPlus_add_of_lt (a := aX) (b := a) (p := p) hpaX hlt
              rw [ha_aX] at h1''
              rw [ha_P] at hp2
              have : dPlus n aX p ≠ 1 :=
                fun h => hpq (dPlus_inj_right aX (h.trans hq_d.symm))
              have : dPlus n aX p ≠ M_nat :=
                fun h => hpx (dPlus_inj_right aX (h.trans hx_d.symm))
              clear hLG; omega
        have hw_or := hW0_all w (by rw [ha_q] at hd_le_q; clear hLG; omega) hd_lt_P hwW
        rcases hw_or with hw_aX | ⟨_, hw2⟩
        · have hd_aX : d = dPlus n a aX := by dsimp [d]; rw [hw_aX]
          rw [hd_aX, ha_aX] at hd_gt_x; rw [ha_x] at hd_gt_x; clear hLG; omega
        · have hwaX : dPlus n aX w < M_nat := by clear hLG; omega
          have h1'' := dPlus_add_of_lt (a := aX) (b := a) (p := w)
            (fun h => by rw [h, dPlus_self] at hwaX; omega) (by clear hLG; omega)
          change d = dPlus n a aX + dPlus n aX w at h1''
          rw [ha_aX] at h1''
          rw [ha_x] at hd_gt_x
          clear hLG; omega

private lemma routableIn_of_diff_eq_n_X_nonempty {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n)
    {π : Equiv.Perm (Fin n)} {s : Fin n → ℤ}
    (hs : ValidState n π 1 s) (M : ℤ)
    (hbnd : ∀ p : Fin n, M - n ≤ s p ∧ s p ≤ M)
    (hX : ∃ x : Fin n, M - n < s x ∧ s x < M) :
    RoutableIn (n - 2) π := by
  by_cases h0 : ∀ a : Fin n, ¬ BadAt n s 0 a
  · exact routableIn_of_not_badAt heven hn6 0 hs h0
  by_cases h1 : ∀ a : Fin n, ¬ BadAt n s 1 a
  · exact routableIn_of_not_badAt heven hn6 1 hs h1
  push Not at h0 h1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨offX, aX, aP, xstar, _, _, hM2, hM_top, haX_s, haP_s, hx_s, hx_d, haP_d,
      haP_next, hlow, hhigh, hparX⟩ := both_fail_XP_structure heven hn6 hs M hbnd hX h0 h1
  let M_nat := M.toNat
  have hM_eq : (M_nat : ℤ) = M := Int.toNat_of_nonneg (by omega)
  have hM_nat2 : 2 ≤ M_nat := by omega
  have hM_nat_top : M_nat ≤ n - 2 := by omega
  let q := nextV aX
  have hq_d : dPlus n aX q = 1 := dPlus_nextV_self (by omega) aX
  have hq_s : s q = M - n := hlow q (by rw [hq_d]) (by rw [hq_d]; change 1 ≤ M_nat - 1; omega)
  have hap_ne_q : aP ≠ q := fun h => by
    have := congrArg (dPlus n aX) h
    rw [haP_d, hq_d] at this
    change M_nat + 1 = 1 at this
    omega
  have hs_diff : s aP - s q = n := by rw [haP_s, hq_s]; ring
  let s' := flipSpin n s aP q
  have hs' : ValidState n π 1 s' := flip_valid hs hap_ne_q hs_diff
  have hs'_aP : s' aP = M - n := by dsimp [s', flipSpin]; simp [haP_s]
  have hs'_q : s' q = M := by
    dsimp [s', flipSpin]
    simp [hap_ne_q.symm, hq_s]
  have hs'_other : ∀ p : Fin n, p ≠ aP → p ≠ q → s' p = s p := by
    intro p h1' h2'
    dsimp [s', flipSpin]
    simp [h1', h2']
  have hs'_aX : s' aX = 2 * M - n := by
    have h1' : aX ≠ aP := fun h => by
      have := congrArg (dPlus n aX) h; rw [dPlus_self, haP_d] at this; omega
    have h2' : aX ≠ q := fun h => by
      have := congrArg (dPlus n aX) h; rw [dPlus_self, hq_d] at this; omega
    rw [hs'_other aX h1' h2', haX_s]
  have hs'_xstar : s' xstar = 0 := by
    have h1' : xstar ≠ aP := fun h => by
      have := congrArg (dPlus n aX) h; rw [hx_d, haP_d] at this; omega
    have h2' : xstar ≠ q := fun h => by
      have := congrArg (dPlus n aX) h; rw [hx_d, hq_d] at this; change M_nat = 1 at this; omega
    rw [hs'_other xstar h1' h2', hx_s]
  have hs'_low : ∀ p : Fin n, 2 ≤ dPlus n aX p → dPlus n aX p ≤ M_nat - 1 →
      s' p = M - n := by
    intro p hp1 hp2
    have h1' : p ≠ aP := fun h => by
      rw [h, haP_d] at hp2; change M_nat + 1 ≤ M_nat - 1 at hp2; omega
    have h2' : p ≠ q := fun h => by rw [h, hq_d] at hp1; omega
    rw [hs'_other p h1' h2']
    exact hlow p (by omega) hp2
  have hs'_high : ∀ p : Fin n, M_nat + 2 ≤ dPlus n aX p → s' p = M := by
    intro p hp
    have h1' : p ≠ aP := fun h => by rw [h, haP_d] at hp; omega
    have h2' : p ≠ q := fun h => by rw [h, hq_d] at hp; change M_nat + 2 ≤ 1 at hp; omega
    rw [hs'_other p h1' h2']
    exact hhigh p (by omega)
  have hbnd' : ∀ p : Fin n, M - n ≤ s' p ∧ s' p ≤ M := by
    intro p
    by_cases h1' : p = aP
    · rw [h1', hs'_aP]; omega
    · by_cases h2' : p = q
      · rw [h2', hs'_q]; omega
      · rw [hs'_other p h1' h2']; exact hbnd p
  let off' : Fin 2 := if M = 2 then ⟨aX.val % 2, Nat.mod_lt _ (by omega)⟩
    else ⟨(aX.val + 1) % 2, Nat.mod_lt _ (by omega)⟩
  refine routableIn_of_not_badAt heven hn6 off' hs' (fun a hbad => ?_)
  by_cases hj0 : dPlus n aX a = 0
  · have ha_eq : a = aX := ((dPlus_eq_zero_iff aX a).mp hj0).symm
    rw [ha_eq] at hbad
    exact s'_not_bad_aX hM_eq hM_nat_top hM_nat2 aX q xstar aP hq_d hx_d haP_d hs'_aX
      hs'_q hs'_xstar hs'_aP hs'_low hs'_high off' hbad
  · by_cases hj1 : dPlus n aX a = 1
    · have ha_eq : a = q := dPlus_inj_right aX (hj1.trans hq_d.symm)
      rw [ha_eq] at hbad
      exact s'_not_bad_q heven hn6 hM_eq hM_nat_top hM_nat2 aX q xstar aP hq_d hx_d haP_d
        hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high hbnd' offX hparX hbad
    · by_cases hmin : s' a = M - n
      · exact badAt_not_min M hbnd' off' a hmin hbad
      · by_cases hjM : dPlus n aX a = M_nat
        · have ha_eq : a = xstar := dPlus_inj_right aX (hjM.trans hx_d.symm)
          rw [ha_eq] at hbad
          exact s'_not_bad_xstar hn6 hM_eq hM_nat_top hM_nat2 aX q xstar aP hq_d hx_d haP_d
            haP_next hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high off' hbad
        · have hj_hi : M_nat + 2 ≤ dPlus n aX a := by
            by_contra hlt
            have hcases : dPlus n aX a = M_nat + 1 ∨
                (2 ≤ dPlus n aX a ∧ dPlus n aX a ≤ M_nat - 1) := by omega
            rcases hcases with hjP | ⟨h1', h2'⟩
            · have haP' : a = aP := dPlus_inj_right aX (hjP.trans haP_d.symm)
              exact hmin (haP' ▸ hs'_aP)
            · exact hmin (hs'_low a h1' h2')
          exact s'_not_bad_high heven hM_eq hM_nat2 aX q xstar aP a hq_d hx_d haP_d
            hs'_aX hs'_q hs'_xstar hs'_aP hs'_low hs'_high hbnd' hj_hi hbad

theorem even_case_proof : Boundless.Problems.Curated.CycleRoutingExtremal.EvenCase := by
  intro n hn6 heven π hnot
  obtain ⟨s, hs⟩ := exists_min_disbursement (by omega : 2 ≤ n) π
  by_cases hlt : ∀ p q : Fin n, s p - s q < n
  · exact absurd (routableIn_of_diff_lt_n heven hn6 hs hlt) hnot
  · push Not at hlt
    rcases hlt with ⟨p0, q0, hge⟩
    have hdiff : s p0 - s q0 = n := le_antisymm (hs.diff_le p0 q0) hge
    let M : ℤ := s p0
    have hp0 : s p0 = M := rfl
    have hq0 : s q0 = M - n := by omega
    have hbnd : ∀ r : Fin n, M - n ≤ s r ∧ s r ≤ M := fun r =>
      ⟨by have := hs.diff_le p0 r; omega, by have := hs.diff_le r q0; omega⟩
    by_cases hX : ∀ r : Fin n, s r = M ∨ s r = M - n
    · rcases routableIn_or_rot_of_X_empty heven hn6 hs p0 q0 M hp0 hq0 hX with hrout | hrot
      · exact absurd hrout hnot
      · exact hrot
    · push Not at hX
      rcases hX with ⟨x, hxm, hxq⟩
      have hxlo : M - n < s x := by have := (hbnd x).1; omega
      have hxhi : s x < M := by have := (hbnd x).2; omega
      exact absurd (routableIn_of_diff_eq_n_X_nonempty heven hn6 hs M hbnd ⟨x, hxlo, hxhi⟩) hnot

end CycleRoutingExtremalEvenProof

theorem BR.solution : Boundless.Problems.Curated.CycleRoutingExtremal.EvenCase :=
  CycleRoutingExtremalEvenProof.even_case_proof

