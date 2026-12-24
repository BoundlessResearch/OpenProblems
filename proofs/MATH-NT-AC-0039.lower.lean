import Boundless.Problems.Curated.NoUniqueSumsModP
import Mathlib

open Boundless.Problems.Curated.NoUniqueSumsModP

theorem BR.solution : Boundless.Problems.Curated.NoUniqueSumsModP.Lower := by
  have key : ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)), NoUniqueSum A →
      p ≤ 5 ^ A.card := by
    intro p hp A hA
    have := Fact.mk hp
    by_contra hlt
    rw [not_le] at hlt
    have hp0 : 0 < p := hp.pos
    let f : Fin (5 ^ A.card + 1) → (↥A → Fin 5) := fun i a =>
      ⟨(((i : ℕ) : ZMod p) * a.1).val * 5 / p, by
        rw [Nat.div_lt_iff_lt_mul hp0]
        have := ZMod.val_lt (((i : ℕ) : ZMod p) * a.1)
        nlinarith⟩
    have hcard : Fintype.card (↥A → Fin 5) < Fintype.card (Fin (5 ^ A.card + 1)) := by
      simp
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    set L : ZMod p := ((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p) with hL
    have hL0 : L ≠ 0 := by
      intro h
      apply hij
      have h2 : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := sub_eq_zero.mp h
      have hi : (i : ℕ) < p := by have := i.isLt; omega
      have hj : (j : ℕ) < p := by have := j.isLt; omega
      have := congrArg ZMod.val h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      exact Fin.ext this
    let r : ZMod p → ℤ := fun a =>
      ((((i : ℕ) : ZMod p) * a).val : ℤ) - ((((j : ℕ) : ZMod p) * a).val : ℤ)
    have hr_cast : ∀ a, ((r a : ℤ) : ZMod p) = L * a := by
      intro a
      simp only [r, hL, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_mul]
    have hr_bound : ∀ a ∈ A, 5 * r a < p ∧ -(p : ℤ) < 5 * r a := by
      intro a ha
      have h1 := congrFun hfij ⟨a, ha⟩
      simp only [f, Fin.mk.injEq] at h1
      set u := (((i : ℕ) : ZMod p) * a).val
      set v := (((j : ℕ) : ZMod p) * a).val
      have du := Nat.div_add_mod (u * 5) p
      have dv := Nat.div_add_mod (v * 5) p
      have mu := Nat.mod_lt (u * 5) hp0
      have mv := Nat.mod_lt (v * 5) hp0
      rw [h1] at du
      have e : (r a : ℤ) = (u : ℤ) - v := rfl
      rw [e]
      generalize u * 5 % p = m1 at du mu
      generalize v * 5 % p = m2 at dv mv
      generalize p * (v * 5 / p) = t at du dv
      constructor <;> omega
    obtain ⟨a0, ha0, hmax⟩ := A.exists_max_image r (Finset.card_pos.mp (by have := hA.1; omega))
    obtain ⟨c, hc, d, hd, hcd, hne, -⟩ := hA.2 a0 ha0 a0 ha0
    have hsum : ((r c + r d : ℤ) : ZMod p) = ((2 * r a0 : ℤ) : ZMod p) := by
      push_cast [hr_cast]
      rw [← mul_add, hcd]; ring
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hsum
    have hc' := hmax c hc
    have hd' := hmax d hd
    have ba := hr_bound a0 ha0
    have bc := hr_bound c hc
    have bd := hr_bound d hd
    have hz : 2 * r a0 - (r c + r d) = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hsum
    have ec : r c = r a0 := by linarith
    have ed : r d = r a0 := by linarith
    apply hne
    constructor
    · have := congrArg (fun z : ℤ => (z : ZMod p)) ec
      simp only [hr_cast] at this
      exact mul_left_cancel₀ hL0 this
    · have := congrArg (fun z : ℤ => (z : ZMod p)) ed
      simp only [hr_cast] at this
      exact mul_left_cancel₀ hL0 this
  have h5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e2]; nlinarith
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro p hp _ A hA
  have h := key p hp A hA
  have hle : Real.log p ≤ Real.log ((5 : ℝ) ^ A.card) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  rw [Real.log_pow] at hle
  have hk : (0 : ℝ) ≤ A.card := by positivity
  nlinarith
