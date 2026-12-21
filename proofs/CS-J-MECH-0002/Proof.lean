import Boundless.Problems.MD.KUnitWorstCase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

namespace Boundless.Problems.MD.KUnitWorstCase

open Finset

private noncomputable def poiTerm (t : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-s) * s ^ t / (t.factorial : ℝ)

private lemma poiTerm_pos {t : ℕ} {s : ℝ} (hs : 0 < s) : 0 < poiTerm t s := by
  unfold poiTerm
  positivity

private lemma mul_poiTerm_eq (t : ℕ) (s : ℝ) :
    s * poiTerm t s = ((t : ℝ) + 1) * poiTerm (t + 1) s := by
  unfold poiTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hfac : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, ht1]

private lemma Ak_zero (s : ℝ) : Ak 0 s = 0 := by
  simp [Ak]

private lemma Ak_succ (k : ℕ) (s : ℝ) :
    Ak (k + 1) s = Ak k s + ∑ t ∈ range (k + 1), poiTerm t s := by
  unfold Ak poiTerm
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hpart : ∑ t ∈ range k, (((k + 1 : ℕ) : ℝ) - t) / (t.factorial : ℝ) * Real.exp (-s) * s ^ t =
      (∑ t ∈ range k, ((k : ℝ) - t) / (t.factorial : ℝ) * Real.exp (-s) * s ^ t) +
      ∑ t ∈ range k, Real.exp (-s) * s ^ t / (t.factorial : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hpart, Nat.cast_add, Nat.cast_one]
  ring

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * -1) s :=
    (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  simpa using h

private lemma hasDerivAt_pow_local (t : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ t) ((t : ℝ) * s ^ (t - 1)) s := by
  induction t with
  | zero =>
    simpa using hasDerivAt_const s (1 : ℝ)
  | succ t ih =>
    have hmul : HasDerivAt (fun x : ℝ => x ^ t * x)
        ((t : ℝ) * s ^ (t - 1) * s + s ^ t * 1) s :=
      ih.mul (hasDerivAt_id s)
    have hfun : (fun x : ℝ => x ^ (t + 1)) = (fun x : ℝ => x ^ t * x) := by
      funext x
      exact pow_succ x t
    rw [hfun]
    cases t with
    | zero =>
      simpa using hmul
    | succ t =>
      have hderiv : ((t + 1 : ℕ) : ℝ) * s ^ t * s + s ^ (t + 1) * 1 =
          ((t + 2 : ℕ) : ℝ) * s ^ (t + 1) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
        ring
      rw [Nat.succ_sub_one, ← hderiv]
      simpa [Nat.succ_sub_one] using hmul

private lemma hasDerivAt_poiTerm_zero (s : ℝ) :
    HasDerivAt (poiTerm 0) (-poiTerm 0 s) s := by
  have hfun : poiTerm 0 = fun x : ℝ => Real.exp (-x) := by
    funext x
    simp [poiTerm]
  rw [hfun]
  simpa [poiTerm] using hasDerivAt_exp_neg s

private lemma hasDerivAt_poiTerm_succ (t : ℕ) (s : ℝ) :
    HasDerivAt (poiTerm (t + 1)) (poiTerm t s - poiTerm (t + 1) s) s := by
  have hmul : HasDerivAt (fun x : ℝ => Real.exp (-x) * x ^ (t + 1))
      ((-Real.exp (-s)) * s ^ (t + 1) + Real.exp (-s) * (((t + 1 : ℕ) : ℝ) * s ^ t)) s := by
    have h0 : HasDerivAt (fun x : ℝ => Real.exp (-x) * x ^ (t + 1))
        ((-Real.exp (-s)) * s ^ (t + 1) + Real.exp (-s) * (((t + 1 : ℕ) : ℝ) * s ^ (t + 1 - 1))) s :=
      (hasDerivAt_exp_neg s).mul (hasDerivAt_pow_local (t + 1) s)
    rwa [Nat.succ_sub_one] at h0
  have hdiv := hmul.div_const ((t + 1).factorial : ℝ)
  have hderiv : ((-Real.exp (-s)) * s ^ (t + 1) + Real.exp (-s) * (((t + 1 : ℕ) : ℝ) * s ^ t)) /
      ((t + 1).factorial : ℝ) = poiTerm t s - poiTerm (t + 1) s := by
    unfold poiTerm
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, ht1]
    ring
  rw [← hderiv]
  exact hdiv

private lemma hasDerivAt_sum_poiTerm (k : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ t ∈ range (k + 1), poiTerm t x) (-poiTerm k s) s := by
  induction k with
  | zero =>
    simpa using hasDerivAt_poiTerm_zero s
  | succ k ih =>
    have hfun : (fun x : ℝ => ∑ t ∈ range (k + 2), poiTerm t x) =
        fun x : ℝ => (∑ t ∈ range (k + 1), poiTerm t x) + poiTerm (k + 1) x := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [hfun]
    have hadd := ih.add (hasDerivAt_poiTerm_succ k s)
    have hsum : -poiTerm k s + (poiTerm k s - poiTerm (k + 1) s) = -poiTerm (k + 1) s := by ring
    rwa [hsum] at hadd

private lemma hasDerivAt_Ak (k : ℕ) (s : ℝ) :
    HasDerivAt (Ak k) (-∑ t ∈ range k, poiTerm t s) s := by
  induction k with
  | zero =>
    have hfun : Ak 0 = fun _ => (0 : ℝ) := by
      funext x
      exact Ak_zero x
    rw [hfun]
    simpa using hasDerivAt_const s (0 : ℝ)
  | succ k ih =>
    have hfun : Ak (k + 1) = fun x : ℝ => Ak k x + ∑ t ∈ range (k + 1), poiTerm t x := by
      funext x
      exact Ak_succ k x
    rw [hfun]
    have hadd := ih.add (hasDerivAt_sum_poiTerm k s)
    have hsum : -∑ t ∈ range k, poiTerm t s + -poiTerm k s =
        -∑ t ∈ range (k + 1), poiTerm t s := by
      rw [Finset.sum_range_succ]
      ring
    rwa [hsum] at hadd

private lemma deriv_Ak_eq (k : ℕ) (s : ℝ) :
    deriv (Ak k) s = -∑ t ∈ range k, poiTerm t s :=
  (hasDerivAt_Ak k s).deriv

private lemma sum_poiTerm_lt_one (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ t ∈ range (k + 1), poiTerm t s < 1 := by
  have hle : ∑ t ∈ range (k + 2), s ^ t / (t.factorial : ℝ) ≤ Real.exp s :=
    Real.sum_le_exp_of_nonneg (le_of_lt hs) (k + 2)
  rw [Finset.sum_range_succ] at hle
  have hpos : 0 < s ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
  have hlt : ∑ t ∈ range (k + 1), s ^ t / (t.factorial : ℝ) < Real.exp s := by linarith
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hmul := mul_lt_mul_of_pos_left hlt hexp_pos
  have hlhs : Real.exp (-s) * ∑ t ∈ range (k + 1), s ^ t / (t.factorial : ℝ) =
      ∑ t ∈ range (k + 1), poiTerm t s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold poiTerm
    ring
  have hrhs : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

private lemma poiTail_pos (k : ℕ) {s : ℝ} (hs : 0 < s) : 0 < poiTail k s := by
  have h := sum_poiTerm_lt_one k hs
  unfold poiTail
  unfold poiTerm at h
  linarith

private lemma Wk_pos {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : 0 < Wk k s := by
  have hAk_le : Ak k s ≤ (k : ℝ) * ∑ t ∈ range k, poiTerm t s := by
    rw [Finset.mul_sum]
    unfold Ak poiTerm
    refine Finset.sum_le_sum fun t _ => ?_
    have hp : 0 ≤ Real.exp (-s) * s ^ t / (t.factorial : ℝ) := by positivity
    have hkt : ((k : ℝ) - t) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hmul := mul_le_mul_of_nonneg_right hkt hp
    have heq : ((k : ℝ) - t) * (Real.exp (-s) * s ^ t / (t.factorial : ℝ)) =
        ((k : ℝ) - t) / (t.factorial : ℝ) * Real.exp (-s) * s ^ t := by ring
    linarith
  have hsum_lt : ∑ t ∈ range k, poiTerm t s < 1 := by
    have h1 := sum_poiTerm_lt_one k hs
    rw [Finset.sum_range_succ] at h1
    have hp := poiTerm_pos (t := k) hs
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAk_lt : Ak k s < (k : ℝ) := by
    calc Ak k s ≤ (k : ℝ) * ∑ t ∈ range k, poiTerm t s := hAk_le
      _ < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hsum_lt hk_pos
      _ = (k : ℝ) := mul_one _
  unfold Wk
  linarith

private lemma Wk_add_s_deriv_Ak (k : ℕ) (s : ℝ) :
    Wk k s + s * (-∑ t ∈ range k, poiTerm t s) = (k : ℝ) * poiTail k s := by
  induction k with
  | zero =>
    simp [Wk, Ak_zero, poiTail]
  | succ k ih =>
    have hWk : Wk (k + 1) s = Wk k s + 1 - ∑ t ∈ range (k + 1), poiTerm t s := by
      unfold Wk
      rw [Ak_succ, Nat.cast_add, Nat.cast_one]
      ring
    have htail : poiTail (k + 1) s = poiTail k s - poiTerm (k + 1) s := by
      unfold poiTail poiTerm
      rw [Finset.sum_range_succ]
      ring
    have hsum : ∑ t ∈ range (k + 1), poiTerm t s = (∑ t ∈ range k, poiTerm t s) + poiTerm k s :=
      Finset.sum_range_succ _ _
    have hpoi : poiTail k s = 1 - ∑ t ∈ range (k + 1), poiTerm t s := rfl
    have hstep := mul_poiTerm_eq k s
    rw [hWk, hsum, htail, Nat.cast_add, Nat.cast_one]
    linarith

/-- Complete proof of `Goal`: exact closed form and `[0, 1]` range of the integrand `φ_k(s)`. -/
theorem goal_true : Goal := by
  intro k hk s hs
  have hW : 0 < Wk k s := Wk_pos hk hs
  have htail : 0 < poiTail k s := poiTail_pos k hs
  have hderiv : deriv (Ak k) s = -∑ t ∈ range k, poiTerm t s := deriv_Ak_eq k s
  have hphi : phi k s = (k : ℝ) * poiTail k s / Wk k s := by
    unfold phi
    rw [hderiv, one_add_div (ne_of_gt hW), Wk_add_s_deriv_Ak]
  refine ⟨hphi, ?_, ?_⟩
  · rw [hphi]
    positivity
  · unfold phi
    rw [hderiv]
    have hsum_nonneg : 0 ≤ ∑ t ∈ range k, poiTerm t s :=
      Finset.sum_nonneg fun t _ => le_of_lt (poiTerm_pos hs)
    have hnum_nonpos : s * -∑ t ∈ range k, poiTerm t s ≤ 0 := by
      have : 0 ≤ s * ∑ t ∈ range k, poiTerm t s := mul_nonneg (le_of_lt hs) hsum_nonneg
      linarith
    have hdiv_nonpos : (s * -∑ t ∈ range k, poiTerm t s) / Wk k s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_nonpos (le_of_lt hW)
    linarith

end Boundless.Problems.MD.KUnitWorstCase

theorem BR.solution : Boundless.Problems.MD.KUnitWorstCase.Goal :=
  Boundless.Problems.MD.KUnitWorstCase.goal_true
