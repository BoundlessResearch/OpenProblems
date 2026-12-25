import Boundless.Problems.DP.ContinualCountingGamma2
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace CS_C_PRIV_0105_Whole

open Finset Matrix Polynomial Real Filter Topology
open Boundless.Problems.DP.ContinualCountingGamma2

private noncomputable def f (m : ℕ) : ℝ :=
  (Nat.centralBinom m : ℝ) / 4 ^ m

private lemma f_zero : f 0 = 1 := by
  simp [f, Nat.centralBinom_zero]

private lemma f_pos (m : ℕ) : 0 < f m := by
  dsimp [f]
  exact div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos m)) (by positivity)

private lemma f_nonneg (m : ℕ) : 0 ≤ f m := (f_pos m).le

private lemma f_succ (m : ℕ) : ((m : ℝ) + 1) * f (m + 1) = ((m : ℝ) + 1 / 2) * f m := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ m)
  push_cast at h
  dsimp [f]
  rw [pow_succ]
  field_simp
  linarith [h]

private lemma sum_f_mul_f (m : ℕ) : ∑ j ∈ range (m + 1), f j * f (m - j) = 1 := by
  let P : ℝ[X] := ∑ j ∈ range (m + 1), C (f j) * X ^ j
  have hsum_coeff : ∀ (t : Finset ℕ) (g : ℕ → ℝ[X]) (j : ℕ),
      (∑ b ∈ t, g b).coeff j = ∑ b ∈ t, (g b).coeff j := by
    classical
    intro t g j
    induction t using Finset.induction with
    | empty => simp
    | @insert a t ha ih => rw [sum_insert ha, coeff_add, ih, sum_insert ha]
  have hP_coeff : ∀ j : ℕ, P.coeff j = if j ≤ m then f j else 0 := fun j => by
    dsimp [P]
    rw [hsum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exfalso; exact hmem (mem_range.mpr (Nat.lt_succ_of_le hj))
    · rw [ite_eq_right hj]
      refine sum_eq_zero fun b hb => ?_
      have hb_le : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
      have hne : j ≠ b := fun h => hj (h ▸ hb_le)
      simp [hne]
  have hdiff : (C (1 : ℝ) - X) * (C (2 : ℝ) * derivative P) - P =
      C (-(2 * (m : ℝ) + 1) * f m) * X ^ m := by
    ext j
    have hL : ((C (1 : ℝ) - X) * (C (2 : ℝ) * derivative P) - P).coeff j =
        2 * (derivative P).coeff j - 2 * (X * derivative P).coeff j - P.coeff j := by
      have hid : (C (1 : ℝ) - X) * (C (2 : ℝ) * derivative P) - P =
          C 2 * derivative P - C 2 * (X * derivative P) - P := by
        rw [map_one]; ring
      rw [hid, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul]
    rw [hL, coeff_C_mul_X_pow]
    cases j with
    | zero =>
      simp only [coeff_derivative, Nat.cast_zero, zero_add, mul_one, mul_zero,
        coeff_X_mul_zero, sub_zero]
      rw [hP_coeff 1, hP_coeff 0]
      by_cases hm0 : m = 0
      · subst hm0; simp [f_zero]
      · have h1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have h1f := f_succ 0
        simp only [Nat.cast_zero, zero_add, one_mul] at h1f
        rw [ite_eq_left h1, ite_eq_left (Nat.zero_le m), ite_eq_right (Ne.symm hm0), f_zero]
        linarith [h1f, f_zero]
    | succ r =>
      rw [coeff_derivative, coeff_X_mul, coeff_derivative]
      rw [hP_coeff (r + 2), hP_coeff (r + 1)]
      rcases lt_trichotomy (r + 1) m with hlt | heq | hgt
      · have hle2 : r + 2 ≤ m := by omega
        have hle1 : r + 1 ≤ m := by omega
        have hne : r + 1 ≠ m := by omega
        rw [ite_eq_left hle2, ite_eq_left hle1, ite_eq_right hne]
        have hs := f_succ (r + 1)
        push_cast at hs ⊢
        linarith
      · have hgt2 : ¬ (r + 2 ≤ m) := by omega
        have hle1 : r + 1 ≤ m := by omega
        rw [ite_eq_right hgt2, ite_eq_left hle1, ite_eq_left heq]
        subst m
        push_cast
        ring
      · have hgt2 : ¬ (r + 2 ≤ m) := by omega
        have hgt1 : ¬ (r + 1 ≤ m) := by omega
        have hne : r + 1 ≠ m := by omega
        rw [ite_eq_right hgt2, ite_eq_right hgt1, ite_eq_right hne]
        ring
  let Q : ℝ[X] := P ^ 2
  have hQ_eq : (C (1 : ℝ) - X) * derivative Q - Q =
      X ^ m * (P * C (-(2 * (m : ℝ) + 1) * f m)) := by
    calc
      (C (1 : ℝ) - X) * derivative (P ^ 2) - P ^ 2
          = (C (1 : ℝ) - X) * (C (2 : ℝ) * P * derivative P) - P ^ 2 := by
            rw [derivative_pow P 2]; simp
      _ = P * ((C (1 : ℝ) - X) * (C (2 : ℝ) * derivative P) - P) := by ring
      _ = P * (C (-(2 * (m : ℝ) + 1) * f m) * X ^ m) := by rw [hdiff]
      _ = X ^ m * (P * C (-(2 * (m : ℝ) + 1) * f m)) := by ring
  have hQ_step : ∀ k < m, Q.coeff (k + 1) = Q.coeff k := fun k hk => by
    have hcoeff := congrArg (fun R : ℝ[X] => R.coeff k) hQ_eq
    rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hk)] at hcoeff
    have hL : ((C (1 : ℝ) - X) * derivative Q - Q).coeff k =
        ((k : ℝ) + 1) * (Q.coeff (k + 1) - Q.coeff k) := by
      have hid : (C (1 : ℝ) - X) * derivative Q - Q =
          derivative Q - X * derivative Q - Q := by
        rw [map_one]; ring
      rw [hid, coeff_sub, coeff_sub, coeff_derivative]
      cases k with
      | zero =>
        rw [coeff_X_mul_zero]
        simp
      | succ r =>
        rw [coeff_X_mul, coeff_derivative]
        push_cast; ring
    rw [hL] at hcoeff
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left hk_ne)
  have hQ_const : ∀ k ≤ m, Q.coeff k = Q.coeff 0 := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [hQ_step k (by omega), ih (by omega)]
  have hQ_m : Q.coeff m = Q.coeff 0 := hQ_const m (le_refl m)
  have hQ_0 : Q.coeff 0 = 1 := by
    dsimp [Q]
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_one, sum_singleton]
    dsimp only
    rw [Nat.sub_self, hP_coeff 0, ite_eq_left (Nat.zero_le m), f_zero, mul_one]
  rw [hQ_0] at hQ_m
  have hQ_m_exp : Q.coeff m = ∑ j ∈ range (m + 1), f j * f (m - j) := by
    dsimp [Q]
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    refine sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hmj_le : m - j ≤ m := Nat.sub_le m j
    rw [hP_coeff j, ite_eq_left hj_le, hP_coeff (m - j), ite_eq_left hmj_le]
  rw [← hQ_m_exp, hQ_m]

private lemma Wallis_W_eq_f_sq (m : ℕ) :
    Real.Wallis.W m = 1 / ((2 * (m : ℝ) + 1) * f m ^ 2) := by
  have hfact := congrArg (fun n : ℕ => (n : ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m))
  rw [← Nat.centralBinom_eq_two_mul_choose, show 2 * m - m = m by omega] at hfact
  push_cast at hfact
  have hfm_eq : f m = (Nat.factorial (2 * m) : ℝ) / ((4 : ℝ) ^ m * ((Nat.factorial m : ℝ) ^ 2)) := by
    dsimp [f]
    have hne : ((Nat.factorial m : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    rw [← hfact]
    field_simp [hne]
  rw [Real.Wallis.W_eq_factorial_ratio m, hfm_eq]
  have h4 : ((4 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (4 * m) := by
    calc
      ((4 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
      _ = ((2 : ℝ) ^ 2) ^ (2 * m) := by norm_num
      _ = (2 : ℝ) ^ (4 * m) := by rw [← pow_mul]; ring_nf
  have hne1 : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, mul_pow, h4]
  field_simp [hne1, hne2, hne3]

private lemma f_sq_le_wallis {m : ℕ} (hm : 1 ≤ m) :
    f m ^ 2 ≤ 1 / (π * m) := by
  have hW := Real.Wallis.le_W m
  rw [Wallis_W_eq_f_sq m] at hW
  have hm_pos : (0 : ℝ) < m := by positivity
  have h2 : 0 < ((2 * (m : ℝ) + 1) / (2 * m + 2) * (π / 2)) := by positivity
  have hinv := one_div_le_one_div_of_le h2 hW
  rw [one_div_div] at hinv
  have hle1 : f m ^ 2 ≤ (4 * (m : ℝ) + 4) / (π * (2 * m + 1) ^ 2) := by
    calc
      f m ^ 2 = ((2 * (m : ℝ) + 1) * f m ^ 2) / (2 * m + 1) := by
          field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]
      _ ≤ ((2 * (m : ℝ) + 2) / ((2 * m + 1) * (π / 2))) / (2 * m + 1) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hinv' : (2 * (m : ℝ) + 1) * f m ^ 2 ≤
              1 / ((2 * m + 1) / (2 * m + 2) * (π / 2)) := by simpa using hinv
          refine hinv'.trans_eq ?_
          field_simp [pi_pos.ne', (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
            (by positivity : 2 * (m : ℝ) + 2 ≠ 0)]
      _ = (4 * (m : ℝ) + 4) / (π * (2 * m + 1) ^ 2) := by
          field_simp [pi_pos.ne', (by positivity : 2 * (m : ℝ) + 1 ≠ 0)]; ring
  have hle2 : (4 * (m : ℝ) + 4) / (π * (2 * m + 1) ^ 2) ≤ 1 / (π * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos, hm_pos]
  exact hle1.trans hle2

private lemma sum_Ico_two_le_log (n : ℕ) :
    ∑ k ∈ Ico 2 (n + 2), (1 : ℝ) / k ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, sum_Ico_succ_top (by omega : 2 ≤ n + 2)]
    have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
      have hexp := Real.add_one_le_exp (-1 / ((n + 2 : ℕ) : ℝ))
      have hpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
      have hpos2 : (-1 / ((n + 2 : ℕ) : ℝ)) + 1 = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
        push_cast; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring
      rw [hpos2] at hexp
      have hlog := Real.log_le_log hpos hexp
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity), neg_div] at hlog
      push_cast at hlog ⊢
      linarith
    push_cast at ih hstep ⊢
    have hadd : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [hadd]
    linarith [ih, hstep]

private lemma harmonic_le_log (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Ico 1 T, (1 : ℝ) / k ≤ 1 + Real.log T := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp
  · have hsplit : ∑ k ∈ Ico 1 T, (1 : ℝ) / k = 1 + ∑ k ∈ Ico 2 T, (1 : ℝ) / k := by
      rw [sum_eq_sum_Ico_succ_bot hT2]
      norm_num
    let n := T - 2
    have hn : T = n + 2 := by omega
    have hbound := sum_Ico_two_le_log n
    rw [← hn] at hbound
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log T := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast (by omega : n + 1 ≤ T)
    linarith [hsplit, hbound, hlog_le]

private lemma log_succ_le_harmonic (T : ℕ) (hT : 1 ≤ T) :
    Real.log ((T : ℝ) + 1) ≤ ∑ k ∈ range T, (1 : ℝ) / ((k : ℝ) + 1) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rcases eq_or_lt_of_le hT with h1 | hT2
    · injection h1 with h0
      subst h0
      simp only [Nat.cast_zero, zero_add, range_one, sum_singleton, div_one, Nat.cast_one]
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 + 1) h2
      rw [Real.log_exp] at hlog
      linarith
    · have ih' := ih (by omega)
      rw [sum_range_succ]
      have hstep : Real.log (((T + 1 : ℕ) : ℝ) + 1) - Real.log ((T : ℝ) + 1) ≤
          (1 : ℝ) / ((T : ℝ) + 1) := by
        have hexp := Real.add_one_le_exp (1 / ((T : ℝ) + 1))
        have hpos : 0 < ((T : ℝ) + 2) / ((T : ℝ) + 1) := by positivity
        have hpos2 : (1 / ((T : ℝ) + 1)) + 1 = ((T : ℝ) + 2) / ((T : ℝ) + 1) := by
          field_simp [(by positivity : (T : ℝ) + 1 ≠ 0)]; ring
        rw [hpos2] at hexp
        have hlog := Real.log_le_log hpos hexp
        rw [Real.log_exp, Real.log_div (by positivity) (by positivity)] at hlog
        have hadd : ((T + 1 : ℕ) : ℝ) + 1 = (T : ℝ) + 2 := by push_cast; ring
        rw [hadd]
        linarith
      push_cast at ih' hstep ⊢
      have hadd : (T : ℝ) + 1 + 1 = T + 2 := by ring
      rw [hadd] at hstep ⊢
      linarith [ih', hstep]

private lemma le_maxRowNorm {T k : ℕ} (L : Matrix (Fin T) (Fin k) ℝ) (i : Fin T) :
    Real.sqrt (∑ p : Fin k, L i p ^ 2) ≤ maxRowNorm L := by
  dsimp [maxRowNorm]
  exact le_ciSup (Finite.bddAbove_range (fun i' : Fin T => Real.sqrt (∑ p : Fin k, L i' p ^ 2))) i

private lemma le_maxColNorm {T k : ℕ} (R : Matrix (Fin k) (Fin T) ℝ) (j : Fin T) :
    Real.sqrt (∑ p : Fin k, R p j ^ 2) ≤ maxColNorm R := by
  dsimp [maxColNorm]
  exact le_ciSup (Finite.bddAbove_range (fun j' : Fin T => Real.sqrt (∑ p : Fin k, R p j' ^ 2))) j

private lemma maxRowNorm_nonneg {T k : ℕ} (hT : 1 ≤ T) (L : Matrix (Fin T) (Fin k) ℝ) :
    0 ≤ maxRowNorm L :=
  (Real.sqrt_nonneg _).trans (le_maxRowNorm L ⟨0, hT⟩)

private lemma maxColNorm_nonneg {T k : ℕ} (hT : 1 ≤ T) (R : Matrix (Fin k) (Fin T) ℝ) :
    0 ≤ maxColNorm R :=
  (Real.sqrt_nonneg _).trans (le_maxColNorm R ⟨0, hT⟩)

private lemma factor_exists_and_upper (T : ℕ) (hT : 1 ≤ T) :
    ∃ (L R : Matrix (Fin T) (Fin T) ℝ),
      L * R = prefixMatrix T ∧
      maxRowNorm L * maxColNorm R ≤ Real.log T / π + (1 + 1 / π) := by
  let L : Matrix (Fin T) (Fin T) ℝ := fun i p => if p ≤ i then f (i.1 - p.1) else 0
  let R : Matrix (Fin T) (Fin T) ℝ := fun p j => if j ≤ p then f (p.1 - j.1) else 0
  refine ⟨L, R, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    dsimp [L, R, prefixMatrix]
    by_cases hji : j ≤ i
    · rw [ite_eq_left hji]
      let m := (i : ℕ) - (j : ℕ)
      have hsum_eq : ∑ p : Fin T,
          (if p ≤ i then f (i.1 - p.1) else 0) * (if j ≤ p then f (p.1 - j.1) else 0) =
          ∑ p ∈ range T,
            (if p ≤ i.1 then f (i.1 - p) else 0) * (if j.1 ≤ p then f (p - j.1) else 0) := by
        simp_rw [Fin.le_def]
        exact Fin.sum_univ_eq_sum_range
          (fun p => (if p ≤ i.1 then f (i.1 - p) else 0) * (if j.1 ≤ p then f (p - j.1) else 0))
          T
      rw [hsum_eq]
      have hsub : Icc j.1 i.1 ⊆ range T := fun p hp =>
        mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hp).2 i.isLt)
      have hzero : ∑ p ∈ range T,
          (if p ≤ i.1 then f (i.1 - p) else 0) * (if j.1 ≤ p then f (p - j.1) else 0) =
          ∑ p ∈ Icc j.1 i.1, f (i.1 - p) * f (p - j.1) := by
        rw [← sum_sdiff hsub]
        have hsdiff : ∑ p ∈ range T \ Icc j.1 i.1,
            (if p ≤ i.1 then f (i.1 - p) else 0) * (if j.1 ≤ p then f (p - j.1) else 0) = 0 := by
          refine sum_eq_zero fun p hp => ?_
          rw [Finset.mem_sdiff, mem_Icc] at hp
          by_cases h1 : p ≤ i.1
          · have h2 : ¬ (j.1 ≤ p) := fun hjp => hp.2 ⟨hjp, h1⟩
            simp [h1, h2]
          · simp [h1]
        rw [hsdiff, zero_add]
        refine sum_congr rfl fun p hp => ?_
        have ⟨hjp, hpi⟩ := mem_Icc.mp hp
        simp [hpi, hjp]
      have hIcc_eq : Icc j.1 i.1 = Ico j.1 (i.1 + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hzero, hIcc_eq, sum_Ico_eq_sum_range]
      have hidx : i.1 + 1 - j.1 = m + 1 := by dsimp [m]; omega
      rw [hidx]
      calc
        ∑ d ∈ range (m + 1), f (i.1 - (j.1 + d)) * f (j.1 + d - j.1)
            = ∑ d ∈ range (m + 1), f d * f (m - d) := by
              refine sum_congr rfl fun d _ => ?_
              have h1 : i.1 - (j.1 + d) = m - d := by dsimp [m]; omega
              have h2 : j.1 + d - j.1 = d := by omega
              rw [h1, h2, mul_comm]
        _ = 1 := sum_f_mul_f m
    · rw [ite_eq_right hji]
      refine sum_eq_zero fun p _ => ?_
      by_cases hpi : p ≤ i
      · have hjp : ¬ (j ≤ p) := fun h => hji (h.trans hpi)
        simp [hpi, hjp]
      · simp [hpi]
  · let S : ℝ := ∑ m ∈ range T, f m ^ 2
    have hS_nonneg : 0 ≤ S := sum_nonneg fun m _ => sq_nonneg _
    have hrow : ∀ i : Fin T, Real.sqrt (∑ p : Fin T, L i p ^ 2) ≤ Real.sqrt S := fun i => by
      refine Real.sqrt_le_sqrt ?_
      have hfilt : ∑ p : Fin T, L i p ^ 2 =
          ∑ p ∈ univ.filter (fun p : Fin T => p ≤ i), f (i.1 - p.1) ^ 2 := by
        rw [← sum_filter_add_sum_filter_not univ (fun p : Fin T => p ≤ i)]
        have h0 : ∑ p ∈ univ.filter (fun p : Fin T => ¬ (p ≤ i)), L i p ^ 2 = 0 :=
          sum_eq_zero fun p hp => by simp [L, (mem_filter.mp hp).2]
        rw [h0, add_zero]
        refine sum_congr rfl fun p hp => ?_
        simp [L, (mem_filter.mp hp).2]
      rw [hfilt]
      have hbij : ∑ p ∈ univ.filter (fun p : Fin T => p ≤ i), f (i.1 - p.1) ^ 2 =
          ∑ d ∈ range (i.1 + 1), f d ^ 2 := by
        refine sum_bij (fun p _ => i.1 - p.1) ?_ ?_ ?_ ?_
        · intro p hp
          have hpi : p.1 ≤ i.1 := (mem_filter.mp hp).2
          exact mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 ≤ i.1 := (mem_filter.mp hp₁).2
          have h2 : p₂.1 ≤ i.1 := (mem_filter.mp hp₂).2
          exact Fin.ext (by omega)
        · intro d hd
          have hd_le : d ≤ i.1 := Nat.lt_succ_iff.mp (mem_range.mp hd)
          refine ⟨(⟨i.1 - d, by omega⟩ : Fin T), mem_filter.mpr ⟨mem_univ _, ?_⟩, by dsimp only; omega⟩
          show i.1 - d ≤ i.1; omega
        · intro _ _; rfl
      rw [hbij]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i.1 + 1 ≤ T))
        (fun _ _ _ => sq_nonneg _)
    have hcol : ∀ j : Fin T, Real.sqrt (∑ p : Fin T, R p j ^ 2) ≤ Real.sqrt S := fun j => by
      refine Real.sqrt_le_sqrt ?_
      have hfilt : ∑ p : Fin T, R p j ^ 2 =
          ∑ p ∈ univ.filter (fun p : Fin T => j ≤ p), f (p.1 - j.1) ^ 2 := by
        rw [← sum_filter_add_sum_filter_not univ (fun p : Fin T => j ≤ p)]
        have h0 : ∑ p ∈ univ.filter (fun p : Fin T => ¬ (j ≤ p)), R p j ^ 2 = 0 :=
          sum_eq_zero fun p hp => by simp [R, (mem_filter.mp hp).2]
        rw [h0, add_zero]
        refine sum_congr rfl fun p hp => ?_
        simp [R, (mem_filter.mp hp).2]
      rw [hfilt]
      have hbij : ∑ p ∈ univ.filter (fun p : Fin T => j ≤ p), f (p.1 - j.1) ^ 2 =
          ∑ d ∈ range (T - j.1), f d ^ 2 := by
        refine sum_bij (fun p _ => p.1 - j.1) ?_ ?_ ?_ ?_
        · intro p hp
          have hjp : j.1 ≤ p.1 := (mem_filter.mp hp).2
          exact mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : j.1 ≤ p₁.1 := (mem_filter.mp hp₁).2
          have h2 : j.1 ≤ p₂.1 := (mem_filter.mp hp₂).2
          exact Fin.ext (by omega)
        · intro d hd
          have hd_lt : d < T - j.1 := mem_range.mp hd
          refine ⟨(⟨j.1 + d, by omega⟩ : Fin T), mem_filter.mpr ⟨mem_univ _, ?_⟩, by dsimp only; omega⟩
          show j.1 ≤ j.1 + d; omega
        · intro _ _; rfl
      rw [hbij]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le T j.1))
        (fun _ _ _ => sq_nonneg _)
    have _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have hL_le : maxRowNorm L ≤ Real.sqrt S := ciSup_le hrow
    have hR_le : maxColNorm R ≤ Real.sqrt S := ciSup_le hcol
    have hL_nonneg : 0 ≤ maxRowNorm L := maxRowNorm_nonneg hT L
    have hR_nonneg : 0 ≤ maxColNorm R := maxColNorm_nonneg hT R
    have hprod_le : maxRowNorm L * maxColNorm R ≤ S := by
      calc
        maxRowNorm L * maxColNorm R ≤ Real.sqrt S * Real.sqrt S :=
            mul_le_mul hL_le hR_le hR_nonneg (Real.sqrt_nonneg S)
        _ = S := Real.mul_self_sqrt hS_nonneg
    have hS_bound : S ≤ Real.log T / π + (1 + 1 / π) := by
      have hsplit : S = f 0 ^ 2 + ∑ m ∈ Ico 1 T, f m ^ 2 := by
        dsimp [S]
        have hr_eq : range T = Ico 0 T := by ext x; simp
        rw [hr_eq, sum_eq_sum_Ico_succ_bot hT]
      have hf0 : f 0 ^ 2 = 1 := by rw [f_zero, one_pow]
      have hico : ∑ m ∈ Ico 1 T, f m ^ 2 ≤ (1 / π) * ∑ m ∈ Ico 1 T, (1 : ℝ) / m := by
        rw [mul_sum]
        refine sum_le_sum fun m hm => ?_
        have h1 := f_sq_le_wallis (mem_Ico.mp hm).1
        refine h1.trans_eq ?_
        field_simp [pi_pos.ne']
      have hharm := mul_le_mul_of_nonneg_left (harmonic_le_log T hT) (by positivity : 0 ≤ 1 / π)
      have hring : 1 / π * (1 + Real.log T) = 1 / π + Real.log T / π := by ring
      rw [hsplit, hf0]
      linarith [hico, hharm, hring]
    exact hprod_le.trans hS_bound

private lemma upper_bound (T : ℕ) (hT : 1 ≤ T) :
    gamma2 T ≤ Real.log T / π + (1 + 1 / π) := by
  obtain ⟨L, R, hmul, hnorm⟩ := factor_exists_and_upper T hT
  have hmem : maxRowNorm L * maxColNorm R ∈
      {c | ∃ (k : ℕ) (L' : Matrix (Fin T) (Fin k) ℝ) (R' : Matrix (Fin k) (Fin T) ℝ),
        L' * R' = prefixMatrix T ∧ c = maxRowNorm L' * maxColNorm R'} :=
    ⟨T, L, R, hmul, rfl⟩
  have hbdd : BddBelow
      {c | ∃ (k : ℕ) (L' : Matrix (Fin T) (Fin k) ℝ) (R' : Matrix (Fin k) (Fin T) ℝ),
        L' * R' = prefixMatrix T ∧ c = maxRowNorm L' * maxColNorm R'} := by
    refine ⟨0, ?_⟩
    rintro c ⟨k, L', R', _, rfl⟩
    have _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have h1 : 0 ≤ maxRowNorm L' := maxRowNorm_nonneg hT L'
    have h2 : 0 ≤ maxColNorm R' := maxColNorm_nonneg hT R'
    exact mul_nonneg h1 h2
  exact (csInf_le hbdd hmem).trans hnorm

private lemma zeta_odd_sum_le (N : ℕ) :
    ∑ n ∈ range N, (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2 ≤ π ^ 2 / 8 := by
  let g : ℕ → ℝ := fun k => (1 : ℝ) / (k : ℝ) ^ 2
  have hsplit : ∀ M : ℕ, ∑ k ∈ range (2 * M), g k =
      (∑ n ∈ range M, g (2 * n)) + ∑ n ∈ range M, g (2 * n + 1) := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      ring
  have heven : ∀ n : ℕ, g (2 * n) = (1 / 4 : ℝ) * g n := fun n => by
    dsimp [g]
    by_cases hn : n = 0
    · subst hn; simp
    · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast
      field_simp [hnr]
      ring
  have hs_all : Tendsto (fun M : ℕ => ∑ k ∈ range (2 * M), g k) atTop (𝓝 (π ^ 2 / 6)) := by
    have h2M : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
    exact hasSum_zeta_two.tendsto_sum_nat.comp h2M
  have hs_even : Tendsto (fun M : ℕ => ∑ n ∈ range M, g (2 * n)) atTop (𝓝 (π ^ 2 / 24)) := by
    have hs4 := (hasSum_zeta_two.mul_left (1 / 4 : ℝ)).tendsto_sum_nat
    have heven' : ∀ n : ℕ, (1 / 4 : ℝ) * (1 / (n : ℝ) ^ 2) = g (2 * n) := fun n => (heven n).symm
    simp_rw [heven'] at hs4
    convert hs4 using 2
    ring
  have hs_odd : Tendsto (fun M : ℕ => ∑ n ∈ range M, g (2 * n + 1)) atTop (𝓝 (π ^ 2 / 8)) := by
    have hfun : (fun M : ℕ => ∑ n ∈ range M, g (2 * n + 1)) =
        (fun M : ℕ => (∑ k ∈ range (2 * M), g k) - ∑ n ∈ range M, g (2 * n)) := by
      ext M
      linarith [hsplit M]
    rw [hfun]
    have hlim := hs_all.sub hs_even
    convert hlim using 2
    ring
  have hev : ∀ᶠ M : ℕ in atTop,
      ∑ n ∈ range N, (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2 ≤ ∑ n ∈ range M, g (2 * n + 1) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun M hM => ?_⟩
    have heq : ∑ n ∈ range N, (1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2 = ∑ n ∈ range N, g (2 * n + 1) := by
      refine sum_congr rfl fun n _ => ?_
      dsimp [g]
      push_cast
      rfl
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hM) fun _ _ _ => by dsimp [g]; positivity
  exact ge_of_tendsto hs_odd hev

private lemma half_add_int_ne_zero (r : ℤ) : (r : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : (2 * r + 1 : ℤ) = 0 := by
    have hr : (2 * (r : ℝ) + 1 : ℝ) = 0 := by linarith
    exact_mod_cast hr
  omega

private lemma hilbert_diag_sum_le (s : Finset ℤ) :
    ∑ r ∈ s, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 ≤ π ^ 2 := by
  let g : ℤ → ℝ := fun r => 1 / ((r : ℝ) + 1 / 2) ^ 2
  have hg_nonneg : ∀ r, 0 ≤ g r := fun r => by dsimp [g]; positivity
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  let M : ℕ := (s.sup (fun r => r.natAbs)) + 1
  have hsub : s ⊆ (range M).image Nat.cast ∪ (range M).image (fun n : ℕ => -(n : ℤ) - 1) := by
    intro r hr
    have hle : r.natAbs < M := Nat.lt_succ_of_le (Finset.le_sup hr)
    rcases le_or_gt 0 r with hpos | hneg
    · refine mem_union_left _ (mem_image.mpr ⟨r.natAbs, mem_range.mpr hle, ?_⟩)
      exact Int.natAbs_of_nonneg hpos
    · refine mem_union_right _ (mem_image.mpr ⟨(-r - 1).natAbs, mem_range.mpr ?_, ?_⟩)
      · have : (-r - 1).natAbs < r.natAbs := by omega
        omega
      · omega
  have hdisj : Disjoint ((range M).image (Nat.cast : ℕ → ℤ))
      ((range M).image (fun n : ℕ => -(n : ℤ) - 1)) := by
    rw [disjoint_left]
    intro r hr1 hr2
    rcases mem_image.mp hr1 with ⟨n1, _, rfl⟩
    rcases mem_image.mp hr2 with ⟨n2, _, h⟩
    omega
  have h1 : ∑ r ∈ s, g r ≤
      (∑ n ∈ range M, g (n : ℤ)) + ∑ n ∈ range M, g (-(n : ℤ) - 1) := by
    calc
      ∑ r ∈ s, g r ≤ ∑ r ∈ (range M).image (Nat.cast : ℕ → ℤ) ∪
          (range M).image (fun n : ℕ => -(n : ℤ) - 1), g r :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nonneg _
      _ = (∑ r ∈ (range M).image (Nat.cast : ℕ → ℤ), g r) +
            ∑ r ∈ (range M).image (fun n : ℕ => -(n : ℤ) - 1), g r := sum_union hdisj
      _ = (∑ n ∈ range M, g (n : ℤ)) + ∑ n ∈ range M, g (-(n : ℤ) - 1) := by
          congr 1
          · exact sum_image fun a _ b _ h => Nat.cast_injective h
          · exact sum_image fun a _ b _ h => by omega
  have hg_pos_eq : ∀ n : ℕ, g (n : ℤ) = 4 * ((1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2) := fun n => by
    dsimp [g]
    have h1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have h2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring
  have hg_neg_eq : ∀ n : ℕ, g (-(n : ℤ) - 1) = 4 * ((1 : ℝ) / (2 * (n : ℝ) + 1) ^ 2) := fun n => by
    dsimp [g]
    have h2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (-(n : ℝ) - 1 + 1 / 2) ^ 2 = (2 * (n : ℝ) + 1) ^ 2 / 4 by ring]
    field_simp [h2]
  simp_rw [hg_pos_eq, hg_neg_eq, ← mul_sum] at h1
  have hz := zeta_odd_sum_le M
  linarith [h1, hz]

private lemma hilbert_tail_bound {T M : ℕ} (hM : 2 * T ≤ M) (hMpos : 1 ≤ M) {a : ℕ} (ha : a < T) :
    |∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - a + 1 / 2) -
      ∑ r ∈ Icc (-(M : ℤ)) M, 1 / ((r : ℝ) + 1 / 2)| ≤ 4 * T / M := by
  let hfun : ℤ → ℝ := fun r => 1 / ((r : ℝ) + 1 / 2)
  have hshift : ∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - a + 1 / 2) =
      ∑ r ∈ Icc (-(M : ℤ) - a) (M - a), hfun r := by
    refine sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk ⊢; constructor <;> omega
    · intro k₁ _ k₂ _ heq; omega
    · intro r hr; rw [mem_Icc] at hr; exact ⟨r + a, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; dsimp [hfun]; push_cast; ring_nf
  rw [hshift]
  have hleft : Icc (-(M : ℤ) - a) (M - a) =
      Icc (-(M : ℤ) - a) (-(M : ℤ) - 1) ∪ Icc (-(M : ℤ)) (M - a) := by
    ext r; rw [mem_union, mem_Icc, mem_Icc, mem_Icc]; omega
  have hdisj_l : Disjoint (Icc (-(M : ℤ) - a) (-(M : ℤ) - 1)) (Icc (-(M : ℤ)) (M - a)) := by
    rw [disjoint_left]; intro r h1 h2; rw [mem_Icc] at h1 h2; omega
  have hright : Icc (-(M : ℤ)) M =
      Icc (-(M : ℤ)) (M - a) ∪ Icc (M - a + 1) M := by
    ext r; rw [mem_union, mem_Icc, mem_Icc, mem_Icc]; omega
  have hdisj_r : Disjoint (Icc (-(M : ℤ)) (M - a)) (Icc (M - a + 1) M) := by
    rw [disjoint_left]; intro r h1 h2; rw [mem_Icc] at h1 h2; omega
  have hsub : ((∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r) +
        ∑ r ∈ Icc (-(M : ℤ)) (M - a), hfun r) -
      ((∑ r ∈ Icc (-(M : ℤ)) (M - a), hfun r) + ∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r) =
      (∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r) - ∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r := by
    ring
  change |∑ r ∈ Icc (-(M : ℤ) - a) (M - a), hfun r - ∑ r ∈ Icc (-(M : ℤ)) M, hfun r| ≤ 4 * T / M
  rw [hleft, sum_union hdisj_l, hright, sum_union hdisj_r, hsub]
  have hMpos_r : (0 : ℝ) < M := by positivity
  have hbound_r : ∀ r : ℤ, (r ≤ -(M : ℤ) - 1 ∨ (M - a + 1 : ℤ) ≤ r) → |hfun r| ≤ 2 / (M : ℝ) := by
    intro r hr
    dsimp [hfun]
    rw [abs_div, abs_one, div_le_div_iff₀ (abs_pos.mpr (half_add_int_ne_zero r)) hMpos_r]
    rcases hr with hl | hr'
    · have hrM : (r : ℝ) + 1 / 2 ≤ -((M : ℝ) / 2) := by
        have : (r : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast hl
        linarith
      have habs : (M : ℝ) / 2 ≤ |(r : ℝ) + 1 / 2| := by
        rw [abs_of_neg (by linarith)]; linarith
      nlinarith
    · have hMa : (M : ℝ) / 2 ≤ (r : ℝ) + 1 / 2 := by
        have h1 : (M : ℝ) - a + 1 ≤ r := by exact_mod_cast hr'
        have h2 : (2 : ℝ) * a ≤ M := by exact_mod_cast (by omega : 2 * a ≤ M)
        linarith
      have habs : (M : ℝ) / 2 ≤ |(r : ℝ) + 1 / 2| := by
        rw [abs_of_pos (by linarith)]; linarith
      nlinarith
  have hS1 : |∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r| ≤ a * (2 / (M : ℝ)) := by
    calc
      |∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r|
          ≤ ∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), |hfun r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), (2 / (M : ℝ)) :=
          sum_le_sum fun r hr => hbound_r r (Or.inl (mem_Icc.mp hr).2)
      _ = (Icc (-(M : ℤ) - a) (-(M : ℤ) - 1)).card * (2 / (M : ℝ)) := by simp [nsmul_eq_mul]
      _ = (a : ℝ) * (2 / (M : ℝ)) := by
          rw [Int.card_Icc]; congr 1; exact_mod_cast (by omega : (-(M : ℤ) - 1 + 1 - (-(M : ℤ) - a)).toNat = a)
  have hS2 : |∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r| ≤ a * (2 / (M : ℝ)) := by
    calc
      |∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r|
          ≤ ∑ r ∈ Icc ((M : ℤ) - a + 1) M, |hfun r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Icc ((M : ℤ) - a + 1) M, (2 / (M : ℝ)) :=
          sum_le_sum fun r hr => hbound_r r (Or.inr (mem_Icc.mp hr).1)
      _ = (Icc ((M : ℤ) - a + 1) M).card * (2 / (M : ℝ)) := by simp [nsmul_eq_mul]
      _ = (a : ℝ) * (2 / (M : ℝ)) := by
          rw [Int.card_Icc]; congr 1; exact_mod_cast (by omega : ((M : ℤ) + 1 - ((M : ℤ) - a + 1)).toNat = a)
  have ha_le : (a : ℝ) ≤ T := by exact_mod_cast ha.le
  calc
    |(∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r) - ∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r|
        ≤ |∑ r ∈ Icc (-(M : ℤ) - a) (-(M : ℤ) - 1), hfun r| +
            |∑ r ∈ Icc ((M : ℤ) - a + 1) M, hfun r| := abs_sub _ _
    _ ≤ a * (2 / (M : ℝ)) + a * (2 / (M : ℝ)) := add_le_add hS1 hS2
    _ ≤ T * (2 / (M : ℝ)) + T * (2 / (M : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ha_le (by positivity))
          (mul_le_mul_of_nonneg_right ha_le (by positivity))
    _ = 4 * T / M := by ring

private lemma hilbert_offdiag_sum_le {T M : ℕ} (hM : 2 * T ≤ M) (hMpos : 1 ≤ M)
    {j₁ j₂ : Fin T} (hne : j₁ ≠ j₂) :
    |∑ k ∈ Icc (-(M : ℤ)) M,
      1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2))| ≤ 8 * T / M := by
  have hne_val : (j₁.1 : ℝ) - j₂.1 ≠ 0 := by
    intro h
    apply hne
    exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h))
  have hpf : ∀ k : ℤ,
      1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) =
        (1 / ((j₁.1 : ℝ) - j₂.1)) *
          (1 / ((k : ℝ) - j₁.1 + 1 / 2) - 1 / ((k : ℝ) - j₂.1 + 1 / 2)) := fun k => by
    have h1 : (k : ℝ) - j₁.1 + 1 / 2 ≠ 0 := by
      have : ((k - j₁.1 : ℤ) : ℝ) + 1 / 2 ≠ 0 := half_add_int_ne_zero (k - j₁.1)
      push_cast at this; exact this
    have h2 : (k : ℝ) - j₂.1 + 1 / 2 ≠ 0 := by
      have : ((k - j₂.1 : ℤ) : ℝ) + 1 / 2 ≠ 0 := half_add_int_ne_zero (k - j₂.1)
      push_cast at this; exact this
    have hsub : 1 / ((k : ℝ) - j₁.1 + 1 / 2) - 1 / ((k : ℝ) - j₂.1 + 1 / 2) =
        ((j₁.1 : ℝ) - j₂.1) / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) := by
      rw [div_sub_div _ _ h1 h2]
      congr 1; ring
    rw [hsub]; field_simp [hne_val]
  simp_rw [hpf, ← mul_sum, sum_sub_distrib]
  rw [abs_mul, abs_div, abs_one]
  have hdiff_ge : 1 ≤ |(j₁.1 : ℝ) - j₂.1| := by
    have h1 : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ j₂.1 := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j₂.1 : ℝ) + 1 ≤ j₁.1 := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hinv_le : 1 / |(j₁.1 : ℝ) - j₂.1| ≤ 1 := div_le_one_of_le₀ hdiff_ge (by positivity)
  have ht1 := hilbert_tail_bound hM hMpos j₁.isLt
  have ht2 := hilbert_tail_bound hM hMpos j₂.isLt
  have htri : |∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) -
      ∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2)| ≤ 8 * T / M := by
    let S₀ := ∑ r ∈ Icc (-(M : ℤ)) M, 1 / ((r : ℝ) + 1 / 2)
    have hshift0 : ∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) -
        ∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2) =
        (∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) - S₀) -
          (∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2) - S₀) := by ring
    rw [hshift0]
    calc
      |(∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) - S₀) -
          (∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2) - S₀)|
          ≤ |∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) - S₀| +
            |∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2) - S₀| := abs_sub _ _
      _ ≤ 4 * T / M + 4 * T / M := add_le_add ht1 ht2
      _ = 8 * T / M := by ring
  calc
    (1 / |(j₁.1 : ℝ) - j₂.1|) * |∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₁.1 + 1 / 2) -
        ∑ k ∈ Icc (-(M : ℤ)) M, 1 / ((k : ℝ) - j₂.1 + 1 / 2)|
        ≤ 1 * (8 * T / M) := mul_le_mul hinv_le htri (abs_nonneg _) (by positivity)
    _ = 8 * T / M := one_mul _

private lemma hilbert_op_norm_le {T : ℕ} (v : Fin T → ℝ) :
    ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 ≤
      π ^ 2 * ∑ j : Fin T, v j ^ 2 := by
  let C : ℝ := 8 * T * (∑ j₁ : Fin T, ∑ j₂ : Fin T, |v j₁| * |v j₂|)
  have hM_bound : ∀ M : ℕ, 2 * T + 1 ≤ M →
      ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 ≤
        π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M := fun M hM => by
    have hsub : (univ : Finset (Fin T)).image (fun i : Fin T => (i.1 : ℤ)) ⊆ Icc (-(M : ℤ)) M := by
      intro k hk
      rcases mem_image.mp hk with ⟨i, _, rfl⟩
      rw [mem_Icc]
      constructor <;> omega
    have hcut : ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 ≤
        ∑ k ∈ Icc (-(M : ℤ)) M, (∑ j : Fin T, v j / ((k : ℝ) - j.1 + 1 / 2)) ^ 2 := by
      have hinj : ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 =
          ∑ k ∈ (univ : Finset (Fin T)).image (fun i : Fin T => (i.1 : ℤ)),
            (∑ j : Fin T, v j / ((k : ℝ) - j.1 + 1 / 2)) ^ 2 := by
        symm
        exact sum_image fun a _ b _ h => Fin.ext (by exact_mod_cast h)
      rw [hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hexp : ∑ k ∈ Icc (-(M : ℤ)) M, (∑ j : Fin T, v j / ((k : ℝ) - j.1 + 1 / 2)) ^ 2 =
        ∑ j₁ : Fin T, ∑ j₂ : Fin T, v j₁ * v j₂ *
          ∑ k ∈ Icc (-(M : ℤ)) M,
            1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) := by
      have hterm : ∀ k : ℤ, (∑ j : Fin T, v j / ((k : ℝ) - j.1 + 1 / 2)) ^ 2 =
          ∑ j₁ : Fin T, ∑ j₂ : Fin T, v j₁ * v j₂ *
            (1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2))) := fun k => by
        rw [sq, sum_mul]
        refine sum_congr rfl fun j₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j₂ _ => ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, one_div, mul_inv]
        ring
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun j₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j₂ _ => by rw [mul_sum]
    have hdiag_bound : ∀ j : Fin T,
        ∑ k ∈ Icc (-(M : ℤ)) M,
          1 / (((k : ℝ) - j.1 + 1 / 2) * ((k : ℝ) - j.1 + 1 / 2)) ≤ π ^ 2 := fun j => by
      have hbij : ∑ k ∈ Icc (-(M : ℤ)) M,
          1 / (((k : ℝ) - j.1 + 1 / 2) * ((k : ℝ) - j.1 + 1 / 2)) =
          ∑ r ∈ (Icc (-(M : ℤ)) M).image (fun k : ℤ => k - j.1),
            1 / ((r : ℝ) + 1 / 2) ^ 2 := by
        symm
        refine sum_image (fun a _ b _ h => by omega) |>.trans ?_
        refine sum_congr rfl fun k _ => ?_
        push_cast; ring_nf
      rw [hbij]
      exact hilbert_diag_sum_le _
    have hsum_split : ∑ j₁ : Fin T, ∑ j₂ : Fin T, v j₁ * v j₂ *
        ∑ k ∈ Icc (-(M : ℤ)) M,
          1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) ≤
        π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M := by
      have hterm_le : ∀ j₁ j₂ : Fin T,
          v j₁ * v j₂ * ∑ k ∈ Icc (-(M : ℤ)) M,
            1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) ≤
            (if j₁ = j₂ then π ^ 2 * v j₁ ^ 2 else 0) +
              (|v j₁| * |v j₂|) * (8 * T / M) := fun j₁ j₂ => by
        by_cases heq : j₁ = j₂
        · subst heq
          rw [ite_eq_left rfl]
          have h1 := mul_le_mul_of_nonneg_left (hdiag_bound j₁) (sq_nonneg (v j₁))
          have h2 : 0 ≤ (|v j₁| * |v j₁|) * (8 * (T : ℝ) / M) := by positivity
          linarith [h1, h2, show v j₁ * v j₁ = v j₁ ^ 2 by ring]
        · rw [ite_eq_right heq, zero_add]
          have h1 := hilbert_offdiag_sum_le (by omega : 2 * T ≤ M) (by omega : 1 ≤ M) heq
          calc
            v j₁ * v j₂ * _ ≤ |v j₁ * v j₂ * _| := le_abs_self _
            _ = (|v j₁| * |v j₂|) * |∑ k ∈ Icc (-(M : ℤ)) M,
                  1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2))| := by
                rw [abs_mul, abs_mul]
            _ ≤ (|v j₁| * |v j₂|) * (8 * T / M) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
      calc
        ∑ j₁ : Fin T, ∑ j₂ : Fin T, _
            ≤ ∑ j₁ : Fin T, ∑ j₂ : Fin T, ((if j₁ = j₂ then π ^ 2 * v j₁ ^ 2 else 0) +
                (|v j₁| * |v j₂|) * (8 * T / M)) :=
              sum_le_sum fun j₁ _ => sum_le_sum fun j₂ _ => hterm_le j₁ j₂
        _ = π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M := by
              have hsplit_inner : ∀ j₁ : Fin T,
                  ∑ j₂ : Fin T, ((if j₁ = j₂ then π ^ 2 * v j₁ ^ 2 else 0) +
                    (|v j₁| * |v j₂|) * (8 * T / M)) =
                  (∑ j₂ : Fin T, if j₁ = j₂ then π ^ 2 * v j₁ ^ 2 else 0) +
                    ∑ j₂ : Fin T, (|v j₁| * |v j₂|) * (8 * T / M) := fun j₁ => sum_add_distrib
              have hdiag_s : ∀ j₁ : Fin T,
                  (∑ j₂ : Fin T, if j₁ = j₂ then π ^ 2 * v j₁ ^ 2 else 0) = π ^ 2 * v j₁ ^ 2 :=
                fun j₁ => by simp
              simp_rw [hsplit_inner, sum_add_distrib, hdiag_s, ← mul_sum, ← sum_mul]
              dsimp [C]
              ring
    calc
      ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2
          ≤ ∑ k ∈ Icc (-(M : ℤ)) M, (∑ j : Fin T, v j / ((k : ℝ) - j.1 + 1 / 2)) ^ 2 := hcut
      _ = ∑ j₁ : Fin T, ∑ j₂ : Fin T, v j₁ * v j₂ *
            ∑ k ∈ Icc (-(M : ℤ)) M,
              1 / (((k : ℝ) - j₁.1 + 1 / 2) * ((k : ℝ) - j₂.1 + 1 / 2)) := hexp
      _ ≤ π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M := hsum_split
  have hlim : Tendsto (fun M : ℕ => π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M) atTop
      (𝓝 (π ^ 2 * ∑ j : Fin T, v j ^ 2)) := by
    have h0 := (tendsto_const_nhds (x := π ^ 2 * ∑ j : Fin T, v j ^ 2)).add
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    rwa [add_zero] at h0
  have hev : ∀ᶠ M : ℕ in atTop,
      ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 ≤
        π ^ 2 * (∑ j : Fin T, v j ^ 2) + C / M :=
    Filter.eventually_atTop.mpr ⟨2 * T + 1, hM_bound⟩
  exact ge_of_tendsto hlim hev

private lemma bilinear_hilbert_le {T : ℕ} (u v : Fin T → ℝ) :
    ∑ i : Fin T, ∑ j : Fin T, u i * v j / ((i.1 : ℝ) - j.1 + 1 / 2) ≤
      π * Real.sqrt (∑ i : Fin T, u i ^ 2) * Real.sqrt (∑ j : Fin T, v j ^ 2) := by
  have hrew : ∑ i : Fin T, ∑ j : Fin T, u i * v j / ((i.1 : ℝ) - j.1 + 1 / 2) =
      ∑ i : Fin T, u i * ∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2) := by
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [hrew]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin T)) u
    (fun i => ∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2))
  have hop := hilbert_op_norm_le v
  have hsq_le : (∑ i : Fin T, u i * ∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 ≤
      (π * Real.sqrt (∑ i : Fin T, u i ^ 2) * Real.sqrt (∑ j : Fin T, v j ^ 2)) ^ 2 := by
    calc
      (∑ i : Fin T, u i * ∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2
          ≤ (∑ i : Fin T, u i ^ 2) *
              ∑ i : Fin T, (∑ j : Fin T, v j / ((i.1 : ℝ) - j.1 + 1 / 2)) ^ 2 := hcs
      _ ≤ (∑ i : Fin T, u i ^ 2) * (π ^ 2 * ∑ j : Fin T, v j ^ 2) :=
          mul_le_mul_of_nonneg_left hop (sum_nonneg fun _ _ => sq_nonneg _)
      _ = (π * Real.sqrt (∑ i : Fin T, u i ^ 2) * Real.sqrt (∑ j : Fin T, v j ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
          ring
  have hrhs_nonneg : 0 ≤ π * Real.sqrt (∑ i : Fin T, u i ^ 2) * Real.sqrt (∑ j : Fin T, v j ^ 2) := by
    positivity
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq_le).trans_eq (abs_of_nonneg hrhs_nonneg))

private lemma prefix_hilbert_sum (T : ℕ) :
    ∑ i : Fin T, ∑ j : Fin T,
      prefixMatrix T i j / ((i.1 : ℝ) - j.1 + 1 / 2) =
      ∑ d ∈ range T, ((T : ℝ) - d) / ((d : ℝ) + 1 / 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hpref : ∑ i : Fin T, ∑ j : Fin (T + 1),
        prefixMatrix (T + 1) i.castSucc j / ((i.castSucc.1 : ℝ) - j.1 + 1 / 2) =
        ∑ d ∈ range T, ((T : ℝ) - d) / ((d : ℝ) + 1 / 2) := by
      rw [← ih]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : prefixMatrix (T + 1) i.castSucc (Fin.last T) = 0 := by
        dsimp [prefixMatrix]
        have hnot : ¬ (Fin.last T ≤ i.castSucc) := by
          intro h
          have : T ≤ i.1 := h
          omega
        simp [hnot]
      rw [hlast, zero_div, add_zero]
      refine sum_congr rfl fun j _ => ?_
      simp [prefixMatrix, Fin.castSucc_le_castSucc_iff]
    have hrow : ∑ j : Fin (T + 1),
        prefixMatrix (T + 1) (Fin.last T) j / (((Fin.last T).1 : ℝ) - j.1 + 1 / 2) =
        ∑ d ∈ range (T + 1), (1 : ℝ) / ((d : ℝ) + 1 / 2) := by
      have h1 : ∀ j : Fin (T + 1), prefixMatrix (T + 1) (Fin.last T) j = 1 := fun j => by
        dsimp [prefixMatrix]
        simp [Fin.le_last j]
      simp_rw [h1, Fin.val_last]
      rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (1 : ℝ) / ((T : ℝ) - d + 1 / 2)) (T + 1)]
      rw [← sum_range_reflect (fun d : ℕ => (1 : ℝ) / ((d : ℝ) + 1 / 2)) (T + 1)]
      refine sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hj_cast : ((T + 1 - 1 - j : ℕ) : ℝ) = (T : ℝ) - j := by
        rw [show T + 1 - 1 - j = T - j by omega, Nat.cast_sub hj_le]
      rw [hj_cast]
    rw [hpref, hrow, sum_range_succ (fun d : ℕ => (((T + 1 : ℕ) : ℝ) - d) / ((d : ℝ) + 1 / 2))]
    have hzero_top : (((T + 1 : ℕ) : ℝ) - T) / ((T : ℝ) + 1 / 2) = 1 / ((T : ℝ) + 1 / 2) := by
      push_cast; ring
    have hstep_sum : ∑ d ∈ range T, (((T + 1 : ℕ) : ℝ) - d) / ((d : ℝ) + 1 / 2) =
        (∑ d ∈ range T, ((T : ℝ) - d) / ((d : ℝ) + 1 / 2)) +
          ∑ d ∈ range T, (1 : ℝ) / ((d : ℝ) + 1 / 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [hstep_sum, hzero_top, sum_range_succ (fun d : ℕ => (1 : ℝ) / ((d : ℝ) + 1 / 2))]
    ring

private lemma lower_bound (T : ℕ) (hT : 1 ≤ T) :
    Real.log T / π - 1 / π ≤ gamma2 T := by
  have hne : {c | ∃ (k : ℕ) (L : Matrix (Fin T) (Fin k) ℝ) (R : Matrix (Fin k) (Fin T) ℝ),
      L * R = prefixMatrix T ∧ c = maxRowNorm L * maxColNorm R}.Nonempty := by
    obtain ⟨L, R, hmul, _⟩ := factor_exists_and_upper T hT
    exact ⟨maxRowNorm L * maxColNorm R, T, L, R, hmul, rfl⟩
  refine le_csInf hne ?_
  rintro c ⟨k, L, R, hmul, rfl⟩
  let A := ∑ i : Fin T, ∑ j : Fin T, prefixMatrix T i j / ((i.1 : ℝ) - j.1 + 1 / 2)
  have hA_lower : T * (Real.log T - 1) ≤ A := by
    dsimp [A]
    rw [prefix_hilbert_sum]
    have hterm : ∀ d : ℕ, ((T : ℝ) / ((d : ℝ) + 1) - 1) ≤ ((T : ℝ) - d) / ((d : ℝ) + 1 / 2) := by
      intro d
      have h1 : (0 : ℝ) < (d : ℝ) + 1 / 2 := by positivity
      have h2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [sub_le_iff_le_add]
      have hnum : (T : ℝ) / ((d : ℝ) + 1) ≤ ((T : ℝ) - d) / ((d : ℝ) + 1 / 2) + 1 := by
        have hid : ((T : ℝ) - d) / ((d : ℝ) + 1 / 2) + 1 = ((T : ℝ) + 1 / 2) / ((d : ℝ) + 1 / 2) := by
          field_simp [h1.ne']; ring
        rw [hid, div_le_div_iff₀ h2 h1]
        nlinarith
      exact hnum
    have hsum1 := sum_le_sum fun d (_ : d ∈ range T) => hterm d
    simp_rw [div_eq_mul_one_div (T : ℝ)] at hsum1
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← mul_sum] at hsum1
    have hlog := (Real.log_le_log (by positivity) (by linarith : (T : ℝ) ≤ T + 1)).trans
      (log_succ_le_harmonic T hT)
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T)
    linarith [hsum1, hm]
  have hA_upper : A ≤ π * T * (maxRowNorm L * maxColNorm R) := by
    have hA_eq : A = ∑ p : Fin k, ∑ i : Fin T, ∑ j : Fin T,
        L i p * R p j / ((i.1 : ℝ) - j.1 + 1 / 2) := by
      dsimp [A]
      rw [← hmul]
      simp_rw [Matrix.mul_apply, sum_div]
      calc
        ∑ i : Fin T, ∑ j : Fin T, ∑ p : Fin k, L i p * R p j / ((i.1 : ℝ) - j.1 + 1 / 2)
            = ∑ i : Fin T, ∑ p : Fin k, ∑ j : Fin T, L i p * R p j / ((i.1 : ℝ) - j.1 + 1 / 2) := by
              refine sum_congr rfl fun i _ => sum_comm
        _ = ∑ p : Fin k, ∑ i : Fin T, ∑ j : Fin T, L i p * R p j / ((i.1 : ℝ) - j.1 + 1 / 2) := sum_comm
    have hp_le : ∀ p : Fin k,
        (∑ i : Fin T, ∑ j : Fin T, L i p * R p j / ((i.1 : ℝ) - j.1 + 1 / 2)) ≤
          π * Real.sqrt (∑ i : Fin T, L i p ^ 2) * Real.sqrt (∑ j : Fin T, R p j ^ 2) := fun p =>
      bilinear_hilbert_le (fun i => L i p) (fun j => R p j)
    have hsum_p : A ≤ π * ∑ p : Fin k,
        Real.sqrt (∑ i : Fin T, L i p ^ 2) * Real.sqrt (∑ j : Fin T, R p j ^ 2) := by
      rw [hA_eq, mul_sum]
      refine sum_le_sum fun p _ => (hp_le p).trans_eq (by ring)
    have hcs_p := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k))
      (fun p => Real.sqrt (∑ i : Fin T, L i p ^ 2))
      (fun p => Real.sqrt (∑ j : Fin T, R p j ^ 2))
    simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hcs_p
    have hL_tot : ∑ p : Fin k, ∑ i : Fin T, L i p ^ 2 ≤ T * maxRowNorm L ^ 2 := by
      rw [sum_comm]
      calc
        ∑ i : Fin T, ∑ p : Fin k, L i p ^ 2
            ≤ ∑ _i : Fin T, maxRowNorm L ^ 2 := by
              refine sum_le_sum fun i _ => ?_
              have hle : Real.sqrt (∑ p : Fin k, L i p ^ 2) ≤ maxRowNorm L := le_maxRowNorm L i
              have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
              rwa [Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sq] at hsq
        _ = T * maxRowNorm L ^ 2 := by simp [nsmul_eq_mul]
    have hR_tot : ∑ p : Fin k, ∑ j : Fin T, R p j ^ 2 ≤ T * maxColNorm R ^ 2 := by
      rw [sum_comm]
      calc
        ∑ j : Fin T, ∑ p : Fin k, R p j ^ 2
            ≤ ∑ _j : Fin T, maxColNorm R ^ 2 := by
              refine sum_le_sum fun j _ => ?_
              have hle : Real.sqrt (∑ p : Fin k, R p j ^ 2) ≤ maxColNorm R := le_maxColNorm R j
              have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
              rwa [Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← sq] at hsq
        _ = T * maxColNorm R ^ 2 := by simp [nsmul_eq_mul]
    have _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have hL_nonneg : 0 ≤ maxRowNorm L := maxRowNorm_nonneg hT L
    have hR_nonneg : 0 ≤ maxColNorm R := maxColNorm_nonneg hT R
    have hsq_p : (∑ p : Fin k,
        Real.sqrt (∑ i : Fin T, L i p ^ 2) * Real.sqrt (∑ j : Fin T, R p j ^ 2)) ^ 2 ≤
        (T * (maxRowNorm L * maxColNorm R)) ^ 2 := by
      calc
        (∑ p : Fin k, Real.sqrt (∑ i : Fin T, L i p ^ 2) * Real.sqrt (∑ j : Fin T, R p j ^ 2)) ^ 2
            ≤ (∑ p : Fin k, ∑ i : Fin T, L i p ^ 2) * ∑ p : Fin k, ∑ j : Fin T, R p j ^ 2 := hcs_p
        _ ≤ (T * maxRowNorm L ^ 2) * (T * maxColNorm R ^ 2) :=
            mul_le_mul hL_tot hR_tot (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity)
        _ = (T * (maxRowNorm L * maxColNorm R)) ^ 2 := by ring
    have hp_bound : ∑ p : Fin k,
        Real.sqrt (∑ i : Fin T, L i p ^ 2) * Real.sqrt (∑ j : Fin T, R p j ^ 2) ≤
        T * (maxRowNorm L * maxColNorm R) := by
      have h1 := Real.le_sqrt_of_sq_le hsq_p
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hmul_pi := mul_le_mul_of_nonneg_left hp_bound pi_pos.le
    linarith [hsum_p, hmul_pi]
  have hTpos : (0 : ℝ) < T := by positivity
  rw [div_sub_div_same, div_le_iff₀ pi_pos]
  nlinarith [hA_lower, hA_upper, hTpos, pi_pos]

theorem goal_solution : Goal := by
  refine ⟨1 + 1 / π, fun T hT => ?_⟩
  have hup := upper_bound T hT
  have hlo := lower_bound T hT
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CS_C_PRIV_0105_Whole

theorem BR.solution : Boundless.Problems.DP.ContinualCountingGamma2.Goal :=
  CS_C_PRIV_0105_Whole.goal_solution
