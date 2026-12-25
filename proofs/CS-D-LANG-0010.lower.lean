import Boundless.Problems.Reserve.SeparatingBinaryWords
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Boundless.Problems.Reserve.SeparatingBinaryWords

namespace CS_D_LANG_0010_Lower

private def lcmIcc (m : ℕ) : ℕ :=
  (Finset.Icc 1 m).lcm id

private theorem dvd_lcmIcc {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    d ∣ lcmIcc m := by
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd1, hdm⟩)

private theorem lcmIcc_pos (m : ℕ) : 0 < lcmIcc m := by
  unfold lcmIcc
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro x hx
  simp only [id_eq]
  have := (Finset.mem_Icc.mp hx).1
  omega

private theorem rad_dvd_primorial {n d : ℕ} (hd : d ≤ n) :
    (∏ p ∈ d.primeFactors, p) ∣ primorial n := by
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    intro h0; subst h0; simp at hp)) (Nat.dvd_of_mem_primeFactors hp)).trans hd

private theorem rad_dvd_self (d : ℕ) : (∏ p ∈ d.primeFactors, p) ∣ d := by
  by_cases hd : d = 0
  · subst hd; simp
  · exact Nat.prod_primeFactors_dvd d

private theorem lcmIcc_dvd_half_mul_primorial (n : ℕ) :
    lcmIcc n ∣ lcmIcc (n / 2) * primorial n := by
  unfold lcmIcc
  rw [Finset.lcm_dvd_iff]
  intro d hd
  simp only [id_eq]
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdn : d ≤ n := (Finset.mem_Icc.mp hd).2
  set r := ∏ p ∈ d.primeFactors, p
  have hr_dvd_d : r ∣ d := rad_dvd_self d
  have hr_dvd_prim : r ∣ primorial n := rad_dvd_primorial hdn
  obtain ⟨q, hq⟩ := hr_dvd_d
  by_cases hq1 : q ≤ 1
  · have hqeq : q = 1 := by
      have : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      omega
    rw [hq, hqeq, mul_one]
    exact dvd_mul_of_dvd_right hr_dvd_prim _
  · have hqpos : 1 ≤ q := by omega
    have hr_ge2 : 2 ≤ r := by
      have hr_pos : 0 < r := by
        by_contra h0
        have : r = 0 := by omega
        rw [this, zero_mul] at hq
        omega
      have hd_gt1 : 1 < d := by nlinarith
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      have hp_dvd_r : p ∣ r := Finset.dvd_prod_of_mem _ hpmem
      exact le_trans hp.two_le (Nat.le_of_dvd hr_pos hp_dvd_r)
    have hq_le : q ≤ n / 2 := by
      have : 2 * q ≤ n := by nlinarith
      omega
    have hq_dvd : q ∣ lcmIcc (n / 2) := dvd_lcmIcc hqpos hq_le
    rw [hq, mul_comm]
    exact mul_dvd_mul hq_dvd hr_dvd_prim

private theorem lcmIcc_le_sixteen_pow : ∀ n : ℕ, lcmIcc n ≤ 16 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      simp [lcmIcc]
    · have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have h1 : lcmIcc n ≤ lcmIcc (n / 2) * primorial n := by
        apply Nat.le_of_dvd
        · exact Nat.mul_pos (lcmIcc_pos _) (primorial_pos _)
        · exact lcmIcc_dvd_half_mul_primorial n
      have h2 : lcmIcc (n / 2) ≤ 16 ^ (n / 2) := ih (n / 2) hhalf_lt
      have h3 : primorial n ≤ 4 ^ n := primorial_le_four_pow n
      have h4 : 16 ^ (n / 2) * 4 ^ n ≤ 16 ^ n := by
        have h16 : (16 : ℕ) = 4 ^ 2 := by norm_num
        rw [h16, ← pow_mul, ← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans h1 (le_trans (Nat.mul_le_mul h2 h3) h4)

private def iterZero {k : ℕ} (A : DFA k) (q : Fin k) : ℕ → Fin k
  | 0 => q
  | t + 1 => A.step (iterZero A q t) false

private theorem foldl_replicate_false {k : ℕ} (A : DFA k) (q : Fin k) (t : ℕ) :
    (List.replicate t false).foldl A.step q = iterZero A q t := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : ∀ (n : ℕ) (p : Fin k), iterZero A (A.step p false) n = iterZero A p (n + 1) := by
      intro n
      induction n with
      | zero => intro p; rfl
      | succ n ihn => intro p; simp [iterZero, ihn]
    rw [ih (A.step q false), hstep]

private theorem iterZero_add_period {k : ℕ} (A : DFA k) (q : Fin k) {r d : ℕ}
    (hper : iterZero A q (r + d) = iterZero A q r) :
    ∀ t : ℕ, r ≤ t → iterZero A q (t + d) = iterZero A q t := by
  intro t ht
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction u with
  | zero => simpa using hper
  | succ u ih =>
    have heq : r + (u + 1) + d = (r + u + d) + 1 := by omega
    have heq2 : r + (u + 1) = (r + u) + 1 := by omega
    rw [heq, heq2]
    simp [iterZero, ih]

private theorem iterZero_add_mul_period {k : ℕ} (A : DFA k) (q : Fin k) {r d : ℕ}
    (hper : iterZero A q (r + d) = iterZero A q r) (a : ℕ) :
    ∀ t : ℕ, r ≤ t → iterZero A q (t + a * d) = iterZero A q t := by
  induction a with
  | zero => intro t _; simp
  | succ a ih =>
    intro t ht
    have heq : t + (a + 1) * d = (t + a * d) + d := by ring
    rw [heq]
    rw [iterZero_add_period A q hper (t + a * d) (by omega)]
    exact ih t ht

private theorem iterZero_add_lcmIcc {k m : ℕ} (A : DFA k) (hkm : k ≤ m) (q : Fin k)
    (t : ℕ) (htm : m ≤ t) :
    iterZero A q (t + lcmIcc m) = iterZero A q t := by
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun idx : Fin (k + 1) => iterZero A q idx.1) hlt
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  set r := i.1
  set d := j.1 - i.1
  have hr_le : r ≤ m := by omega
  have hd1 : 1 ≤ d := by omega
  have hdm : d ≤ m := by omega
  have hper : iterZero A q (r + d) = iterZero A q r := by
    have : r + d = j.1 := by omega
    rw [this]; exact hEq.symm
  obtain ⟨a, ha⟩ := dvd_lcmIcc hd1 hdm
  rw [ha, mul_comm]
  exact iterZero_add_mul_period A q hper a t (le_trans hr_le htm)

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith

private theorem lower_proof : Lower := by
  refine ⟨1 / 8, by norm_num, 100000, ?_⟩
  intro n hn hall
  set s : ℝ := (1 / 8 : ℝ) * Real.log (n : ℝ)
  set m : ℕ := Nat.floor s
  have hnR : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp8 : Real.exp 8 < (n : ℝ) := by
    have he4 : Real.exp 1 ≤ 4 := exp_one_le_four
    have hpow : Real.exp 1 ^ 8 ≤ (4 : ℝ) ^ 8 := by
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he4 8
    have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    linarith [show (4 : ℝ) ^ 8 = 65536 by norm_num]
  have hlog_gt8 : (8 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    exact hexp8
  have hs_gt1 : (1 : ℝ) < s := by
    change (1 : ℝ) < (1 / 8 : ℝ) * Real.log (n : ℝ)
    linarith
  have hm_le_s : (m : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hlog16_lt4 : Real.log 16 < 4 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith
  have hM_le_16 : lcmIcc m ≤ 16 ^ m := lcmIcc_le_sixteen_pow m
  have h16m_le_sqrt : ((16 : ℝ) ^ m) ≤ Real.sqrt (n : ℝ) := by
    have h16pos : (0 : ℝ) < 16 := by norm_num
    have hpow_eq : (16 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 16) := by
      rw [Real.exp_nat_mul, Real.exp_log h16pos]
    have hsqrt_eq : Real.sqrt (n : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hpow_eq, hsqrt_eq]
    apply Real.exp_le_exp.mpr
    have hlog16_pos : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h1 : (m : ℝ) * Real.log 16 ≤ s * Real.log 16 :=
      mul_le_mul_of_nonneg_right hm_le_s hlog16_pos
    have h2 : s * Real.log 16 ≤ s * 4 := by
      apply mul_le_mul_of_nonneg_left (le_of_lt hlog16_lt4) (by linarith)
    have hs4 : s * 4 = (1 / 2 : ℝ) * Real.log (n : ℝ) := by dsimp [s]; ring
    linarith
  have hM_le_sqrt : (lcmIcc m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (lcmIcc m : ℝ) ≤ (16 : ℝ) ^ m := by exact_mod_cast hM_le_16
    exact le_trans this h16m_le_sqrt
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hm_le_n8 : (m : ℝ) ≤ (n : ℝ) / 8 := by
    have : s ≤ (n : ℝ) / 8 := by
      change (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) / 8
      linarith
    linarith
  have hfitR : (2 * m + lcmIcc m + 1 : ℝ) ≤ (n : ℝ) := by linarith
  have hfit : 2 * m + lcmIcc m + 1 ≤ n := by exact_mod_cast hfitR
  set M := lcmIcc m
  have hM_pos : 1 ≤ M := lcmIcc_pos m
  set u : List Bool := List.replicate m false ++ [true] ++ List.replicate (n - 1 - m) false
  set v : List Bool := List.replicate (m + M) false ++ [true] ++ List.replicate (n - 1 - m - M) false
  have hu_len : u.length = n := by
    simp only [u, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hv_len : v.length = n := by
    simp only [v, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have huv_ne : u ≠ v := by
    intro heq
    have hidx : u[m]'(by omega) = v[m]'(by omega) := by simp [heq]
    have hu_m : u[m]'(by omega) = true := by
      simp [u]
    have hv_m : v[m]'(by omega) = false := by
      have h1 : m < (List.replicate (m + M) false ++ [true]).length := by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
      have h2 : m < (List.replicate (m + M) false).length := by simp only [List.length_replicate]; omega
      simp only [v]
      rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_replicate]
    rw [hu_m, hv_m] at hidx
    exact Bool.noConfusion hidx
  obtain ⟨k, hk_le, A, hsep⟩ := hall u v hu_len hv_len huv_ne
  have hkm : k ≤ m := Nat.le_floor hk_le
  have hacc : A.accepts u = A.accepts v := by
    unfold DFA.accepts
    congr 1
    simp only [u, v, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [foldl_replicate_false]
    have hpre : iterZero A A.start (m + M) = iterZero A A.start m :=
      iterZero_add_lcmIcc A hkm A.start m (le_refl m)
    rw [hpre]
    have hsuf_eq : n - 1 - m = (n - 1 - m - M) + M := by omega
    conv_lhs => rw [hsuf_eq]
    exact iterZero_add_lcmIcc A hkm (A.step (iterZero A A.start m) true) (n - 1 - m - M) (by omega)
  exact hsep hacc

end CS_D_LANG_0010_Lower

theorem BR.solution : Boundless.Problems.Reserve.SeparatingBinaryWords.Lower :=
  CS_D_LANG_0010_Lower.lower_proof
