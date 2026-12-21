import Boundless.Problems.FL.PeriodicDelay

namespace Boundless.Problems.FL.PeriodicDelay

open Filter Topology Set

private lemma maxDelay_pair (m : ℕ) : maxDelay [2 * m, 0] = 2 * m := by
  simp [maxDelay]

private lemma delayAt_pair_even (m k : ℕ) (hk : k % 2 = 0) :
    delayAt [2 * m, 0] k = 2 * m := by
  unfold delayAt
  simp [hk]

private lemma delayAt_pair_odd (m k : ℕ) (hk : k % 2 = 1) :
    delayAt [2 * m, 0] k = 0 := by
  unfold delayAt
  simp [hk]

private lemma traj_pair_odd_step (m : ℕ) (γ : ℝ)
    (init : Fin (maxDelay [2 * m, 0] + 1) → ℝ) (j : ℕ) (hj : m ≤ j) :
    traj [2 * m, 0] γ init (2 * j + 1) =
      traj [2 * m, 0] γ init (2 * j) - γ * traj [2 * m, 0] γ init (2 * (j - m)) := by
  rw [traj]
  have hnot : ¬ (2 * j + 1 ≤ maxDelay [2 * m, 0]) := by
    rw [maxDelay_pair]; omega
  simp only [hnot, ↓reduceDIte]
  have hmod : (2 * j + 1 - 1 - maxDelay [2 * m, 0]) % 2 = 0 := by
    rw [maxDelay_pair]; omega
  rw [delayAt_pair_even m _ hmod]
  have h1 : 2 * j + 1 - 1 = 2 * j := by omega
  have h2 : 2 * j - 2 * m = 2 * (j - m) := by omega
  rw [h1, h2]

private lemma traj_pair_even_step (m : ℕ) (γ : ℝ)
    (init : Fin (maxDelay [2 * m, 0] + 1) → ℝ) (j : ℕ) (hj : m ≤ j) :
    traj [2 * m, 0] γ init (2 * (j + 1)) =
      (1 - γ) * traj [2 * m, 0] γ init (2 * j) -
        γ * (1 - γ) * traj [2 * m, 0] γ init (2 * (j - m)) := by
  rw [traj]
  have hnot : ¬ (2 * (j + 1) ≤ maxDelay [2 * m, 0]) := by
    rw [maxDelay_pair]; omega
  simp only [hnot, ↓reduceDIte]
  have hmod : (2 * (j + 1) - 1 - maxDelay [2 * m, 0]) % 2 = 1 := by
    rw [maxDelay_pair]; omega
  rw [delayAt_pair_odd m _ hmod]
  have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  have h2 : 2 * j + 1 - 0 = 2 * j + 1 := by omega
  rw [h1, h2, traj_pair_odd_step m γ init j hj]
  ring

private lemma coeff_sum_eq_abs {γ : ℝ} (hγ0 : 0 < γ) :
    |1 - γ| + |γ * (1 - γ)| = |1 - γ ^ 2| := by
  rw [abs_mul, abs_of_pos hγ0]
  rcases le_or_gt γ 1 with hle | hgt
  · have h1 : 0 ≤ 1 - γ := by linarith
    have h2 : 0 ≤ 1 - γ ^ 2 := by nlinarith
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    ring
  · have h1 : 1 - γ < 0 := by linarith
    have h2 : 1 - γ ^ 2 < 0 := by nlinarith
    rw [abs_of_neg h1, abs_of_neg h2]
    ring

private lemma abs_one_sub_sq_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < Real.sqrt 2) :
    |1 - γ ^ 2| < 1 := by
  have hsq : γ ^ 2 < 2 := by
    have hmul := mul_lt_mul'' hγ2 hγ2 (le_of_lt hγ0) (le_of_lt hγ0)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

private lemma abs_even_le_bound {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < Real.sqrt 2)
    (init : Fin (maxDelay [2 * m, 0] + 1) → ℝ) :
    let a : ℕ → ℝ := fun j => traj [2 * m, 0] γ init (2 * j)
    let B : ℝ := ∑ i ∈ Finset.range (m + 1), |a i|
    ∀ j : ℕ, |a j| ≤ B := by
  intro a B j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hjm : j ≤ m
    · exact Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_range.mpr (by omega))
    · have hj1 : 1 ≤ j := by omega
      have hprev : m ≤ j - 1 := by omega
      have hj_eq : j = (j - 1) + 1 := by omega
      have hstep : a j = (1 - γ) * a (j - 1) - γ * (1 - γ) * a (j - 1 - m) := by
        simpa [a, ← hj_eq] using traj_pair_even_step m γ init (j - 1) hprev
      have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg (a i)
      have hr_lt : |1 - γ ^ 2| < 1 := abs_one_sub_sq_lt_one hγ0 hγ2
      have h1 : |a (j - 1)| ≤ B := ih (j - 1) (by omega)
      have h2 : |a (j - 1 - m)| ≤ B := ih (j - 1 - m) (by omega)
      calc |a j|
          = |(1 - γ) * a (j - 1) - γ * (1 - γ) * a (j - 1 - m)| := by rw [hstep]
        _ ≤ |(1 - γ) * a (j - 1)| + |γ * (1 - γ) * a (j - 1 - m)| := abs_sub _ _
        _ = |1 - γ| * |a (j - 1)| + |γ * (1 - γ)| * |a (j - 1 - m)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |1 - γ| * B + |γ * (1 - γ)| * B := by
            gcongr
        _ = (|1 - γ| + |γ * (1 - γ)|) * B := by ring
        _ = |1 - γ ^ 2| * B := by rw [coeff_sum_eq_abs hγ0]
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right (le_of_lt hr_lt) hB
        _ = B := one_mul B

private lemma abs_even_le_pow {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < Real.sqrt 2)
    (init : Fin (maxDelay [2 * m, 0] + 1) → ℝ) :
    let a : ℕ → ℝ := fun j => traj [2 * m, 0] γ init (2 * j)
    let B : ℝ := ∑ i ∈ Finset.range (m + 1), |a i|
    ∀ k j : ℕ, k * (m + 1) ≤ j → |a j| ≤ |1 - γ ^ 2| ^ k * B := by
  intro a B k
  induction k with
  | zero =>
    intro j _
    simpa using abs_even_le_bound hm hγ0 hγ2 init j
  | succ k ih =>
    intro j hj
    have hj_expand : k * (m + 1) + (m + 1) ≤ j := by nlinarith
    have hprev : m ≤ j - 1 := by omega
    have hj_eq : j = (j - 1) + 1 := by omega
    have hstep : a j = (1 - γ) * a (j - 1) - γ * (1 - γ) * a (j - 1 - m) := by
      simpa [a, ← hj_eq] using traj_pair_even_step m γ init (j - 1) hprev
    have h1 : |a (j - 1)| ≤ |1 - γ ^ 2| ^ k * B := ih (j - 1) (by omega)
    have h2 : |a (j - 1 - m)| ≤ |1 - γ ^ 2| ^ k * B := ih (j - 1 - m) (by omega)
    calc |a j|
        = |(1 - γ) * a (j - 1) - γ * (1 - γ) * a (j - 1 - m)| := by rw [hstep]
      _ ≤ |(1 - γ) * a (j - 1)| + |γ * (1 - γ) * a (j - 1 - m)| := abs_sub _ _
      _ = |1 - γ| * |a (j - 1)| + |γ * (1 - γ)| * |a (j - 1 - m)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |1 - γ| * (|1 - γ ^ 2| ^ k * B) + |γ * (1 - γ)| * (|1 - γ ^ 2| ^ k * B) := by
          gcongr
      _ = (|1 - γ| + |γ * (1 - γ)|) * (|1 - γ ^ 2| ^ k * B) := by ring
      _ = |1 - γ ^ 2| * (|1 - γ ^ 2| ^ k * B) := by rw [coeff_sum_eq_abs hγ0]
      _ = |1 - γ ^ 2| ^ (k + 1) * B := by rw [pow_succ']; ring

private lemma stable_of_lt_sqrt_two {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ2 : γ < Real.sqrt 2) : Stable [2 * m, 0] γ := by
  intro init
  let a : ℕ → ℝ := fun j => traj [2 * m, 0] γ init (2 * j)
  let B : ℝ := ∑ i ∈ Finset.range (m + 1), |a i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg (a i)
  have hr_nonneg : 0 ≤ |1 - γ ^ 2| := abs_nonneg _
  have hr_lt : |1 - γ ^ 2| < 1 := abs_one_sub_sq_lt_one hγ0 hγ2
  have hpow : Tendsto (fun k : ℕ => (1 + γ) * (|1 - γ ^ 2| ^ k * B)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
    simpa using (tendsto_const_nhds (x := 1 + γ)).mul (h0.mul (tendsto_const_nhds (x := B)))
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε
  rcases hpow ε hε with ⟨K, hK⟩
  refine ⟨2 * ((K + 1) * (m + 1)), fun n hn => ?_⟩
  have hKbound : (1 + γ) * (|1 - γ ^ 2| ^ K * B) < ε := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  rw [Real.dist_eq, sub_zero]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hj : K * (m + 1) ≤ j := by nlinarith
    have habs : |traj [2 * m, 0] γ init (2 * j)| ≤ |1 - γ ^ 2| ^ K * B :=
      abs_even_le_pow hm hγ0 hγ2 init K j hj
    have hmul : |1 - γ ^ 2| ^ K * B ≤ (1 + γ) * (|1 - γ ^ 2| ^ K * B) := by
      have hnn : 0 ≤ |1 - γ ^ 2| ^ K * B := by positivity
      nlinarith
    linarith
  · have hjm : m ≤ j := by nlinarith
    have hj1 : K * (m + 1) ≤ j := by nlinarith
    have hj_exp : K * (m + 1) + (m + 1) ≤ j := by nlinarith
    have hj2 : K * (m + 1) ≤ j - m := by omega
    have hodd := traj_pair_odd_step m γ init j hjm
    have ha1 : |a j| ≤ |1 - γ ^ 2| ^ K * B := abs_even_le_pow hm hγ0 hγ2 init K j hj1
    have ha2 : |a (j - m)| ≤ |1 - γ ^ 2| ^ K * B := abs_even_le_pow hm hγ0 hγ2 init K (j - m) hj2
    have htri : |traj [2 * m, 0] γ init (2 * j + 1)| ≤ (1 + γ) * (|1 - γ ^ 2| ^ K * B) := by
      calc |traj [2 * m, 0] γ init (2 * j + 1)|
          = |a j - γ * a (j - m)| := by rw [hodd]
        _ ≤ |a j| + |γ * a (j - m)| := abs_sub _ _
        _ = |a j| + γ * |a (j - m)| := by rw [abs_mul, abs_of_pos hγ0]
        _ ≤ |1 - γ ^ 2| ^ K * B + γ * (|1 - γ ^ 2| ^ K * B) := by gcongr
        _ = (1 + γ) * (|1 - γ ^ 2| ^ K * B) := by ring
    linarith

private lemma not_stable_sqrt_two {m : ℕ} (hm : Odd m) :
    ¬ Stable [2 * m, 0] (Real.sqrt 2) := by
  intro hstab
  have hm1 : 1 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  let init : Fin (maxDelay [2 * m, 0] + 1) → ℝ := fun i => (-1 : ℝ) ^ (i.val / 2)
  have horbit : ∀ j : ℕ, traj [2 * m, 0] (Real.sqrt 2) init (2 * j) = (-1 : ℝ) ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hjm : j ≤ m
      · rw [traj]
        have hle : 2 * j ≤ maxDelay [2 * m, 0] := by rw [maxDelay_pair]; omega
        simp only [hle, ↓reduceDIte]
        simp [init]
      · have hprev : m ≤ j - 1 := by omega
        have hj_eq : j = (j - 1) + 1 := by omega
        have hstep := traj_pair_even_step m (Real.sqrt 2) init (j - 1) hprev
        rw [← hj_eq] at hstep
        rw [hstep, ih (j - 1) (by omega), ih (j - 1 - m) (by omega)]
        have hpow_split : (-1 : ℝ) ^ (j - 1) = (-1 : ℝ) ^ (j - 1 - m) * (-1 : ℝ) ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have hm_pow : (-1 : ℝ) ^ m = -1 := hm.neg_one_pow
        have hneg : (-1 : ℝ) ^ (j - 1 - m) = -((-1 : ℝ) ^ (j - 1)) := by
          rw [hm_pow] at hpow_split
          linarith
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [hneg]
        conv_rhs => rw [hj_eq, pow_succ]
        calc (1 - Real.sqrt 2) * (-1 : ℝ) ^ (j - 1) -
              Real.sqrt 2 * (1 - Real.sqrt 2) * -(-1 : ℝ) ^ (j - 1)
            = (1 - Real.sqrt 2 * Real.sqrt 2) * (-1 : ℝ) ^ (j - 1) := by ring
          _ = (-1 : ℝ) ^ (j - 1) * -1 := by rw [hsq]; ring
  have hlim := hstab init
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hval := hN (2 * N) (by omega)
  rw [horbit N, Real.dist_eq, sub_zero, abs_pow, abs_neg, abs_one, one_pow] at hval
  linarith

/-- Complete proof of `Goal`: for odd `m`, the stability boundary of `[2m, 0]` is exactly `√2`. -/
theorem goal_true : Goal := by
  intro m hm
  have hm1 : 1 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  exact ⟨fun γ hγ0 hγ2 => stable_of_lt_sqrt_two hm1 hγ0 hγ2, not_stable_sqrt_two hm⟩

end Boundless.Problems.FL.PeriodicDelay

theorem BR.solution : Boundless.Problems.FL.PeriodicDelay.Goal :=
  Boundless.Problems.FL.PeriodicDelay.goal_true
