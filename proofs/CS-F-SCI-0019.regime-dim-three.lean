import Boundless.Problems.Curated.GdnCriticalExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace CSFSCII0019Proof

open Matrix

private noncomputable def S0 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 1, 1], ![1, 2 / 5, 1 / 10], ![1 / 10, -1 / 5, -2 / 25]]

private noncomputable def T0 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2 / 27, 20 / 27, 50 / 27], ![-5 / 9, 10 / 9, -50 / 9], ![40 / 27, -50 / 27, 100 / 27]]

private noncomputable def lam0 : Fin 3 → ℝ := ![1, 2 / 5, 1 / 10]

private lemma S0_mul_T0 : S0 * T0 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [S0, T0] <;> norm_num

private lemma T0_mul_S0 : T0 * S0 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [S0, T0] <;> norm_num

private lemma S0_det_unit : IsUnit S0.det :=
  Matrix.isUnit_det_of_left_inverse T0_mul_S0

private lemma S0_inv_eq : S0⁻¹ = T0 :=
  Matrix.inv_eq_right_inv S0_mul_T0

private lemma lam0_nonneg : ∀ i, 0 ≤ lam0 i := by
  intro i
  fin_cases i <;> norm_num [lam0]

private lemma S0_lam0_nonneg : ∀ i j, 0 ≤ (S0 * diagonal lam0 * S0⁻¹) i j := by
  rw [S0_inv_eq]
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [S0, T0, lam0] <;> norm_num

private lemma strictConvexOn_rpow_const {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => b ^ x) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  have hlog : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb1
  have hne : Real.log b * x ≠ Real.log b * y := fun h => hxy (mul_left_cancel₀ hlog h)
  have hexp := strictConvexOn_exp.2 (Set.mem_univ (Real.log b * x))
    (Set.mem_univ (Real.log b * y)) hne hu hv huv
  simp only [Real.rpow_def_of_pos hb0, smul_eq_mul] at hexp ⊢
  have harith :
      Real.log b * (u * x + v * y) = u * (Real.log b * x) + v * (Real.log b * y) := by ring
  rw [harith]
  exact hexp

private lemma pow_entry_neg_of_Ioo {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2) :
    (S0 * diagonal (fun k => lam0 k ^ t) * S0⁻¹) 0 0 < 0 := by
  rw [S0_inv_eq]
  have hentry : (S0 * diagonal (fun k => lam0 k ^ t) * T0) 0 0 =
      (2 / 27 : ℝ) * (1 : ℝ) ^ t + (-5 / 9 : ℝ) * (2 / 5 : ℝ) ^ t +
        (40 / 27 : ℝ) * (1 / 10 : ℝ) ^ t := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_diagonal]
    simp only [S0, T0, lam0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hsc1 : StrictConvexOn ℝ Set.univ (fun x : ℝ => (5 / 2 : ℝ) ^ x) :=
    strictConvexOn_rpow_const (by norm_num) (by norm_num)
  have hsc2 : StrictConvexOn ℝ Set.univ (fun x : ℝ => (1 / 4 : ℝ) ^ x) :=
    strictConvexOn_rpow_const (by norm_num) (by norm_num)
  have hu : 0 < 2 - t := by linarith
  have hv : 0 < t - 1 := by linarith
  have huv : (2 - t) + (t - 1) = 1 := by ring
  have ht_comb : (2 - t) * (1 : ℝ) + (t - 1) * (2 : ℝ) = t := by ring
  have hc1 := hsc1.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num) hu hv huv
  have hc2 := hsc2.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num) hu hv huv
  simp only [smul_eq_mul, ht_comb, Real.rpow_one] at hc1 hc2
  have hp1 : (5 / 2 : ℝ) ^ (2 : ℝ) = 25 / 4 := by norm_num
  have hp2 : (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 := by norm_num
  rw [hp1] at hc1
  rw [hp2] at hc2
  have hg : (5 / 2 : ℝ) ^ t + 20 * (1 / 4 : ℝ) ^ t - 15 / 2 < 0 := by linarith
  have hpos_mul : 0 < (27 / 2 : ℝ) * (5 / 2 : ℝ) ^ t := by positivity
  have h1t : (1 : ℝ) ^ t = 1 := Real.one_rpow t
  have hmul1 : (5 / 2 : ℝ) ^ t * (2 / 5 : ℝ) ^ t = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hmul2 : (5 / 2 : ℝ) ^ t * (1 / 10 : ℝ) ^ t = (1 / 4 : ℝ) ^ t := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hid : (27 / 2 : ℝ) * (5 / 2 : ℝ) ^ t *
      ((S0 * diagonal (fun k => lam0 k ^ t) * T0) 0 0) =
      (5 / 2 : ℝ) ^ t + 20 * (1 / 4 : ℝ) ^ t - 15 / 2 := by
    rw [hentry, h1t]
    calc (27 / 2 : ℝ) * (5 / 2 : ℝ) ^ t *
          ((2 / 27 : ℝ) * 1 + (-5 / 9 : ℝ) * (2 / 5 : ℝ) ^ t + (40 / 27 : ℝ) * (1 / 10 : ℝ) ^ t)
        = (5 / 2 : ℝ) ^ t - (15 / 2 : ℝ) * ((5 / 2 : ℝ) ^ t * (2 / 5 : ℝ) ^ t) +
            20 * ((5 / 2 : ℝ) ^ t * (1 / 10 : ℝ) ^ t) := by ring
      _ = (5 / 2 : ℝ) ^ t + 20 * (1 / 4 : ℝ) ^ t - 15 / 2 := by
          rw [hmul1, hmul2]; ring
  nlinarith

private lemma not_powersNonneg_lt_two (c : ℝ) (hc : c < 2) :
    ¬ Boundless.Problems.Curated.GdnCriticalExponent.PowersNonneg 3 c := by
  intro hpn
  let t : ℝ := max (3 / 2) ((c + 2) / 2)
  have hct : c < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht2 : t < 2 := max_lt (by norm_num) (by linarith)
  have h00 := hpn S0 lam0 S0_det_unit lam0_nonneg S0_lam0_nonneg t hct 0 0
  linarith [pow_entry_neg_of_Ioo ht1 ht2]

private lemma exists_perm_three (f : Fin 3 → ℝ) :
    ∃ k0 k1 k2 : Fin 3,
      (∀ g : Fin 3 → ℝ, ∑ k : Fin 3, g k = g k0 + g k1 + g k2) ∧
      f k2 ≤ f k1 ∧ f k1 ≤ f k0 := by
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact ⟨2, 1, 0, fun g => by simp [Fin.sum_univ_three]; ring, h01, h12⟩
    · rcases le_total (f 0) (f 2) with h02 | h20
      · exact ⟨1, 2, 0, fun g => by simp [Fin.sum_univ_three]; ring, h02, h21⟩
      · exact ⟨1, 0, 2, fun g => by simp [Fin.sum_univ_three]; ring, h20, h01⟩
  · rcases le_total (f 0) (f 2) with h02 | h20
    · exact ⟨2, 0, 1, fun g => by rw [Fin.sum_univ_three]; ring, h10, h02⟩
    · rcases le_total (f 1) (f 2) with h12 | h21
      · exact ⟨0, 2, 1, fun g => by rw [Fin.sum_univ_three]; ring, h12, h20⟩
      · exact ⟨0, 1, 2, fun g => by rw [Fin.sum_univ_three], h21, h10⟩

private lemma limit_coeff_nonneg {α β γ r₁ r₂ : ℝ}
    (hr10 : 0 ≤ r₁) (hr11 : r₁ < 1) (hr20 : 0 ≤ r₂) (hr21 : r₂ < 1)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ α + β * r₁ ^ n + γ * r₂ ^ n) :
    0 ≤ α := by
  by_contra hlt
  push Not at hlt
  set r : ℝ := max r₁ r₂
  have hr0 : 0 ≤ r := le_max_of_le_left hr10
  have hr1 : r < 1 := max_lt hr11 hr21
  have habs_pos : 0 ≤ |β| + |γ| := add_nonneg (abs_nonneg β) (abs_nonneg γ)
  rcases eq_or_lt_of_le habs_pos with hzero | hpos
  · have hβ : β = 0 := abs_eq_zero.mp (by linarith [abs_nonneg β, abs_nonneg γ])
    have hγ : γ = 0 := abs_eq_zero.mp (by linarith [abs_nonneg β, abs_nonneg γ])
    have h1 := hnn 1 (le_refl 1)
    rw [hβ, hγ] at h1
    linarith
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (neg_pos.mpr hlt) hpos) hr1
    have hn1 : 1 ≤ n + 1 := by omega
    have hpow_le : r ^ (n + 1) ≤ r ^ n := by
      calc r ^ (n + 1) = r ^ n * r := pow_succ r n
        _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left hr1.le (pow_nonneg hr0 n)
        _ = r ^ n := mul_one _
    have h1 : |β * r₁ ^ (n + 1) + γ * r₂ ^ (n + 1)| ≤ (|β| + |γ|) * r ^ (n + 1) := by
      calc |β * r₁ ^ (n + 1) + γ * r₂ ^ (n + 1)|
          ≤ |β * r₁ ^ (n + 1)| + |γ * r₂ ^ (n + 1)| := abs_add_le _ _
        _ = |β| * r₁ ^ (n + 1) + |γ| * r₂ ^ (n + 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr10 _),
              abs_of_nonneg (pow_nonneg hr20 _)]
        _ ≤ |β| * r ^ (n + 1) + |γ| * r ^ (n + 1) := by
            refine add_le_add (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr10 (le_max_left _ _) _) (abs_nonneg β)) ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr20 (le_max_right _ _) _) (abs_nonneg γ)
        _ = (|β| + |γ|) * r ^ (n + 1) := by ring
    have h2 : (|β| + |γ|) * r ^ (n + 1) < -α := by
      calc (|β| + |γ|) * r ^ (n + 1) ≤ (|β| + |γ|) * r ^ n :=
            mul_le_mul_of_nonneg_left hpow_le hpos.le
        _ < (|β| + |γ|) * ((-α) / (|β| + |γ|)) := mul_lt_mul_of_pos_left hn hpos
        _ = -α := mul_div_cancel₀ _ hpos.ne'
    have h3 : β * r₁ ^ (n + 1) + γ * r₂ ^ (n + 1) < -α :=
      (abs_lt.mp (lt_of_le_of_lt h1 h2)).2
    linarith [hnn (n + 1) hn1]

private lemma two_term_nonneg {α β r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ α + β * r ^ n) :
    ∀ t : ℝ, 1 ≤ t → 0 ≤ α + β * r ^ t := by
  have hα : 0 ≤ α := @limit_coeff_nonneg α β 0 r 0 hr0 hr1 (le_refl 0) zero_lt_one
    (fun n hn => by simpa using hnn n hn)
  intro t ht
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [Real.zero_rpow (by linarith)]
    simpa using hα
  · by_cases hβ : 0 ≤ β
    · exact add_nonneg hα (mul_nonneg hβ (Real.rpow_nonneg hr0 t))
    · push Not at hβ
      have hrt : r ^ t ≤ r := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le ht
      have h1 : 0 ≤ α + β * r := by simpa using hnn 1 (le_refl 1)
      nlinarith

private lemma scale_three_rpow {A B C r₁ r₂ a s : ℝ} (ha : 0 < a) (hr1 : 0 ≤ r₁) (hr2 : 0 ≤ r₂) :
    (A * (1 / a) ^ s + B * (r₁ / a) ^ s + C * (r₂ / a) ^ s) * a ^ s =
      A * 1 ^ s + B * r₁ ^ s + C * r₂ ^ s := by
  rw [add_mul, add_mul, mul_assoc A, mul_assoc B, mul_assoc C,
    ← Real.mul_rpow (one_div_nonneg.mpr ha.le) ha.le,
    ← Real.mul_rpow (div_nonneg hr1 ha.le) ha.le,
    ← Real.mul_rpow (div_nonneg hr2 ha.le) ha.le,
    one_div_mul_cancel ha.ne', div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne']

private lemma scale_two_rpow {A B C r₁ r₂ s : ℝ} (hr2 : 0 < r₂) (hr1 : 0 ≤ r₁) :
    (A * (1 / r₂) ^ s + B * (r₁ / r₂) ^ s + C) * r₂ ^ s =
      A * 1 ^ s + B * r₁ ^ s + C * r₂ ^ s := by
  rw [add_mul, add_mul, mul_assoc A, mul_assoc B,
    ← Real.mul_rpow (one_div_nonneg.mpr hr2.le) hr2.le,
    ← Real.mul_rpow (div_nonneg hr1 hr2.le) hr2.le,
    one_div_mul_cancel hr2.ne', div_mul_cancel₀ _ hr2.ne']

private lemma hasDerivAt_three_rpow (c1 c2 c3 r1 r2 : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2) (s : ℝ) :
    HasDerivAt (fun x : ℝ => c1 * r1 ^ x + c2 * r2 ^ x + c3)
      (c1 * Real.log r1 * r1 ^ s + c2 * Real.log r2 * r2 ^ s) s := by
  have h1 : HasDerivAt (fun x : ℝ => r1 ^ x) (Real.log r1 * r1 ^ s) s := by
    simpa using (hasDerivAt_id s).const_rpow hr1
  have h2 : HasDerivAt (fun x : ℝ => r2 ^ x) (Real.log r2 * r2 ^ s) s := by
    simpa using (hasDerivAt_id s).const_rpow hr2
  have h3 := ((h1.const_mul c1).add (h2.const_mul c2)).add (hasDerivAt_const s c3)
  convert h3 using 1
  ring

private lemma strictMono_linear_rpow {A B b : ℝ} (hA : 0 < A) (hb : 1 < b) :
    StrictMono (fun s : ℝ => A * b ^ s + B) := by
  intro x y hxy
  have hpow : b ^ x < b ^ y := Real.rpow_lt_rpow_of_exponent_lt hb hxy
  linarith [mul_lt_mul_of_pos_left hpow hA]

private lemma offdiag_nonneg {α β γ r₁ r₂ : ℝ}
    (hr20 : 0 < r₂) (hr21 : r₂ < r₁) (hr11 : r₁ < 1)
    (hα : 0 ≤ α) (hsum : α + β + γ = 0) (h1 : 0 ≤ α + β * r₁ + γ * r₂) :
    ∀ t : ℝ, 1 ≤ t → 0 ≤ α + β * r₁ ^ t + γ * r₂ ^ t := by
  intro t ht
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hγ : γ = -β := by linarith
    rw [hγ, zero_add] at h1 ⊢
    have hβ : 0 ≤ β := by nlinarith
    have hle : r₂ ^ t ≤ r₁ ^ t := Real.rpow_le_rpow hr20.le hr21.le (by linarith)
    nlinarith
  · by_contra hlt
    push Not at hlt
    have hr10 : 0 < r₁ := lt_trans hr20 hr21
    have ht1 : 1 < t := lt_of_le_of_ne ht fun heq => by
      subst heq
      simp only [Real.rpow_one] at hlt
      linarith
    let q1 : ℝ := 1 / r₂
    let q2 : ℝ := r₁ / r₂
    have hq1_gt : 1 < q1 := (one_lt_div hr20).mpr (lt_trans hr21 hr11)
    have hq2_gt : 1 < q2 := (one_lt_div hr20).mpr hr21
    have hq1_pos : 0 < q1 := lt_trans zero_lt_one hq1_gt
    have hq2_pos : 0 < q2 := lt_trans zero_lt_one hq2_gt
    let u : ℝ → ℝ := fun s => α * q1 ^ s + β * q2 ^ s + γ
    have hu_eq : ∀ s : ℝ, u s * r₂ ^ s = α * 1 ^ s + β * r₁ ^ s + γ * r₂ ^ s := fun s =>
      scale_two_rpow hr20 hr10.le
    have hu0 : u 0 = 0 := by dsimp only [u]; simpa using hsum
    have hu1 : 0 ≤ u 1 := by
      have h : u 1 * r₂ = α + β * r₁ + γ * r₂ := by simpa using hu_eq 1
      exact (mul_nonneg_iff_of_pos_right hr20).mp (by linarith)
    have hut : u t < 0 := by
      have h := hu_eq t
      rw [Real.one_rpow, mul_one] at h
      have hneg : u t * r₂ ^ t < 0 := by linarith
      by_contra hge
      push Not at hge
      exact absurd (mul_nonneg hge (Real.rpow_nonneg hr20.le t)) (not_le.mpr hneg)
    have hderiv : ∀ s : ℝ, HasDerivAt u
        (q2 ^ s * (α * Real.log q1 * (1 / r₁) ^ s + β * Real.log q2)) s := by
      intro s
      have hd := hasDerivAt_three_rpow α β γ q1 q2 hq1_pos hq2_pos s
      convert hd using 1
      have hq : q2 ^ s * (1 / r₁) ^ s = q1 ^ s := by
        rw [← Real.mul_rpow hq2_pos.le (one_div_nonneg.mpr hr10.le)]
        congr 1; dsimp only [q1, q2]; field_simp [hr10.ne', hr20.ne']
      linear_combination (α * Real.log q1) * hq
    obtain ⟨s1, hs1, hds1⟩ := exists_hasDerivAt_eq_slope u _ zero_lt_one
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    obtain ⟨s2, hs2, hds2⟩ := exists_hasDerivAt_eq_slope u _ ht1
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    let w : ℝ → ℝ := fun s => α * Real.log q1 * (1 / r₁) ^ s + β * Real.log q2
    have hw_mono : StrictMono w := strictMono_linear_rpow (mul_pos hα_pos (Real.log_pos hq1_gt))
      ((one_lt_div hr10).mpr hr11)
    have hs1_nonneg : 0 ≤ w s1 := by
      have hq2p : 0 < q2 ^ s1 := Real.rpow_pos_of_pos hq2_pos s1
      have hslo : 0 ≤ (u 1 - u 0) / (1 - 0) := by rw [hu0]; linarith
      exact (mul_nonneg_iff_of_pos_left hq2p).mp (hds1 ▸ hslo)
    have hs2_neg : w s2 < 0 := by
      have hq2p : 0 < q2 ^ s2 := Real.rpow_pos_of_pos hq2_pos s2
      have hslo : (u t - u 1) / (t - 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      by_contra hge
      push Not at hge
      exact absurd (mul_nonneg hq2p.le hge) (not_le.mpr (hds2 ▸ hslo))
    have hlt_w : w s1 < w s2 := hw_mono (lt_trans hs1.2 hs2.1)
    linarith

private lemma phi_pos {r₁ r₂ t : ℝ} (hr20 : 0 < r₂) (hr21 : r₂ < r₁) (hr11 : r₁ < 1)
    (ht : 1 < t) :
    0 < (r₁ - r₂) - (1 - r₂) * r₁ ^ t + (1 - r₁) * r₂ ^ t := by
  have hr10 : 0 < r₁ := lt_trans hr20 hr21
  let q1 : ℝ := 1 / r₂
  let q2 : ℝ := r₁ / r₂
  have hq1_gt : 1 < q1 := (one_lt_div hr20).mpr (lt_trans hr21 hr11)
  have hq2_gt : 1 < q2 := (one_lt_div hr20).mpr hr21
  have hq1_pos : 0 < q1 := lt_trans zero_lt_one hq1_gt
  have hq2_pos : 0 < q2 := lt_trans zero_lt_one hq2_gt
  let u : ℝ → ℝ := fun s => (r₁ - r₂) * q1 ^ s + (-(1 - r₂)) * q2 ^ s + (1 - r₁)
  have hu_eq : ∀ s : ℝ, u s * r₂ ^ s =
      (r₁ - r₂) * 1 ^ s + (-(1 - r₂)) * r₁ ^ s + (1 - r₁) * r₂ ^ s := fun s =>
    scale_two_rpow hr20 hr10.le
  have hu0 : u 0 = 0 := by dsimp only [u]; simp
  have hu1 : u 1 = 0 := by
    dsimp only [u, q1, q2]; simp only [Real.rpow_one]; field_simp [hr20.ne']; ring
  have hderiv : ∀ s : ℝ, HasDerivAt u
      (q2 ^ s * ((r₁ - r₂) * Real.log q1 * (1 / r₁) ^ s + (-(1 - r₂)) * Real.log q2)) s := by
    intro s
    have hd := hasDerivAt_three_rpow (r₁ - r₂) (-(1 - r₂)) (1 - r₁) q1 q2 hq1_pos hq2_pos s
    convert hd using 1
    have hq : q2 ^ s * (1 / r₁) ^ s = q1 ^ s := by
      rw [← Real.mul_rpow hq2_pos.le (one_div_nonneg.mpr hr10.le)]
      congr 1; dsimp only [q1, q2]; field_simp [hr10.ne', hr20.ne']
    linear_combination ((r₁ - r₂) * Real.log q1) * hq
  obtain ⟨s0, hs0, hds0⟩ := exists_hasDerivAt_eq_slope u _ zero_lt_one
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  obtain ⟨s1, hs1, hds1⟩ := exists_hasDerivAt_eq_slope u _ ht
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  let w : ℝ → ℝ := fun s => (r₁ - r₂) * Real.log q1 * (1 / r₁) ^ s + (-(1 - r₂)) * Real.log q2
  have hw_mono : StrictMono w := strictMono_linear_rpow
    (mul_pos (sub_pos.mpr hr21) (Real.log_pos hq1_gt)) ((one_lt_div hr10).mpr hr11)
  have hw0 : w s0 = 0 := by
    have hq2p : 0 < q2 ^ s0 := Real.rpow_pos_of_pos hq2_pos s0
    rw [hu0, hu1, sub_zero, zero_div] at hds0
    exact (mul_eq_zero.mp hds0).resolve_left hq2p.ne'
  have hw1 : 0 < w s1 := hw0 ▸ hw_mono (lt_trans hs0.2 hs1.1)
  have hderiv_pos : 0 < q2 ^ s1 * w s1 := mul_pos (Real.rpow_pos_of_pos hq2_pos s1) hw1
  have hut_pos : 0 < u t := by
    have h := hds1
    rw [hu1, sub_zero] at h
    have ht0 : 0 < t - 1 := by linarith
    have : 0 < u t / (t - 1) := h ▸ hderiv_pos
    exact (div_pos_iff_of_pos_right ht0).mp this
  have hfin := hu_eq t
  rw [Real.one_rpow, mul_one] at hfin
  have hpos_prod := mul_pos hut_pos (Real.rpow_pos_of_pos hr20 t)
  linarith

private lemma diag_zero_a_pos {α β γ r₁ r₂ t : ℝ}
    (hr20 : 0 < r₂) (hr21 : r₂ < r₁) (hr11 : r₁ < 1) (hα : 0 < α)
    (h1 : α + β * r₁ + γ * r₂ = 0)
    (h2 : α + β * r₁ ^ 2 + γ * r₂ ^ 2 = 0) (ht : 2 < t) :
    0 < α + β * r₁ ^ t + γ * r₂ ^ t := by
  by_contra hle
  push Not at hle
  have hr10 : 0 < r₁ := lt_trans hr20 hr21
  let q1 : ℝ := 1 / r₂
  let q2 : ℝ := r₁ / r₂
  have hq1_gt : 1 < q1 := (one_lt_div hr20).mpr (lt_trans hr21 hr11)
  have hq2_gt : 1 < q2 := (one_lt_div hr20).mpr hr21
  have hq1_pos : 0 < q1 := lt_trans zero_lt_one hq1_gt
  have hq2_pos : 0 < q2 := lt_trans zero_lt_one hq2_gt
  let u : ℝ → ℝ := fun s => α * q1 ^ s + β * q2 ^ s + γ
  have hu_eq : ∀ s : ℝ, u s * r₂ ^ s = α * 1 ^ s + β * r₁ ^ s + γ * r₂ ^ s := fun s =>
    scale_two_rpow hr20 hr10.le
  have hu1 : u 1 = 0 := by
    have h : u 1 * r₂ = α + β * r₁ + γ * r₂ := by simpa using hu_eq 1
    rw [h1] at h
    exact (mul_eq_zero.mp h).resolve_right hr20.ne'
  have hu2 : u 2 = 0 := by
    have h := hu_eq 2
    have h12 : (1 : ℝ) ^ (2 : ℝ) = 1 := Real.one_rpow 2
    have hr12 : r₁ ^ (2 : ℝ) = r₁ ^ 2 := Real.rpow_two r₁
    have hr22 : r₂ ^ (2 : ℝ) = r₂ ^ 2 := Real.rpow_two r₂
    rw [h12, mul_one, hr12, hr22, h2] at h
    exact (mul_eq_zero.mp h).resolve_right (sq_pos_of_pos hr20).ne'
  have hut : u t ≤ 0 := by
    have h := hu_eq t
    rw [Real.one_rpow, mul_one] at h
    have hr2t : 0 < r₂ ^ t := Real.rpow_pos_of_pos hr20 t
    have hnp : u t * r₂ ^ t ≤ 0 := by linarith
    by_contra hgt
    push Not at hgt
    linarith [mul_pos hgt hr2t]
  have hderiv : ∀ s : ℝ, HasDerivAt u
      (q2 ^ s * (α * Real.log q1 * (1 / r₁) ^ s + β * Real.log q2)) s := by
    intro s
    have hd := hasDerivAt_three_rpow α β γ q1 q2 hq1_pos hq2_pos s
    convert hd using 1
    have hq : q2 ^ s * (1 / r₁) ^ s = q1 ^ s := by
      rw [← Real.mul_rpow hq2_pos.le (one_div_nonneg.mpr hr10.le)]
      congr 1; dsimp only [q1, q2]; field_simp [hr10.ne', hr20.ne']
    linear_combination (α * Real.log q1) * hq
  obtain ⟨s1, hs1, hds1⟩ := exists_hasDerivAt_eq_slope u _ (by norm_num : (1 : ℝ) < 2)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  obtain ⟨s2, hs2, hds2⟩ := exists_hasDerivAt_eq_slope u _ ht
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  let w : ℝ → ℝ := fun s => α * Real.log q1 * (1 / r₁) ^ s + β * Real.log q2
  have hw_mono : StrictMono w := strictMono_linear_rpow
    (mul_pos hα (Real.log_pos hq1_gt)) ((one_lt_div hr10).mpr hr11)
  have hw1 : w s1 = 0 := by
    have hq2p : 0 < q2 ^ s1 := Real.rpow_pos_of_pos hq2_pos s1
    rw [hu1, hu2, sub_zero, zero_div] at hds1
    exact (mul_eq_zero.mp hds1).resolve_left hq2p.ne'
  have hw2 : w s2 ≤ 0 := by
    have hq2p : 0 < q2 ^ s2 := Real.rpow_pos_of_pos hq2_pos s2
    have hslo : (u t - u 2) / (t - 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)
    have hle_prod : q2 ^ s2 * w s2 ≤ 0 := hds2 ▸ hslo
    by_contra hgt
    push Not at hgt
    linarith [mul_pos hq2p hgt]
  have hlt_w : w s1 < w s2 := hw_mono (lt_trans hs1.2 hs2.1)
  linarith

private lemma diag_pos_a_lt_r2 {α β γ r₁ r₂ a t : ℝ}
    (ha0 : 0 < a) (ha2 : a < r₂) (hr21 : r₂ < r₁) (hr11 : r₁ < 1) (hα : 0 < α)
    (h0 : α + β + γ = 1) (h1 : α + β * r₁ + γ * r₂ = a)
    (h2 : α + β * r₁ ^ 2 + γ * r₂ ^ 2 = a ^ 2) (ht : 2 < t) :
    0 < α + β * r₁ ^ t + γ * r₂ ^ t := by
  by_contra hle
  push Not at hle
  have hr20 : 0 < r₂ := lt_trans ha0 ha2
  have hr10 : 0 < r₁ := lt_trans hr20 hr21
  let p1 : ℝ := 1 / a
  let p2 : ℝ := r₁ / a
  let p3 : ℝ := r₂ / a
  have hp1_gt : 1 < p1 := (one_lt_div ha0).mpr (lt_trans (lt_trans ha2 hr21) hr11)
  have hp2_gt : 1 < p2 := (one_lt_div ha0).mpr (lt_trans ha2 hr21)
  have hp3_gt : 1 < p3 := (one_lt_div ha0).mpr ha2
  have hp1_pos : 0 < p1 := lt_trans zero_lt_one hp1_gt
  have hp2_pos : 0 < p2 := lt_trans zero_lt_one hp2_gt
  have hp3_pos : 0 < p3 := lt_trans zero_lt_one hp3_gt
  let q1 : ℝ := 1 / r₂
  let q2 : ℝ := r₁ / r₂
  have hq1_gt : 1 < q1 := (one_lt_div hr20).mpr (lt_trans hr21 hr11)
  have hq2_gt : 1 < q2 := (one_lt_div hr20).mpr hr21
  have hq1_pos : 0 < q1 := lt_trans zero_lt_one hq1_gt
  have hq2_pos : 0 < q2 := lt_trans zero_lt_one hq2_gt
  let u : ℝ → ℝ := fun s => α * p1 ^ s + β * p2 ^ s + γ * p3 ^ s - 1
  have hu_eq : ∀ s : ℝ, u s * a ^ s = α * 1 ^ s + β * r₁ ^ s + γ * r₂ ^ s - a ^ s := fun s => by
    dsimp only [u]
    rw [sub_mul, one_mul, scale_three_rpow ha0 hr10.le hr20.le]
  have hu0 : u 0 = 0 := by dsimp only [u]; simp; linarith
  have hu1 : u 1 = 0 := by
    have h := hu_eq 1
    simp only [Real.rpow_one] at h
    rw [mul_one, h1, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right ha0.ne'
  have hu2 : u 2 = 0 := by
    have h := hu_eq 2
    rw [Real.one_rpow, mul_one, Real.rpow_two, Real.rpow_two, Real.rpow_two, h2, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sq_pos_of_pos ha0).ne'
  have hut : u t < 0 := by
    have h := hu_eq t
    rw [Real.one_rpow, mul_one] at h
    have hat : 0 < a ^ t := Real.rpow_pos_of_pos ha0 t
    have hneg : u t * a ^ t < 0 := by linarith
    by_contra hge
    push Not at hge
    exact absurd (mul_nonneg hge hat.le) (not_le.mpr hneg)
  let z : ℝ → ℝ := fun s =>
    α * Real.log p1 * q1 ^ s + β * Real.log p2 * q2 ^ s + γ * Real.log p3
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (p3 ^ s * z s) s := by
    intro s
    have h_1 : HasDerivAt (fun x : ℝ => p1 ^ x) (Real.log p1 * p1 ^ s) s := by
      simpa using (hasDerivAt_id s).const_rpow hp1_pos
    have h_2 : HasDerivAt (fun x : ℝ => p2 ^ x) (Real.log p2 * p2 ^ s) s := by
      simpa using (hasDerivAt_id s).const_rpow hp2_pos
    have h_3 : HasDerivAt (fun x : ℝ => p3 ^ x) (Real.log p3 * p3 ^ s) s := by
      simpa using (hasDerivAt_id s).const_rpow hp3_pos
    have hd := (((h_1.const_mul α).add (h_2.const_mul β)).add (h_3.const_mul γ)).sub
      (hasDerivAt_const s (1 : ℝ))
    convert hd using 1
    have hq1_mul : p3 ^ s * q1 ^ s = p1 ^ s := by
      rw [← Real.mul_rpow hp3_pos.le hq1_pos.le]
      congr 1; dsimp only [p1, p3, q1]; field_simp [ha0.ne', hr20.ne']
    have hq2_mul : p3 ^ s * q2 ^ s = p2 ^ s := by
      rw [← Real.mul_rpow hp3_pos.le hq2_pos.le]
      congr 1; dsimp only [p2, p3, q2]; field_simp [ha0.ne', hr20.ne']
    dsimp only [z]
    calc p3 ^ s * (α * Real.log p1 * q1 ^ s + β * Real.log p2 * q2 ^ s + γ * Real.log p3)
        = α * Real.log p1 * (p3 ^ s * q1 ^ s) + β * Real.log p2 * (p3 ^ s * q2 ^ s) +
            γ * Real.log p3 * p3 ^ s := by ring
      _ = α * (Real.log p1 * p1 ^ s) + β * (Real.log p2 * p2 ^ s) +
            γ * (Real.log p3 * p3 ^ s) - 0 := by rw [hq1_mul, hq2_mul]; ring
  let w : ℝ → ℝ := fun s =>
    α * Real.log p1 * Real.log q1 * (1 / r₁) ^ s + β * Real.log p2 * Real.log q2
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (q2 ^ s * w s) s := by
    intro s
    have hd := hasDerivAt_three_rpow (α * Real.log p1) (β * Real.log p2) (γ * Real.log p3)
      q1 q2 hq1_pos hq2_pos s
    convert hd using 1
    have hq : q2 ^ s * (1 / r₁) ^ s = q1 ^ s := by
      rw [← Real.mul_rpow hq2_pos.le (one_div_nonneg.mpr hr10.le)]
      congr 1; dsimp only [q1, q2]; field_simp [hr10.ne', hr20.ne']
    dsimp only [w]
    linear_combination (α * Real.log p1 * Real.log q1) * hq
  have hw_mono : StrictMono w := strictMono_linear_rpow
    (mul_pos (mul_pos hα (Real.log_pos hp1_gt)) (Real.log_pos hq1_gt))
    ((one_lt_div hr10).mpr hr11)
  obtain ⟨s1, hs1, hds1⟩ := exists_hasDerivAt_eq_slope u _ zero_lt_one
    (fun x _ => (hu_deriv x).continuousAt.continuousWithinAt) (fun x _ => hu_deriv x)
  obtain ⟨s2, hs2, hds2⟩ := exists_hasDerivAt_eq_slope u _ (by norm_num : (1 : ℝ) < 2)
    (fun x _ => (hu_deriv x).continuousAt.continuousWithinAt) (fun x _ => hu_deriv x)
  obtain ⟨s3, hs3, hds3⟩ := exists_hasDerivAt_eq_slope u _ ht
    (fun x _ => (hu_deriv x).continuousAt.continuousWithinAt) (fun x _ => hu_deriv x)
  have hz1 : z s1 = 0 := by
    rw [hu0, hu1, sub_zero, zero_div] at hds1
    exact (mul_eq_zero.mp hds1).resolve_left (Real.rpow_pos_of_pos hp3_pos s1).ne'
  have hz2 : z s2 = 0 := by
    rw [hu1, hu2, sub_zero, zero_div] at hds2
    exact (mul_eq_zero.mp hds2).resolve_left (Real.rpow_pos_of_pos hp3_pos s2).ne'
  have hz3 : z s3 < 0 := by
    have hslo : (u t - u 2) / (t - 2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hp3p : 0 < p3 ^ s3 := Real.rpow_pos_of_pos hp3_pos s3
    have hneg : p3 ^ s3 * z s3 < 0 := hds3 ▸ hslo
    by_contra hge
    push Not at hge
    exact absurd (mul_nonneg hp3p.le hge) (not_le.mpr hneg)
  have hs12 : s1 < s2 := lt_trans hs1.2 hs2.1
  have hs23 : s2 < s3 := lt_trans hs2.2 hs3.1
  obtain ⟨q₁, hq1, hdq1⟩ := exists_hasDerivAt_eq_slope z _ hs12
    (fun x _ => (hz_deriv x).continuousAt.continuousWithinAt) (fun x _ => hz_deriv x)
  obtain ⟨q₂, hq2, hdq2⟩ := exists_hasDerivAt_eq_slope z _ hs23
    (fun x _ => (hz_deriv x).continuousAt.continuousWithinAt) (fun x _ => hz_deriv x)
  have hw1 : w q₁ = 0 := by
    rw [hz1, hz2, sub_zero, zero_div] at hdq1
    exact (mul_eq_zero.mp hdq1).resolve_left (Real.rpow_pos_of_pos hq2_pos q₁).ne'
  have hw2 : w q₂ < 0 := by
    have hslo : (z s3 - z s2) / (s3 - s2) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hq2p : 0 < q2 ^ q₂ := Real.rpow_pos_of_pos hq2_pos q₂
    have hneg : q2 ^ q₂ * w q₂ < 0 := hdq2 ▸ hslo
    by_contra hge
    push Not at hge
    exact absurd (mul_nonneg hq2p.le hge) (not_le.mpr hneg)
  have hlt_w : w q₁ < w q₂ := hw_mono (lt_trans hq1.2 hq2.1)
  linarith

private lemma diag_nonneg {α β γ r₁ r₂ a : ℝ}
    (hr20 : 0 < r₂) (hr21 : r₂ < r₁) (hr11 : r₁ < 1)
    (hα : 0 ≤ α) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h0 : α + β + γ = 1) (h1 : α + β * r₁ + γ * r₂ = a)
    (hb : 0 ≤ α + β * r₁ ^ 2 + γ * r₂ ^ 2 - a ^ 2) :
    ∀ t : ℝ, 2 < t → 0 ≤ α + β * r₁ ^ t + γ * r₂ ^ t := by
  intro t ht
  have hr10 : 0 < r₁ := lt_trans hr20 hr21
  set b : ℝ := α + β * r₁ ^ 2 + γ * r₂ ^ 2 - a ^ 2
  set D : ℝ := (1 - r₁) * (1 - r₂) * (r₁ - r₂)
  have hD : 0 < D := mul_pos (mul_pos (sub_pos.mpr hr11) (sub_pos.mpr (lt_trans hr21 hr11)))
    (sub_pos.mpr hr21)
  have hmid1 : (a - r₁) * (a - r₂) + b = (1 - r₁) * (1 - r₂) * α := by
    calc (a - r₁) * (a - r₂) + b
        = r₁ * r₂ * 1 - (r₁ + r₂) * a + (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by dsimp only [b]; ring
      _ = r₁ * r₂ * (α + β + γ) - (r₁ + r₂) * (α + β * r₁ + γ * r₂) +
            (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by rw [h0, h1]
      _ = (1 - r₁) * (1 - r₂) * α := by ring
  have hmid2 : (a - 1) * (a - r₂) + b = -(1 - r₁) * (r₁ - r₂) * β := by
    calc (a - 1) * (a - r₂) + b
        = r₂ * 1 - (1 + r₂) * a + (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by dsimp only [b]; ring
      _ = r₂ * (α + β + γ) - (1 + r₂) * (α + β * r₁ + γ * r₂) +
            (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by rw [h0, h1]
      _ = -(1 - r₁) * (r₁ - r₂) * β := by ring
  have hmid3 : (a - 1) * (a - r₁) + b = (1 - r₂) * (r₁ - r₂) * γ := by
    calc (a - 1) * (a - r₁) + b
        = r₁ * 1 - (1 + r₁) * a + (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by dsimp only [b]; ring
      _ = r₁ * (α + β + γ) - (1 + r₁) * (α + β * r₁ + γ * r₂) +
            (α + β * r₁ ^ 2 + γ * r₂ ^ 2) := by rw [h0, h1]
      _ = (1 - r₂) * (r₁ - r₂) * γ := by ring
  have hDα : D * α = (r₁ - r₂) * ((a - r₁) * (a - r₂) + b) := by
    dsimp only [D]; rw [hmid1]; ring
  have hDβ : D * β = -(1 - r₂) * ((a - 1) * (a - r₂) + b) := by
    dsimp only [D]; rw [hmid2]; ring
  have hDγ : D * γ = (1 - r₁) * ((a - 1) * (a - r₁) + b) := by
    dsimp only [D]; rw [hmid3]; ring
  set b₀ : ℝ := max 0 (-(a - r₁) * (a - r₂))
  have hb₀_nn : 0 ≤ b₀ := le_max_left _ _
  have hsum_neg : 0 ≤ (a - r₁) * (a - r₂) + b :=
    (mul_nonneg_iff_of_pos_left (sub_pos.mpr hr21)).mp (hDα ▸ mul_nonneg hD.le hα)
  have hb_ge : b₀ ≤ b := max_le hb (by linarith)
  set α₀ : ℝ := ((r₁ - r₂) * ((a - r₁) * (a - r₂) + b₀)) / D
  set β₀ : ℝ := (-(1 - r₂) * ((a - 1) * (a - r₂) + b₀)) / D
  set γ₀ : ℝ := ((1 - r₁) * ((a - 1) * (a - r₁) + b₀)) / D
  have hφ : 0 < (r₁ - r₂) - (1 - r₂) * r₁ ^ t + (1 - r₁) * r₂ ^ t :=
    phi_pos hr20 hr21 hr11 (by linarith)
  have hD_f : D * (α + β * r₁ ^ t + γ * r₂ ^ t) =
      D * (α₀ + β₀ * r₁ ^ t + γ₀ * r₂ ^ t) +
        (b - b₀) * ((r₁ - r₂) - (1 - r₂) * r₁ ^ t + (1 - r₁) * r₂ ^ t) := by
    dsimp only [α₀, β₀, γ₀]
    rw [mul_add, mul_add, hDα, ← mul_assoc D β, hDβ, ← mul_assoc D γ, hDγ]
    field_simp [hD.ne']
    ring
  suffices hf0 : 0 ≤ α₀ + β₀ * r₁ ^ t + γ₀ * r₂ ^ t by
    have hrem : 0 ≤ (b - b₀) * ((r₁ - r₂) - (1 - r₂) * r₁ ^ t + (1 - r₁) * r₂ ^ t) :=
      mul_nonneg (sub_nonneg.mpr hb_ge) hφ.le
    have hD_rhs : 0 ≤ D * (α₀ + β₀ * r₁ ^ t + γ₀ * r₂ ^ t) := mul_nonneg hD.le hf0
    have hpos : 0 ≤ D * (α + β * r₁ ^ t + γ * r₂ ^ t) := by linarith [hD_f]
    exact (mul_nonneg_iff_of_pos_left hD).mp hpos
  have h0' : α₀ + β₀ + γ₀ = 1 := by
    dsimp only [α₀, β₀, γ₀]; field_simp [hD.ne']; dsimp only [D]; ring
  have h1' : α₀ + β₀ * r₁ + γ₀ * r₂ = a := by
    dsimp only [α₀, β₀, γ₀]; field_simp [hD.ne']; dsimp only [D]; ring
  have h2' : α₀ + β₀ * r₁ ^ 2 + γ₀ * r₂ ^ 2 = a ^ 2 + b₀ := by
    dsimp only [α₀, β₀, γ₀]; field_simp [hD.ne']; dsimp only [D]; ring
  rcases lt_or_ge r₂ a with ha_gt2 | ha_le2
  · rcases lt_or_ge a r₁ with ha_lt1 | ha_ge1
    · have hb₀_nn_prod : 0 ≤ -(a - r₁) * (a - r₂) := by
        have : -(a - r₁) * (a - r₂) = (r₁ - a) * (a - r₂) := by ring
        rw [this]
        exact mul_nonneg (sub_pos.mpr ha_lt1).le (sub_pos.mpr ha_gt2).le
      have hb₀_eq : b₀ = -(a - r₁) * (a - r₂) := max_eq_right hb₀_nn_prod
      have hα₀ : α₀ = 0 := by dsimp only [α₀]; rw [hb₀_eq]; ring
      have hβ₀ : 0 < β₀ := by
        dsimp only [β₀]; rw [hb₀_eq]
        refine div_pos ?_ hD
        have : -(1 - r₂) * ((a - 1) * (a - r₂) + -(a - r₁) * (a - r₂)) =
            (1 - r₂) * (1 - r₁) * (a - r₂) := by ring
        rw [this]
        exact mul_pos (mul_pos (sub_pos.mpr (lt_trans hr21 hr11)) (sub_pos.mpr hr11))
          (sub_pos.mpr ha_gt2)
      have hγ₀ : 0 < γ₀ := by
        dsimp only [γ₀]; rw [hb₀_eq]
        refine div_pos ?_ hD
        have : (1 - r₁) * ((a - 1) * (a - r₁) + -(a - r₁) * (a - r₂)) =
            (1 - r₁) * (1 - r₂) * (r₁ - a) := by ring
        rw [this]
        exact mul_pos (mul_pos (sub_pos.mpr hr11) (sub_pos.mpr (lt_trans hr21 hr11)))
          (sub_pos.mpr ha_lt1)
      rw [hα₀, zero_add]
      exact add_nonneg (mul_nonneg hβ₀.le (Real.rpow_nonneg hr10.le t))
        (mul_nonneg hγ₀.le (Real.rpow_nonneg hr20.le t))
    · have hb₀_np : -(a - r₁) * (a - r₂) ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ha_ge1) (sub_pos.mpr ha_gt2).le)
      have hb₀_eq : b₀ = 0 := max_eq_left hb₀_np
      have hα₀ : 0 ≤ α₀ := by
        dsimp only [α₀]; rw [hb₀_eq, add_zero]
        exact div_nonneg (mul_nonneg (sub_pos.mpr hr21).le
          (mul_nonneg (sub_nonneg.mpr ha_ge1) (sub_pos.mpr ha_gt2).le)) hD.le
      have hβ₀ : 0 ≤ β₀ := by
        dsimp only [β₀]; rw [hb₀_eq, add_zero]
        have hnum : -(1 - r₂) * ((a - 1) * (a - r₂)) = (1 - r₂) * (1 - a) * (a - r₂) := by ring
        rw [hnum]
        exact div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr (lt_trans hr21 hr11)).le
          (sub_nonneg.mpr ha1)) (sub_pos.mpr ha_gt2).le) hD.le
      have hγ₀ : γ₀ ≤ 0 := by
        dsimp only [γ₀]; rw [hb₀_eq, add_zero]
        have hnum : (1 - r₁) * ((a - 1) * (a - r₁)) = -((1 - r₁) * (1 - a) * (a - r₁)) := by ring
        rw [hnum]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
          (mul_nonneg (sub_pos.mpr hr11).le (sub_nonneg.mpr ha1))
          (sub_nonneg.mpr ha_ge1))) hD.le
      have hq1_gt : 1 < 1 / r₁ := (one_lt_div hr10).mpr hr11
      have hq1_le : 1 / r₁ ≤ (1 / r₁) ^ t := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1_gt.le
          (show (1 : ℝ) ≤ t by linarith only [ht])
      have hq2_le : (r₂ / r₁) ^ t ≤ r₂ / r₁ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hr20 hr10)
          ((div_le_one hr10).mpr hr21.le) (show (1 : ℝ) ≤ t by linarith only [ht])
      have hr1t_pos : 0 < r₁ ^ t := Real.rpow_pos_of_pos hr10 t
      have hdiv_eq : (α₀ + β₀ * r₁ ^ t + γ₀ * r₂ ^ t) / r₁ ^ t =
          α₀ * (1 / r₁) ^ t + β₀ + γ₀ * (r₂ / r₁) ^ t := by
        have h1d : (1 / r₁) ^ t * r₁ ^ t = 1 := by
          rw [← Real.mul_rpow (one_div_nonneg.mpr hr10.le) hr10.le, one_div_mul_cancel hr10.ne',
            Real.one_rpow]
        have h2d : (r₂ / r₁) ^ t * r₁ ^ t = r₂ ^ t := by
          rw [← Real.mul_rpow (div_nonneg hr20.le hr10.le) hr10.le, div_mul_cancel₀ _ hr10.ne']
        field_simp [hr1t_pos.ne']
        linear_combination α₀ * h1d.symm + γ₀ * h2d.symm
      have h1t : α₀ * (1 / r₁) ≤ α₀ * (1 / r₁) ^ t := mul_le_mul_of_nonneg_left hq1_le hα₀
      have h2t : γ₀ * (r₂ / r₁) ≤ γ₀ * (r₂ / r₁) ^ t := mul_le_mul_of_nonpos_left hq2_le hγ₀
      have hlhs : 0 ≤ α₀ * (1 / r₁) + β₀ + γ₀ * (r₂ / r₁) := by
        have heq1 : α₀ * (1 / r₁) + β₀ + γ₀ * (r₂ / r₁) = (α₀ + β₀ * r₁ + γ₀ * r₂) / r₁ := by
          field_simp [hr10.ne']
        rw [heq1, h1']
        exact div_nonneg ha0 hr10.le
      have hquo : 0 ≤ (α₀ + β₀ * r₁ ^ t + γ₀ * r₂ ^ t) / r₁ ^ t := by
        linarith only [h1t, h2t, hlhs, hdiv_eq]
      have hfin := mul_nonneg hquo hr1t_pos.le
      rw [div_mul_cancel₀ _ hr1t_pos.ne'] at hfin
      exact hfin
  · have hb₀_np : -(a - r₁) * (a - r₂) ≤ 0 := by
      rw [neg_mul]
      exact neg_nonpos.mpr
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_trans ha_le2 hr21.le))
          (sub_nonpos.mpr ha_le2))
    have hb₀_eq : b₀ = 0 := max_eq_left hb₀_np
    have h2'' : α₀ + β₀ * r₁ ^ 2 + γ₀ * r₂ ^ 2 = a ^ 2 := by rw [h2', hb₀_eq, add_zero]
    rcases eq_or_lt_of_le ha_le2 with rfl | ha_lt2
    · have hα₀ : α₀ = 0 := by dsimp only [α₀]; rw [hb₀_eq]; ring
      have hβ₀ : β₀ = 0 := by dsimp only [β₀]; rw [hb₀_eq]; ring
      have hγ₀ : γ₀ = 1 := by
        dsimp only [γ₀]; rw [hb₀_eq]; field_simp [hD.ne']; dsimp only [D]; ring
      rw [hα₀, hβ₀, hγ₀]
      simpa using Real.rpow_nonneg hr20.le t
    · have hα₀_pos : 0 < α₀ := by
        dsimp only [α₀]; rw [hb₀_eq, add_zero]
        exact div_pos (mul_pos (sub_pos.mpr hr21)
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))) hD
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · simp only [zero_pow (by decide : 2 ≠ 0)] at h2''
        exact (diag_zero_a_pos hr20 hr21 hr11 hα₀_pos h1' h2'' ht).le
      · exact (diag_pos_a_lt_r2 ha_pos ha_lt2 hr21 hr11 hα₀_pos h0' h1' h2'' ht).le

private lemma scalar_power_nonneg {μ₀ μ₁ μ₂ α β γ δ a : ℝ}
    (h2 : μ₂ ≤ μ₁) (h1 : μ₁ ≤ μ₀) (hnn2 : 0 ≤ μ₂)
    (hsum : α + β + γ = δ) (hδ : δ = 0 ∨ δ = 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → 0 ≤ α * μ₀ ^ n + β * μ₁ ^ n + γ * μ₂ ^ n)
    (ha_nn : 0 ≤ a)
    (ha_bnd : δ = 1 → a = α * μ₀ + β * μ₁ + γ * μ₂ ∧
      a ^ 2 ≤ α * μ₀ ^ 2 + β * μ₁ ^ 2 + γ * μ₂ ^ 2 ∧
      (∀ n : ℕ, a ^ n ≤ α * μ₀ ^ n + β * μ₁ ^ n + γ * μ₂ ^ n)) :
    ∀ t : ℝ, 2 < t → 0 ≤ α * μ₀ ^ t + β * μ₁ ^ t + γ * μ₂ ^ t := by
  intro t ht
  rcases eq_or_lt_of_le (le_trans hnn2 (le_trans h2 h1)) with hμ0 | hμ0
  · have hμ1 : μ₁ = 0 := by linarith
    have hμ2 : μ₂ = 0 := by linarith
    rw [← hμ0, hμ1, hμ2, Real.zero_rpow (by linarith)]
    ring_nf
    exact le_refl 0
  · set r₁ := μ₁ / μ₀
    set r₂ := μ₂ / μ₀
    have hr20 : 0 ≤ r₂ := div_nonneg hnn2 hμ0.le
    have hr21 : r₂ ≤ r₁ := div_le_div_of_nonneg_right h2 hμ0.le
    have hr11 : r₁ ≤ 1 := (div_le_one hμ0).mpr h1
    have hpow_r : ∀ n : ℕ, 1 ≤ n → 0 ≤ α + β * r₁ ^ n + γ * r₂ ^ n := by
      intro n hn
      have h := hpow n hn
      have hp0 : 0 < μ₀ ^ n := pow_pos hμ0 n
      have heq : (α + β * r₁ ^ n + γ * r₂ ^ n) * μ₀ ^ n = α * μ₀ ^ n + β * μ₁ ^ n + γ * μ₂ ^ n := by
        dsimp only [r₁, r₂]; rw [div_pow, div_pow]; field_simp [hμ0.ne']
      nlinarith
    have hscale : α * μ₀ ^ t + β * μ₁ ^ t + γ * μ₂ ^ t =
        μ₀ ^ t * (α + β * r₁ ^ t + γ * r₂ ^ t) := by
      dsimp only [r₁, r₂]
      have h1r : μ₁ ^ t = μ₀ ^ t * r₁ ^ t := by
        rw [← Real.mul_rpow hμ0.le (div_nonneg (le_trans hnn2 h2) hμ0.le),
          mul_div_cancel₀ _ hμ0.ne']
      have h2r : μ₂ ^ t = μ₀ ^ t * r₂ ^ t := by
        rw [← Real.mul_rpow hμ0.le hr20, mul_div_cancel₀ _ hμ0.ne']
      rw [h1r, h2r]; ring
    rw [hscale]
    refine mul_nonneg (Real.rpow_nonneg hμ0.le t) ?_
    rcases eq_or_lt_of_le hr11 with hr1_eq | hr1_lt
    · rcases eq_or_lt_of_le hr21 with hr2_eq | hr2_lt
      · rw [hr2_eq, hr1_eq, Real.one_rpow, mul_one, mul_one]
        have h1' := hpow_r 1 (le_refl 1)
        rw [hr2_eq, hr1_eq, pow_one] at h1'
        linarith
      · have hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ (α + β) + γ * r₂ ^ n := fun n hn => by
          have h := hpow_r n hn
          rw [hr1_eq, one_pow, mul_one] at h
          linarith
        rw [hr1_eq, Real.one_rpow, mul_one]
        linarith [two_term_nonneg hr20 (hr1_eq ▸ hr2_lt) hnn' t (by linarith)]
    · rcases eq_or_lt_of_le hr21 with hr2_eq | hr2_lt
      · have hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ α + (β + γ) * r₁ ^ n := fun n hn => by
          have h := hpow_r n hn
          rw [hr2_eq] at h
          linarith
        rw [hr2_eq]
        calc 0 ≤ α + (β + γ) * r₁ ^ t := two_term_nonneg (le_trans hr20 hr21) hr1_lt hnn' t
              (by linarith)
          _ = α + β * r₁ ^ t + γ * r₁ ^ t := by ring
      · rcases eq_or_lt_of_le hr20 with hr2_eq0 | hr2_pos
        · have hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ α + β * r₁ ^ n := fun n hn => by
            have h := hpow_r n hn
            rw [← hr2_eq0, zero_pow (by omega), mul_zero, add_zero] at h
            exact h
          rw [← hr2_eq0, Real.zero_rpow (by linarith), mul_zero, add_zero]
          exact two_term_nonneg (le_trans hr20 hr21) hr1_lt hnn' t (by linarith)
        · have hα_nn : 0 ≤ α := limit_coeff_nonneg (le_trans hr20 hr21) hr1_lt hr20
            (lt_trans hr2_lt hr1_lt) hpow_r
          rcases hδ with rfl | rfl
          · have h1' := hpow_r 1 (le_refl 1)
            simp only [pow_one] at h1'
            exact offdiag_nonneg hr2_pos hr2_lt hr1_lt hα_nn hsum h1' t (by linarith)
          · obtain ⟨ha_eq, ha2, ha_pow⟩ := ha_bnd rfl
            set a' : ℝ := a / μ₀
            have ha'_nn : 0 ≤ a' := div_nonneg ha_nn hμ0.le
            have ha'_eq : α + β * r₁ + γ * r₂ = a' := by
              dsimp only [a', r₁, r₂]; field_simp [hμ0.ne']; linarith [ha_eq]
            have ha'_sq : 0 ≤ α + β * r₁ ^ 2 + γ * r₂ ^ 2 - a' ^ 2 := by
              have hb0 : 0 ≤ (α + β * r₁ ^ 2 + γ * r₂ ^ 2 - a' ^ 2) * μ₀ ^ 2 := by
                dsimp only [a', r₁, r₂]; rw [div_pow, div_pow, div_pow]; field_simp [hμ0.ne']
                linarith [ha2]
              exact (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hμ0)).mp hb0
            have ha'_le1 : a' ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have h1a : 1 < a' := hgt
              set M : ℝ := |α| + |β| + |γ| + 1
              have hM_pos : 0 < M := by
                have := abs_nonneg α; have := abs_nonneg β; have := abs_nonneg γ; linarith
              have hinv_lt : 1 / a' < 1 := (div_lt_one (lt_trans zero_lt_one h1a)).mpr h1a
              obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hM_pos) hinv_lt
              have han_gt : M < a' ^ n := by
                have hp0 : 0 < a' ^ n := pow_pos (lt_trans zero_lt_one h1a) n
                rw [div_pow, one_pow] at hn
                have hlt1 : 1 / a' ^ n * M < 1 / M * M := mul_lt_mul_of_pos_right hn hM_pos
                rw [one_div_mul_cancel hM_pos.ne', one_div, inv_mul_lt_iff₀ hp0, mul_one] at hlt1
                exact hlt1
              have hpow_le : α * μ₀ ^ n + β * μ₁ ^ n + γ * μ₂ ^ n ≤ M * μ₀ ^ n := by
                have hpt1 : α * μ₀ ^ n ≤ |α| * μ₀ ^ n :=
                  mul_le_mul_of_nonneg_right (le_abs_self α) (pow_nonneg hμ0.le n)
                have hpt2 : β * μ₁ ^ n ≤ |β| * μ₀ ^ n := by
                  calc β * μ₁ ^ n ≤ |β| * μ₁ ^ n :=
                        mul_le_mul_of_nonneg_right (le_abs_self β) (pow_nonneg (le_trans hnn2 h2) n)
                    _ ≤ |β| * μ₀ ^ n := mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (le_trans hnn2 h2) h1 n) (abs_nonneg β)
                have hpt3 : γ * μ₂ ^ n ≤ |γ| * μ₀ ^ n := by
                  calc γ * μ₂ ^ n ≤ |γ| * μ₂ ^ n :=
                        mul_le_mul_of_nonneg_right (le_abs_self γ) (pow_nonneg hnn2 n)
                    _ ≤ |γ| * μ₀ ^ n := mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hnn2 (le_trans h2 h1) n) (abs_nonneg γ)
                dsimp only [M]
                have hμp : 0 ≤ μ₀ ^ n := pow_nonneg hμ0.le n
                nlinarith
              have han_bnd := ha_pow n
              have ha'_mul : a' ^ n * μ₀ ^ n = a ^ n := by
                dsimp only [a']; rw [div_pow, div_mul_cancel₀ _ (pow_pos hμ0 n).ne']
              have hcontr : M * μ₀ ^ n < a' ^ n * μ₀ ^ n :=
                mul_lt_mul_of_pos_right han_gt (pow_pos hμ0 n)
              linarith
            exact diag_nonneg hr2_pos hr2_lt hr1_lt hα_nn ha'_nn ha'_le1 hsum ha'_eq ha'_sq t ht

private lemma mat_pow_mul_diag {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hdet : IsUnit S.det) (k : ℕ) :
    (S * diagonal lam * S⁻¹) ^ k = S * diagonal (fun i => lam i ^ k) * S⁻¹ := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have hdiag1 : diagonal (fun _ : Fin n => (1 : ℝ)) = 1 := by
      ext i j; simp [diagonal, Matrix.one_apply]
    rw [hdiag1, Matrix.mul_one, Matrix.mul_nonsing_inv S hdet]
  | succ k ih =>
    rw [pow_succ, ih]
    calc (S * diagonal (fun i => lam i ^ k) * S⁻¹) * (S * diagonal lam * S⁻¹)
        = (S * diagonal (fun i => lam i ^ k)) * ((S⁻¹ * S) * (diagonal lam * S⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = S * (diagonal (fun i => lam i ^ k) * diagonal lam) * S⁻¹ := by
          rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = S * diagonal (fun i => lam i ^ (k + 1)) * S⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [← pow_succ]

private lemma mat_pow_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    simp [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (ih i m) (hA m j))

private lemma mat_pow_diag_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (i₀ : Fin n) (k : ℕ) :
    (A i₀ i₀) ^ k ≤ (A ^ k) i₀ i₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hterm := Finset.single_le_sum (f := fun m => (A ^ k) i₀ m * A m i₀)
      (fun m _ => mul_nonneg (mat_pow_nonneg A hA k i₀ m) (hA m i₀)) (Finset.mem_univ i₀)
    have hm : (A i₀ i₀) ^ k * A i₀ i₀ ≤ (A ^ k) i₀ i₀ * A i₀ i₀ :=
      mul_le_mul_of_nonneg_right ih (hA i₀ i₀)
    linarith

private lemma powersNonneg_two :
    Boundless.Problems.Curated.GdnCriticalExponent.PowersNonneg 3 2 := by
  intro S lam hdet hlam hA t ht i₀ j₀
  let A : Matrix (Fin 3) (Fin 3) ℝ := S * diagonal lam * S⁻¹
  obtain ⟨k0, k1, k2, hperm, hle2, hle1⟩ := exists_perm_three lam
  let E : Fin 3 → ℝ := fun k => S i₀ k * S⁻¹ k j₀
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hsum_id : ∀ f : Fin 3 → ℝ,
      (S * diagonal f * S⁻¹) i₀ j₀ = E k0 * f k0 + E k1 * f k1 + E k2 * f k2 := by
    intro f
    have h1 : (S * diagonal f * S⁻¹) i₀ j₀ = ∑ k : Fin 3, S i₀ k * f k * S⁻¹ k j₀ := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal]
    rw [h1, hperm]
    dsimp only [E]
    ring
  have hsumE : E k0 + E k1 + E k2 = if i₀ = j₀ then 1 else 0 := by
    have h1 : (S * S⁻¹) i₀ j₀ = ∑ k : Fin 3, S i₀ k * S⁻¹ k j₀ := by
      rw [Matrix.mul_apply]
    have h2 : (S * S⁻¹) i₀ j₀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀ := by rw [hSinv]
    rw [Matrix.one_apply] at h2
    rw [← h2, h1, hperm]
  have hpow : ∀ n : ℕ, 1 ≤ n →
      0 ≤ E k0 * lam k0 ^ n + E k1 * lam k1 ^ n + E k2 * lam k2 ^ n := by
    intro n _
    have h1 := mat_pow_mul_diag S lam hdet n
    have h2 := congrFun (congrFun h1 i₀) j₀
    rw [hsum_id] at h2
    rw [← h2]
    exact mat_pow_nonneg A hA n i₀ j₀
  have ha_nn : 0 ≤ A i₀ j₀ := hA i₀ j₀
  have ha_bnd : (if i₀ = j₀ then (1 : ℝ) else 0) = 1 →
      A i₀ j₀ = E k0 * lam k0 + E k1 * lam k1 + E k2 * lam k2 ∧
      (A i₀ j₀) ^ 2 ≤ E k0 * lam k0 ^ 2 + E k1 * lam k1 ^ 2 + E k2 * lam k2 ^ 2 ∧
      (∀ n : ℕ, (A i₀ j₀) ^ n ≤ E k0 * lam k0 ^ n + E k1 * lam k1 ^ n + E k2 * lam k2 ^ n) := by
    intro hif
    have hij : i₀ = j₀ := by
      by_contra hne
      simp [hne] at hif
    subst hij
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [A]; rw [hsum_id]
    · have h1 := mat_pow_mul_diag S lam hdet 2
      have h2 := congrFun (congrFun h1 i₀) i₀
      rw [hsum_id] at h2
      rw [← h2]
      exact mat_pow_diag_ge A hA i₀ 2
    · intro n
      have h1 := mat_pow_mul_diag S lam hdet n
      have h2 := congrFun (congrFun h1 i₀) i₀
      rw [hsum_id] at h2
      rw [← h2]
      exact mat_pow_diag_ge A hA i₀ n
  have hδ : (if i₀ = j₀ then (1 : ℝ) else 0) = 0 ∨
      (if i₀ = j₀ then (1 : ℝ) else 0) = 1 := by
    split_ifs <;> simp
  rw [hsum_id]
  exact scalar_power_nonneg hle2 hle1 (hlam k2) hsumE hδ hpow ha_nn ha_bnd t ht

theorem dimThree_proved :
    Boundless.Problems.Curated.GdnCriticalExponent.DimThree := by
  have htwo : (2 : ℝ) * ((3 : ℕ) - 2) = 2 := by norm_num
  rw [Boundless.Problems.Curated.GdnCriticalExponent.DimThree,
    Boundless.Problems.Curated.GdnCriticalExponent.CriticalExponentIs, htwo]
  refine ⟨powersNonneg_two, fun c _ hc => not_powersNonneg_lt_two c hc⟩

end CSFSCII0019Proof

theorem BR.solution : Boundless.Problems.Curated.GdnCriticalExponent.DimThree :=
  CSFSCII0019Proof.dimThree_proved
