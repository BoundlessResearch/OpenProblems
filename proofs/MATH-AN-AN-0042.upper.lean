import Boundless.Problems.Curated.StrongLittlewoodL1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace MATH_AN_AN_0042_Upper

open MeasureTheory
open Boundless.Problems.Curated.StrongLittlewoodL1

private lemma norm_exp_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (2 * (α : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin α| := by
  have harg : 2 * (α : ℂ) * Complex.I = Complex.I * ((2 * α : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ α two_ne_zero, norm_mul,
    Real.norm_two, Real.norm_eq_abs]

private lemma expSum_Icc_eq_geom (N : ℕ) (θ : ℝ) :
    expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) *
        ∑ k ∈ Finset.range N, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) ^ k := by
  have hset : Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.range N).image (fun k : ℕ => (k : ℤ) + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(n - 1).toNat, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      omega
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := by
    intro a b hab
    exact Int.ofNat.inj (add_right_cancel hab)
  unfold expSum
  rw [hset, Finset.sum_image (fun a _ b _ hab => hinj hab), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_expSum_Icc_eq (N : ℕ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ =
      |Real.sin (Real.pi * (N : ℝ) * θ)| / Real.sin (Real.pi * θ) := by
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  have hz_arg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [hz_arg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hz_sub : ‖z - 1‖ = 2 * Real.sin (Real.pi * θ) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
        2 * ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [z]
    rw [harg, norm_exp_two_mul_I_sub_one, abs_of_pos hsin_pos]
  have hzN_sub : ‖z ^ N - 1‖ = 2 * |Real.sin (Real.pi * (N : ℝ) * θ)| := by
    have hpow : z ^ N = Complex.exp (2 * ((Real.pi * (N : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow, norm_exp_two_mul_I_sub_one]
  have hgeom : (∑ k ∈ Finset.range N, z ^ k) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm_mul : ‖∑ k ∈ Finset.range N, z ^ k‖ * ‖z - 1‖ = ‖z ^ N - 1‖ := by
    rw [← norm_mul, hgeom]
  rw [expSum_Icc_eq_geom, norm_mul, hz_norm, one_mul]
  rw [hz_sub, hzN_sub] at hnorm_mul
  rw [eq_div_iff hsin_pos.ne']
  linarith

private lemma norm_expSum_symm (A : Finset ℤ) (θ : ℝ) :
    ‖expSum A (1 - θ)‖ = ‖expSum A θ‖ := by
  have hconj : expSum A (1 - θ) = starRingEnd ℂ (expSum A θ) := by
    unfold expSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.exp_conj]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * ((1 - θ : ℝ) : ℂ)) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (θ : ℂ)))) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [hconj, Complex.norm_conj]

private lemma norm_expSum_Icc_le (N : ℕ) (θ : ℝ) :
    ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ ≤ (N : ℝ) := by
  unfold expSum
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (θ : ℂ)))‖
        ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (θ : ℂ)))‖ :=
          norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (θ : ℂ)) =
              ((2 * Real.pi * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) := by simp
    _ = (N : ℝ) := by
          have hc : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
            rw [Int.card_Icc]
            omega
          rw [hc]

private lemma continuous_norm_expSum (A : Finset ℤ) :
    Continuous (fun θ : ℝ => ‖expSum A θ‖) := by
  unfold expSum
  fun_prop

private lemma inv_sin_le_inv_add_one {x : ℝ} (h0 : 0 < x) (h1 : x ≤ Real.pi / 2) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + 1 := by
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hjordan : (2 / Real.pi) * x ≤ Real.sin x := Real.mul_le_sin h0.le h1
  have hcube : x - Real.sin x ≤ x ^ 3 / 6 := by
    linarith [Real.sin_ge_sub_cube h0.le]
  have hpi : Real.pi ^ 2 < 24 := by
    have hp4 : Real.pi < 4 := Real.pi_lt_four
    have hp0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcoeff : x / 6 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith
  have hdiff : x - Real.sin x ≤ x * Real.sin x := by
    calc
      x - Real.sin x ≤ x ^ 3 / 6 := hcube
      _ = (x / 6) * x ^ 2 := by ring
      _ ≤ (2 / Real.pi) * x ^ 2 := by nlinarith [sq_nonneg x]
      _ = x * ((2 / Real.pi) * x) := by ring
      _ ≤ x * Real.sin x := by nlinarith
  have hmul : x ≤ Real.sin x * (1 + x) := by linarith
  have hprod : 0 < x * Real.sin x := mul_pos h0 hsin_pos
  have hstep : (Real.sin x)⁻¹ * (x * Real.sin x) ≤ (x⁻¹ + 1) * (x * Real.sin x) := by
    have hl : (Real.sin x)⁻¹ * (x * Real.sin x) = x := by
      field_simp [hsin_pos.ne']
    have hr : (x⁻¹ + 1) * (x * Real.sin x) = Real.sin x * (1 + x) := by
      field_simp [h0.ne']
    linarith
  exact le_of_mul_le_mul_right hstep hprod

private lemma abs_sin_add_nat_mul_pi (k : ℕ) (v : ℝ) :
    |Real.sin (v + (k : ℝ) * Real.pi)| = |Real.sin v| := by
  rw [Real.sin_add_nat_mul_pi, abs_mul, abs_neg_one_pow, one_mul]

private lemma integral_abs_sin_period (k : ℕ) :
    ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| = 2 := by
  have hshift :
      ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| =
        ∫ v in (0 : ℝ)..Real.pi, |Real.sin (v + (k : ℝ) * Real.pi)| := by
    have h := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => |Real.sin u|) ((k : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
    have ha : (0 : ℝ) + (k : ℝ) * Real.pi = (k : ℝ) * Real.pi := by ring
    have hb : Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [ha, hb] at h
    exact h.symm
  rw [hshift]
  have hcongr : ∫ v in (0 : ℝ)..Real.pi, |Real.sin (v + (k : ℝ) * Real.pi)| =
      ∫ v in (0 : ℝ)..Real.pi, Real.sin v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hv
    rw [abs_sin_add_nat_mul_pi, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2)]
  rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

private lemma sum_one_div_le_one_add_log (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have h := harmonic_le_one_add_log M
  simpa [harmonic_eq_sum_Icc] using h

private lemma integral_tail_bound (M : ℕ) :
    ∫ u in Real.pi..(((M + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u ≤
      (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
  have hcont_seg : ∀ k : ℕ, 1 ≤ k →
      IntervalIntegrable (fun u : ℝ => |Real.sin u| / u) volume
        ((k : ℝ) * Real.pi) (((k + 1 : ℕ) : ℝ) * Real.pi) := by
    intro k hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by push_cast; nlinarith [Real.pi_pos])]
    refine (Real.continuous_sin.abs.continuousOn).div continuousOn_id fun u hu => ?_
    have hkpos : (0 : ℝ) < (k : ℝ) * Real.pi := by positivity
    linarith [hu.1]
  have hsum_eq :
      ∫ u in Real.pi..(((M + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u =
        ∑ k ∈ Finset.Icc 1 M,
          ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := fun u : ℝ => |Real.sin u| / u) (μ := volume) (a := fun k : ℕ => (k : ℝ) * Real.pi)
      (show 1 ≤ M + 1 by omega) fun k hk => hcont_seg k hk.1
    rw [Finset.Ico_add_one_right_eq_Icc, Nat.cast_one, one_mul] at h
    exact h.symm
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkpos : (0 : ℝ) < (k : ℝ) * Real.pi := by positivity
  have hab : (k : ℝ) * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; nlinarith [Real.pi_pos]
  have hmono :
      ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u ≤
        ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi),
          |Real.sin u| / ((k : ℝ) * Real.pi) := by
    refine intervalIntegral.integral_mono_on hab (hcont_seg k hk1)
      ((Real.continuous_sin.abs.div_const _).intervalIntegrable _ _) fun u hu => ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) hkpos hu.1
  calc
    ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u
        ≤ ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi),
            |Real.sin u| / ((k : ℝ) * Real.pi) := hmono
    _ = (∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u|) /
          ((k : ℝ) * Real.pi) := intervalIntegral.integral_div _ _
    _ = 2 / ((k : ℝ) * Real.pi) := by rw [integral_abs_sin_period k]
    _ = 2 / Real.pi * (1 / (k : ℝ)) := by ring

private lemma integral_zero_one_eq_two_mul_half {g : ℝ → ℝ} (hg : Continuous g)
    (hsymm : ∀ θ, g (1 - θ) = g θ) :
    ∫ θ in (0 : ℝ)..1, g θ = 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), g θ := by
  have h1 : IntervalIntegrable g volume 0 (1 / 2) := hg.intervalIntegrable _ _
  have h2 : IntervalIntegrable g volume (1 / 2) 1 := hg.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hrefl : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), g θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (1 : ℝ)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have hsub0 : (1 : ℝ) - 0 = 1 := by norm_num
    have hsub1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub0, hsub1] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ => hsymm θ
  rw [hrefl]
  ring

private lemma l1Norm_Icc_bound (N : ℕ) (hN : 1 ≤ N) :
    l1Norm (Finset.Icc (1 : ℤ) (N : ℤ)) ≤
      4 / Real.pi ^ 2 * Real.log (N : ℝ) + (3 + 4 / Real.pi ^ 2) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hle1 : l1Norm (Finset.Icc (1 : ℤ) (1 : ℤ)) ≤ 1 := by
      unfold l1Norm
      calc
        ∫ θ in (0 : ℝ)..1, ‖expSum (Finset.Icc (1 : ℤ) (1 : ℤ)) θ‖
            ≤ ∫ _θ in (0 : ℝ)..1, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by norm_num)
                ((continuous_norm_expSum _).intervalIntegrable _ _)
                intervalIntegrable_const fun θ _ => ?_
              simpa using norm_expSum_Icc_le 1 θ
        _ = 1 := by simp
    have hpi : 0 ≤ 4 / Real.pi ^ 2 := by positivity
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add]
    linarith
  · have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsymm : l1Norm (Finset.Icc (1 : ℤ) (N : ℤ)) =
        2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ :=
      integral_zero_one_eq_two_mul_half (continuous_norm_expSum _) (norm_expSum_symm _)
    have hinvN_le : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      exact one_div_le_one_div_of_le (by norm_num) this
    have hsplit :
        ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ =
          (∫ θ in (0 : ℝ)..(1 / (N : ℝ)), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖) +
          (∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_norm_expSum _).intervalIntegrable _ _)
        ((continuous_norm_expSum _).intervalIntegrable _ _)).symm
    have hhead : ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ ≤ 1 := by
      calc
        ∫ θ in (0 : ℝ)..(1 / (N : ℝ)), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖
            ≤ ∫ _θ in (0 : ℝ)..(1 / (N : ℝ)), (N : ℝ) := by
              refine intervalIntegral.integral_mono_on (by positivity)
                ((continuous_norm_expSum _).intervalIntegrable _ _)
                intervalIntegrable_const fun θ _ => norm_expSum_Icc_le N θ
        _ = (1 / (N : ℝ) - 0) * (N : ℝ) := intervalIntegral.integral_const _
        _ = 1 := by field_simp [hNpos.ne']; ring
    have hdom_int : IntervalIntegrable
        (fun θ : ℝ => |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ) + 1)
        volume (1 / (N : ℝ)) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hinvN_le]
      refine ((Continuous.abs (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn.div
        (continuousOn_const.mul continuousOn_id) fun θ hθ => ?_).add continuousOn_const
      have hθpos : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
      exact (mul_pos Real.pi_pos hθpos).ne'
    have htail_dom :
        ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ ≤
          (∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ),
            |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ)) + 1 / 2 := by
      have hpt :
          ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ), ‖expSum (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ ≤
            ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ),
              (|Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ) + 1) := by
        refine intervalIntegral.integral_mono_on hinvN_le
          ((continuous_norm_expSum _).intervalIntegrable _ _) hdom_int fun θ hθ => ?_
        have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
        have hθ1 : θ < 1 := by linarith [hθ.2]
        rw [norm_expSum_Icc_eq N hθ0 hθ1]
        have hx0 : 0 < Real.pi * θ := mul_pos Real.pi_pos hθ0
        have hx1 : Real.pi * θ ≤ Real.pi / 2 := by nlinarith [hθ.2, Real.pi_pos]
        have hinv := inv_sin_le_inv_add_one hx0 hx1
        have habs_le : |Real.sin (Real.pi * (N : ℝ) * θ)| ≤ 1 := Real.abs_sin_le_one _
        have habs_nn : 0 ≤ |Real.sin (Real.pi * (N : ℝ) * θ)| := abs_nonneg _
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          |Real.sin (Real.pi * (N : ℝ) * θ)| * (Real.sin (Real.pi * θ))⁻¹
              ≤ |Real.sin (Real.pi * (N : ℝ) * θ)| * ((Real.pi * θ)⁻¹ + 1) :=
                mul_le_mul_of_nonneg_left hinv habs_nn
          _ = |Real.sin (Real.pi * (N : ℝ) * θ)| * (Real.pi * θ)⁻¹ +
                |Real.sin (Real.pi * (N : ℝ) * θ)| := by ring
          _ ≤ |Real.sin (Real.pi * (N : ℝ) * θ)| * (Real.pi * θ)⁻¹ + 1 := by linarith
      have hterm1 : IntervalIntegrable
          (fun θ : ℝ => |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ))
          volume (1 / (N : ℝ)) (1 / 2) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hinvN_le]
        refine (Continuous.abs (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).continuousOn.div
          (continuousOn_const.mul continuousOn_id) fun θ hθ => ?_
        have hθpos : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
        exact (mul_pos Real.pi_pos hθpos).ne'
      have hadd := intervalIntegral.integral_add hterm1
        (intervalIntegrable_const (c := (1 : ℝ)) (a := 1 / (N : ℝ)) (b := 1 / 2))
      have hconst : ∫ _θ in (1 / (N : ℝ))..(1 / 2 : ℝ), (1 : ℝ) ≤ 1 / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
      linarith
    have hsubst :
        ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ),
            |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ) =
          (1 / Real.pi) *
            ∫ u in Real.pi..(Real.pi * (N : ℝ) / 2), |Real.sin u| / u := by
      have ha : Real.pi * (N : ℝ) ≠ 0 := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => |Real.sin u| / u) ha (a := 1 / (N : ℝ)) (b := 1 / 2)
      have hlim1 : Real.pi * (N : ℝ) * (1 / (N : ℝ)) = Real.pi := by
        field_simp [hNpos.ne']
      have hlim2 : Real.pi * (N : ℝ) * (1 / 2 : ℝ) = Real.pi * (N : ℝ) / 2 := by ring
      rw [hlim1, hlim2] at hcomp
      have hrew :
          ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ),
              |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * θ) =
            (N : ℝ) * ∫ θ in (1 / (N : ℝ))..(1 / 2 : ℝ),
              |Real.sin (Real.pi * (N : ℝ) * θ)| / (Real.pi * (N : ℝ) * θ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        field_simp [hNpos.ne']
      rw [hrew, hcomp, smul_eq_mul]
      field_simp [hNpos.ne', Real.pi_pos.ne']
    let M : ℕ := N / 2
    have hM1 : 1 ≤ M := by omega
    have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.div_le_self N 2)
    have hhalf_le : Real.pi * (N : ℝ) / 2 ≤ ((M + 1 : ℕ) : ℝ) * Real.pi := by
      have hnat : N ≤ 2 * (M + 1) := by omega
      have hreal : (N : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith [Real.pi_pos]
    have hpi_le_half : Real.pi ≤ Real.pi * (N : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith [Real.pi_pos]
    have hextend :
        ∫ u in Real.pi..(Real.pi * (N : ℝ) / 2), |Real.sin u| / u ≤
          ∫ u in Real.pi..(((M + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u := by
      have hint1 : IntervalIntegrable (fun u : ℝ => |Real.sin u| / u) volume
          Real.pi (Real.pi * (N : ℝ) / 2) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hpi_le_half]
        refine (Real.continuous_sin.abs.continuousOn).div continuousOn_id fun u hu => ?_
        linarith [Real.pi_pos, hu.1]
      have hint2 : IntervalIntegrable (fun u : ℝ => |Real.sin u| / u) volume
          (Real.pi * (N : ℝ) / 2) (((M + 1 : ℕ) : ℝ) * Real.pi) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hhalf_le]
        refine (Real.continuous_sin.abs.continuousOn).div continuousOn_id fun u hu => ?_
        linarith [Real.pi_pos, hpi_le_half, hu.1]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hnn : 0 ≤ ∫ u in (Real.pi * (N : ℝ) / 2)..(((M + 1 : ℕ) : ℝ) * Real.pi),
          |Real.sin u| / u := by
        refine intervalIntegral.integral_nonneg hhalf_le fun u hu => ?_
        exact div_nonneg (abs_nonneg _) (by linarith [Real.pi_pos, hpi_le_half, hu.1])
      linarith
    have htail_val := integral_tail_bound M
    have hharm := sum_one_div_le_one_add_log M
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hM_le_N
    have hpi_inv_nn : (0 : ℝ) ≤ 1 / Real.pi := by positivity
    have h2pi_nn : (0 : ℝ) ≤ 2 / Real.pi := by positivity
    have hcomb1 :
        (1 / Real.pi) * ∫ u in Real.pi..(Real.pi * (N : ℝ) / 2), |Real.sin u| / u ≤
          (2 / Real.pi ^ 2) * (1 + Real.log (N : ℝ)) := by
      calc
        (1 / Real.pi) * ∫ u in Real.pi..(Real.pi * (N : ℝ) / 2), |Real.sin u| / u
            ≤ (1 / Real.pi) *
                ∫ u in Real.pi..(((M + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| / u :=
              mul_le_mul_of_nonneg_left hextend hpi_inv_nn
        _ ≤ (1 / Real.pi) * ((2 / Real.pi) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left htail_val hpi_inv_nn
        _ ≤ (1 / Real.pi) * ((2 / Real.pi) * (1 + Real.log (M : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm h2pi_nn) hpi_inv_nn
        _ ≤ (1 / Real.pi) * ((2 / Real.pi) * (1 + Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith) h2pi_nn) hpi_inv_nn
        _ = (2 / Real.pi ^ 2) * (1 + Real.log (N : ℝ)) := by ring
    have hfinal :
        2 * (1 + (2 / Real.pi ^ 2 * (1 + Real.log (N : ℝ)) + 1 / 2)) =
          4 / Real.pi ^ 2 * Real.log (N : ℝ) + (3 + 4 / Real.pi ^ 2) := by ring
    linarith

end MATH_AN_AN_0042_Upper

theorem BR.solution : Boundless.Problems.Curated.StrongLittlewoodL1.Upper :=
  ⟨3 + 4 / Real.pi ^ 2, fun N hN => MATH_AN_AN_0042_Upper.l1Norm_Icc_bound N hN⟩
