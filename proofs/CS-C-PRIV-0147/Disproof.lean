import Boundless.Problems.Curated.LtToepCountingFactorization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Boundless.Problems.Curated.LtToepCountingFactorization

/-!
Complete Disproof (`¬ Goal`) of Jacobsen–Fawaz Open Question 1 (NeurIPS 2025)

We prove `¬ Goal` via an elementary radial-Parseval localization argument on a small arc `[0, δ]`:
1. `FactorsCounting l r` implies `(∑ l_k z^k)(∑ r_m z^m) = (1 - z)⁻¹` for `|z| < 1`.
2. For `z = ρ e^{iθ}`, `|1 - ρ e^{iθ}| ≤ (1 - ρ) + θ`, so
   `∫_0^δ |1 - ρ e^{iθ}|⁻¹ dθ ≥ log((1 - ρ + δ) / (1 - ρ))`.
3. By Cauchy–Schwarz on `[0, δ]`,
   `(∫_0^δ |1 - ρ e^{iθ}|⁻¹ dθ)^2 ≤ (∫_0^δ |L(ρ e^{iθ})|^2 dθ) · (∫_0^δ |R(ρ e^{iθ})|^2 dθ)`.
4. By Parseval on `[0, 2π]` and Abel summation,
   `∫_0^δ |L(ρ e^{iθ})|^2 dθ ≤ 2π ∑ l_k^2 ρ^{2k} ≤ 2π (A (log(1/(1-ρ)))^2 + B)`.
5. Splitting `R = R_{<M} + R_{≥M}` yields
   `∫_0^δ |R(ρ e^{iθ})|^2 dθ ≤ 2 δ M C + 4π ∑_{k≥M} r_k^2`,
   which can be made arbitrarily small independently of `ρ`.
6. Letting `ρ → 1⁻` contradicts the quadratic `log^2(1/(1-ρ))` lower bound on the left.
-/

lemma cauchy_prod_eq_one {l r : ℕ → ℝ} (hF : FactorsCounting l r) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), l (n - k) * r k = 1 := by
  have h := hF (n + 1) ⟨n, Nat.lt_succ_self n⟩ ⟨0, Nat.zero_lt_succ n⟩
  simp only [Nat.zero_le, ↓reduceIte] at h
  rw [← h, Fin.sum_univ_eq_sum_range (fun k => ltToep l n k * ltToep r k 0) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [ltToep, hkn]

lemma colNormSq_nonneg (r : ℕ → ℝ) (n : ℕ) : 0 ≤ colNormSq r n :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma rowNormSq_nonneg (l : ℕ → ℝ) (n : ℕ) : 0 ≤ rowNormSq l n :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma summable_r_sq {r : ℕ → ℝ} {C : ℝ} (hC : ∀ n, colNormSq r n ≤ C) :
    Summable (fun k => r k ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) hC

lemma exists_tail_r_sq_lt {r : ℕ → ℝ} {C : ℝ} (hC : ∀ n, colNormSq r n ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∑' k : ℕ, r (k + M) ^ 2 < ε := by
  have hsum := summable_r_sq hC
  have htend := hsum.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun M => (∑' k, r k ^ 2) - ∑ k ∈ Finset.range M, r k ^ 2)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∑' k, r k ^ 2)).sub htend
    rwa [sub_self] at h
  rw [Metric.tendsto_atTop] at hsub
  obtain ⟨M, hM⟩ := hsub ε hε
  refine ⟨M, ?_⟩
  have hM0 := hM M le_rfl
  rw [Real.dist_eq, sub_zero] at hM0
  have hsplit := hsum.sum_add_tsum_nat_add M
  have htail_eq : ∑' k, r (k + M) ^ 2 = (∑' k, r k ^ 2) - ∑ k ∈ Finset.range M, r k ^ 2 := by
    linarith
  rw [htail_eq]
  have hnn : 0 ≤ (∑' k, r k ^ 2) - ∑ k ∈ Finset.range M, r k ^ 2 := by
    rw [← htail_eq]; exact tsum_nonneg (fun _ => sq_nonneg _)
  rwa [abs_of_nonneg hnn] at hM0

lemma log_succ_le (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ n := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  linarith

lemma l_sq_poly_bound {l : ℕ → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ}
    (hN : ∀ n, N ≤ n → rowNormSq l n ≤ c₂ * Real.log n ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, l k ^ 2 ≤ B * ((k : ℝ) + 1) ^ 2 := by
  have hSN : 0 ≤ rowNormSq l N := rowNormSq_nonneg l N
  refine ⟨rowNormSq l N + c₂, by linarith, ?_⟩
  intro k
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  by_cases hk : k + 1 < N
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle : l k ^ 2 ≤ rowNormSq l N :=
      Finset.single_le_sum (fun i _ => sq_nonneg (l i)) hmem
    nlinarith
  · push Not at hk
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle1 : l k ^ 2 ≤ rowNormSq l (k + 1) :=
      Finset.single_le_sum (fun i _ => sq_nonneg (l i)) hmem
    have hle2 := hN (k + 1) hk
    have hlog : Real.log ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      push_cast; linarith [log_succ_le k]
    have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by norm_cast; omega)
    have hsq : Real.log ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith

lemma summable_r_mul_pow {r : ℕ → ℝ} {C : ℝ} (hC : ∀ n, colNormSq r n ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => (r k : ℂ) * z ^ k) := by
  have hbound : ∀ k : ℕ, ‖(r k : ℂ) * z ^ k‖ ≤ Real.sqrt C * ‖z‖ ^ k := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hrk : r k ^ 2 ≤ C := by
      have h1 : r k ^ 2 ≤ colNormSq r (k + 1) :=
        Finset.single_le_sum (fun i _ => sq_nonneg (r i)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact le_trans h1 (hC (k + 1))
    have habs : |r k| ≤ Real.sqrt C := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hrk
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg z) k)
  exact Summable.of_norm_bounded (g := fun k => Real.sqrt C * ‖z‖ ^ k)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (Real.sqrt C))
    hbound

lemma summable_sq_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ρ ^ k) := by
  by_cases hρz : ρ = 0
  · subst hρz
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    let q : ℝ := (1 + ρ) / 2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hratio : 1 < q / ρ := by rw [one_lt_div hρpos]; dsimp [q]; linarith
    have htend : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / (q / ρ) ^ k)
        Filter.atTop (nhds 0) := by
      have hA := tendsto_pow_const_div_const_pow_of_one_lt 2 hratio
      have hshift : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 / (q / ρ) ^ (k + 1))
          Filter.atTop (nhds 0) := hA.comp (Filter.tendsto_add_atTop_nat 1)
      have hmul := hshift.mul_const (q / ρ)
      simp only [zero_mul] at hmul
      refine hmul.congr' (Filter.Eventually.of_forall fun k => ?_)
      push_cast
      have hne : (q / ρ) ≠ 0 := by positivity
      rw [pow_succ (q / ρ) k, ← div_div, div_mul_cancel₀ _ hne]
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨K, hK⟩ := htend 1 one_pos
    have hsum_q : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hsum_q.comp_injective (add_left_injective K))
    have hk := hK (k + K) (Nat.le_add_left K k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    have hdiv : (((k + K : ℕ) : ℝ) + 1) ^ 2 / (q / ρ) ^ (k + K) ≤ 1 := le_of_lt hk
    have hqp_pos : 0 < (q / ρ) ^ (k + K) := by positivity
    have hle1 : (((k + K : ℕ) : ℝ) + 1) ^ 2 ≤ (q / ρ) ^ (k + K) := (div_le_one hqp_pos).mp hdiv
    calc (((k + K : ℕ) : ℝ) + 1) ^ 2 * ρ ^ (k + K)
        ≤ (q / ρ) ^ (k + K) * ρ ^ (k + K) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = q ^ (k + K) := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

lemma summable_l_mul_pow {l : ℕ → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ}
    (hN : ∀ n, N ≤ n → rowNormSq l n ≤ c₂ * Real.log n ^ 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => (l k : ℂ) * z ^ k) := by
  obtain ⟨B, hB0, hB⟩ := l_sq_poly_bound hc₂ hN
  have hsum := (summable_sq_mul_pow (norm_nonneg z) hz).mul_left (Real.sqrt B + 1)
  refine Summable.of_norm_bounded hsum ?_
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have habs : |l k| ≤ Real.sqrt B * ((k : ℝ) + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (l k ^ 2) ≤ Real.sqrt (B * ((k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (hB k)
      _ = Real.sqrt B * Real.sqrt (((k : ℝ) + 1) ^ 2) := Real.sqrt_mul hB0 _
      _ = Real.sqrt B * ((k : ℝ) + 1) := by rw [Real.sqrt_sq (by positivity)]
  have h1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
  have h2 : |l k| ≤ (Real.sqrt B + 1) * ((k : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg B]
  calc |l k| * ‖z‖ ^ k ≤ ((Real.sqrt B + 1) * ((k : ℝ) + 1) ^ 2) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg z) k)
    _ = (Real.sqrt B + 1) * (((k : ℝ) + 1) ^ 2 * ‖z‖ ^ k) := by ring

lemma power_series_factorization {l r : ℕ → ℝ} (hF : FactorsCounting l r)
    {C : ℝ} (hC : ∀ n, colNormSq r n ≤ C)
    {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ}
    (hN : ∀ n, N ≤ n → rowNormSq l n ≤ c₂ * Real.log n ^ 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (l k : ℂ) * z ^ k) * (∑' m : ℕ, (r m : ℂ) * z ^ m) = (1 - z)⁻¹ := by
  have hl := summable_l_mul_pow hc₂ hN hz
  have hr := summable_r_mul_pow hC hz
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hl.norm hr.norm]
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), ((l k : ℂ) * z ^ k) * ((r (n - k) : ℂ) * z ^ (n - k))) = z ^ n := by
    intro n
    have hcongr : ∀ k ∈ Finset.range (n + 1),
        ((l k : ℂ) * z ^ k) * ((r (n - k) : ℂ) * z ^ (n - k)) =
          ((l k * r (n - k) : ℝ) : ℂ) * z ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      push_cast
      calc (l k : ℂ) * z ^ k * ((r (n - k) : ℂ) * z ^ (n - k))
          = (l k : ℂ) * (r (n - k) : ℂ) * (z ^ k * z ^ (n - k)) := by ring
        _ = (l k : ℂ) * (r (n - k) : ℂ) * z ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    have hsum_real : ∑ k ∈ Finset.range (n + 1), l k * r (n - k) = 1 := by
      rw [← cauchy_prod_eq_one hF n, ← Finset.sum_range_reflect (fun k => l k * r (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - 1 - k = n - k := by omega
      have hsub2 : n - (n - k) = k := by omega
      rw [hsub, hsub2]
    have hcast : (∑ k ∈ Finset.range (n + 1), ((l k * r (n - k) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum_real, Complex.ofReal_one]
    rw [hcast, one_mul]
  simp_rw [hterm]
  exact tsum_geometric_of_norm_lt_one hz

lemma norm_one_sub_exp_I_le {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ≤ θ := by
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * θ)).re = 1 - Real.cos θ := by
      simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * θ)).im = -Real.sin θ := by
      simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have htrig := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ θ / 2 := by
    calc |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      _ = θ / 2 := abs_of_nonneg (by linarith)
  have hsq_le : ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ ^ 2 ≤ θ ^ 2 := by
    rw [hsq]
    have h1 : (2 * Real.sin (θ / 2)) ^ 2 = 4 * |Real.sin (θ / 2)| ^ 2 := by
      rw [sq_abs]; ring
    rw [h1]
    nlinarith [abs_nonneg (Real.sin (θ / 2))]
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * θ))]

lemma norm_one_sub_rho_exp_le {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ : 0 ≤ θ) :
    ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖ ≤ (1 - ρ) + θ := by
  have hdecomp : (1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ) =
      ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (1 - Complex.exp (Complex.I * θ)) := by
    push_cast; ring
  rw [hdecomp]
  calc ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (1 - Complex.exp (Complex.I * θ))‖
      ≤ ‖((1 - ρ : ℝ) : ℂ)‖ + ‖(ρ : ℂ) * (1 - Complex.exp (Complex.I * θ))‖ := norm_add_le _ _
    _ = (1 - ρ) + ρ * ‖1 - Complex.exp (Complex.I * θ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0]
    _ ≤ (1 - ρ) + 1 * θ := by
        nlinarith [norm_one_sub_exp_I_le hθ, norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * θ))]
    _ = (1 - ρ) + θ := by ring

lemma arc_integral_inv_lower_bound {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    Real.log ((1 - ρ + δ) / (1 - ρ)) ≤
      ∫ θ in (0 : ℝ)..δ, ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hpos_norm : ∀ θ : ℝ, 0 < ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖ := by
    intro θ
    apply norm_pos_iff.mpr
    intro heq
    have h1 : (1 : ℂ) = (ρ : ℂ) * Complex.exp (Complex.I * θ) := sub_eq_zero.mp heq
    have hnorm := congr_arg norm h1
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    linarith
  have hcont_f : ContinuousOn (fun θ : ℝ => ((1 - ρ) + θ)⁻¹) (Set.uIcc 0 δ) := by
    apply ContinuousOn.inv₀
    · exact (continuous_const.add continuous_id).continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (le_of_lt hδ)] at hθ
      exact ne_of_gt (add_pos_of_pos_of_nonneg h1ρ hθ.1)
  have hcont_g : ContinuousOn (fun θ : ℝ => ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹)
      (Set.uIcc 0 δ) := by
    apply ContinuousOn.inv₀
    · exact (continuous_const.sub (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm.continuousOn
    · intro θ _
      exact ne_of_gt (hpos_norm θ)
  have hle : ∫ θ in (0 : ℝ)..δ, ((1 - ρ) + θ)⁻¹ ≤
      ∫ θ in (0 : ℝ)..δ, ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ := by
    apply intervalIntegral.integral_mono_on (le_of_lt hδ)
      hcont_f.intervalIntegrable hcont_g.intervalIntegrable
    intro θ hθ
    exact inv_anti₀ (hpos_norm θ) (norm_one_sub_rho_exp_le hρ0 (le_of_lt hρ1) hθ.1)
  have hcalc : ∫ θ in (0 : ℝ)..δ, ((1 - ρ) + θ)⁻¹ = Real.log ((1 - ρ + δ) / (1 - ρ)) := by
    have hcomp : ∫ θ in (0 : ℝ)..δ, ((1 - ρ) + θ)⁻¹ =
        ∫ u in (1 - ρ)..(1 - ρ + δ), u⁻¹ := by
      have := intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1 - ρ) (a := 0) (b := δ)
      rwa [add_zero] at this
    rw [hcomp, integral_inv_of_pos h1ρ (by linarith)]
  linarith

lemma integral_exp_mul_conj_exp (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (j : ℂ) * θ) * star (Complex.exp (Complex.I * (k : ℂ) * θ)) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
  have hsimp : ∀ θ : ℝ,
      Complex.exp (Complex.I * (j : ℂ) * θ) * star (Complex.exp (Complex.I * (k : ℂ) * θ)) =
        Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * θ) := by
    intro θ
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_natCast, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hsimp]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast; rfl
  · simp only [hjk, ↓reduceIte]
    set c : ℂ := Complex.I * ((j : ℤ) - (k : ℤ) : ℂ)
    have hc_ne : c ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      intro h0
      have h1 : ((j : ℤ) : ℂ) = ((k : ℤ) : ℂ) := sub_eq_zero.mp h0
      exact hjk (Int.ofNat.inj (Int.cast_injective h1))
    have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * θ) =
        (Complex.exp (c * (2 * Real.pi)) - Complex.exp (c * 0)) / c := by
      have := integral_exp_mul_complex hc_ne (a := (0 : ℝ)) (b := 2 * Real.pi)
      simpa using this
    rw [hftc]
    have hper : Complex.exp (c * (2 * Real.pi)) = 1 := by
      have harg : c * (2 * Real.pi) = (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) - (k : ℤ))
    rw [hper, mul_zero, Complex.exp_zero, sub_self, zero_div]

lemma continuous_exp_I_mul : Continuous (fun θ : ℝ => Complex.exp (Complex.I * θ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma continuous_power_term (c : ℝ) (ρ : ℝ) (k : ℕ) :
    Continuous (fun θ : ℝ => (c : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k) :=
  continuous_const.mul ((continuous_const.mul continuous_exp_I_mul).pow k)

lemma continuous_finset_sum' {ι : Type*} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum_complex s a b f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma parseval_finset_sum (a : ℕ → ℝ) (N : ℕ) (ρ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ k ∈ Finset.range N, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.range N, a k ^ 2 * ρ ^ (2 * k) := by
  have hnorm_sq : ∀ θ : ℝ,
      ((‖∑ k ∈ Finset.range N, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((a j * a k * ρ ^ (j + k) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (j : ℂ) * θ) * star (Complex.exp (Complex.I * (k : ℂ) * θ))) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        map_mul, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_ofReal]
    have hj : (j : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (j : ℂ) * (θ : ℂ) := by ring
    have hk : (k : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (k : ℂ) * (θ : ℂ) := by ring
    rw [hj, hk, ← RCLike.star_def]
    push_cast
    rw [pow_add]
    ring
  have hcast : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ k ∈ Finset.range N, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ k ∈ Finset.range N, a k ^ 2 * ρ ^ (2 * k) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_sq]
    rw [integral_finset_sum_complex]
    · trans ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          ((a j * a k * ρ ^ (j + k) : ℝ) : ℂ) *
            (if j = k then (2 * Real.pi : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_finset_sum_complex]
        · apply Finset.sum_congr rfl
          intro k _
          rw [intervalIntegral.integral_const_mul, integral_exp_mul_conj_exp]
        · intro k _
          refine (continuous_const.mul ((Complex.continuous_exp.comp
            ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
            (continuous_star.comp (Complex.continuous_exp.comp
            ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))))).intervalIntegrable _ _
      · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range.mp hj, ↓reduceIte]; rw [two_mul, pow_add, sq]
        ring
    · intro j _
      refine (continuous_finset_sum' _ _ fun k _ => continuous_const.mul ((Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).mul
        (continuous_star.comp (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))))).intervalIntegrable _ _
  exact Complex.ofReal_injective hcast

lemma parseval_tsum {a : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (habs : Summable (fun k : ℕ => |a k| * ρ ^ k)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' k : ℕ, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ ^ 2 =
      2 * Real.pi * ∑' k : ℕ, a k ^ 2 * ρ ^ (2 * k) := by
  have hsq_sum : Summable (fun k : ℕ => a k ^ 2 * ρ ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (habs.mul_left (∑' j, |a j| * ρ ^ j))
    have hle : |a k| * ρ ^ k ≤ ∑' j, |a j| * ρ ^ j :=
      habs.le_tsum k (fun _ _ => by positivity)
    calc a k ^ 2 * ρ ^ (2 * k) = |a k| ^ 2 * (ρ ^ k * ρ ^ k) := by
          rw [← sq_abs (a k), two_mul, pow_add]
      _ = (|a k| * ρ ^ k) * (|a k| * ρ ^ k) := by ring
      _ ≤ (∑' j, |a j| * ρ ^ j) * (|a k| * ρ ^ k) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  set F : ℕ → ℝ → ℂ := fun N θ =>
    ∑ k ∈ Finset.range N, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k
  set f : ℝ → ℂ := fun θ =>
    ∑' k : ℕ, (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k
  have hterm_norm : ∀ k (θ : ℝ),
      ‖(a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ = |a k| * ρ ^ k := by
    intro k θ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_c : ∀ θ : ℝ, Summable (fun k : ℕ => (a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k) :=
    fun θ => Summable.of_norm (habs.congr fun k => (hterm_norm k θ).symm)
  have hF_unif : TendstoUniformly F f Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend := habs.hasSum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun N => (∑' k, |a k| * ρ ^ k) - ∑ k ∈ Finset.range N, |a k| * ρ ^ k)
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := ∑' k, |a k| * ρ ^ k)).sub htend
      rwa [sub_self] at h
    rw [Metric.tendsto_atTop] at hsub
    obtain ⟨N0, hN0⟩ := hsub ε hε
    refine Filter.eventually_atTop.mpr ⟨N0, fun N hN θ => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hdiff : F N θ - f θ = - ∑' k : ℕ, (a (k + N) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + N) := by
      have hsplit := (hsum_c θ).sum_add_tsum_nat_add N
      dsimp [F, f]
      linear_combination hsplit
    rw [hdiff, norm_neg]
    have hshift_norm : Summable (fun k : ℕ => ‖(a (k + N) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + N)‖) :=
      (hsum_c θ).norm.comp_injective (add_left_injective N)
    have hsplit_abs := habs.sum_add_tsum_nat_add N
    calc ‖∑' k : ℕ, (a (k + N) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + N)‖
        ≤ ∑' k : ℕ, ‖(a (k + N) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + N)‖ :=
          norm_tsum_le_tsum_norm hshift_norm
      _ = ∑' k : ℕ, |a (k + N)| * ρ ^ (k + N) := by simp_rw [hterm_norm]
      _ = (∑' k, |a k| * ρ ^ k) - ∑ k ∈ Finset.range N, |a k| * ρ ^ k := by linarith
      _ < ε := by
          have h := hN0 N hN
          rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
          · exact h
          · have hnn : 0 ≤ ∑' k, |a (k + N)| * ρ ^ (k + N) := tsum_nonneg (fun _ => by positivity)
            linarith
  have hnorm_unif : TendstoUniformly (fun N θ => ‖F N θ‖ ^ 2) (fun θ => ‖f θ‖ ^ 2) Filter.atTop := by
    have hM : ∀ N θ, ‖F N θ‖ ≤ ∑' k, |a k| * ρ ^ k := by
      intro N θ
      calc ‖F N θ‖ ≤ ∑ k ∈ Finset.range N, ‖(a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, |a k| * ρ ^ k := by simp_rw [hterm_norm]
        _ ≤ ∑' k, |a k| * ρ ^ k := habs.sum_le_tsum _ (fun _ _ => by positivity)
    have hfM : ∀ θ, ‖f θ‖ ≤ ∑' k, |a k| * ρ ^ k := by
      intro θ
      calc ‖f θ‖ ≤ ∑' k, ‖(a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
            norm_tsum_le_tsum_norm (hsum_c θ).norm
        _ = ∑' k, |a k| * ρ ^ k := by simp_rw [hterm_norm]
    let S := ∑' k, |a k| * ρ ^ k
    rw [Metric.tendstoUniformly_iff] at hF_unif ⊢
    intro ε hε
    have hS0 : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
    filter_upwards [hF_unif (ε / (2 * S + 1)) (by positivity)] with N hN θ
    rw [Real.dist_eq]
    have hdiff : ‖f θ‖ ^ 2 - ‖F N θ‖ ^ 2 = (‖f θ‖ - ‖F N θ‖) * (‖f θ‖ + ‖F N θ‖) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f θ‖ + ‖F N θ‖)]
    have h1 : |‖f θ‖ - ‖F N θ‖| ≤ ‖f θ - F N θ‖ := abs_norm_sub_norm_le _ _
    have h2 : ‖f θ - F N θ‖ < ε / (2 * S + 1) := by simpa [dist_eq_norm] using hN θ
    have h3 : ‖f θ‖ + ‖F N θ‖ ≤ 2 * S := by dsimp [S]; linarith [hfM θ, hM N θ]
    calc |‖f θ‖ - ‖F N θ‖| * (‖f θ‖ + ‖F N θ‖)
        ≤ (ε / (2 * S + 1)) * (2 * S) := mul_le_mul (le_of_lt (lt_of_le_of_lt h1 h2)) h3 (by positivity) (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * S + 1)]
          have hlt : 2 * S < 2 * S + 1 := by linarith
          exact mul_lt_mul_of_pos_left hlt hε
  have hint_tend : Filter.Tendsto
      (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F N θ‖ ^ 2)
      Filter.atTop (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (∑' k, |a k| * ρ ^ k) ^ 2)
    · exact Filter.Eventually.of_forall fun N => (by
        have hcont : Continuous (fun θ : ℝ => ‖F N θ‖ ^ 2) := (continuous_finset_sum' _ _ fun k _ => continuous_power_term (a k) ρ k).norm.pow 2
        exact hcont.aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖F N θ‖ ≤ ∑' k, |a k| * ρ ^ k := by
          calc ‖F N θ‖ ≤ ∑ k ∈ Finset.range N, ‖(a k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ :=
                norm_sum_le _ _
            _ = ∑ k ∈ Finset.range N, |a k| * ρ ^ k := by simp_rw [hterm_norm]
            _ ≤ ∑' k, |a k| * ρ ^ k := habs.sum_le_tsum _ (fun _ _ => by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ => hnorm_unif.tendsto_at θ
  have hrhs_tend : Filter.Tendsto
      (fun N => 2 * Real.pi * ∑ k ∈ Finset.range N, a k ^ 2 * ρ ^ (2 * k))
      Filter.atTop (nhds (2 * Real.pi * ∑' k : ℕ, a k ^ 2 * ρ ^ (2 * k))) :=
    hsq_sum.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
  have heq_fn : (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F N θ‖ ^ 2) =
      (fun N => 2 * Real.pi * ∑ k ∈ Finset.range N, a k ^ 2 * ρ ^ (2 * k)) := by
    ext N; exact parseval_finset_sum a N ρ
  rw [heq_fn] at hint_tend
  exact tendsto_nhds_unique hint_tend hrhs_tend

lemma tsum_succ_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n ≤ 2 / (1 - q) ^ 3 := by
  have h1q : 0 < 1 - q := by linarith
  have hne : 1 - q ≠ 0 := ne_of_gt h1q
  have hgeom : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * q ^ n) := summable_sq_mul_pow hq0 hq1
  have hsum1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum2
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq0 n)
  have hsum_n : Summable (fun n : ℕ => (n : ℝ) * q ^ n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0 n)) hsum1
  have hS1 : (1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n) = (1 - q)⁻¹ := by
    have hshift : q * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n) = ∑' n : ℕ, (n : ℝ) * q ^ n := by
      rw [← tsum_mul_left, hsum_n.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      congr 1; ext n; push_cast; rw [pow_succ]; ring
    have hsub : (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n) - (∑' n : ℕ, (n : ℝ) * q ^ n) = ∑' n : ℕ, q ^ n := by
      rw [← hsum1.tsum_sub hsum_n]
      congr 1; ext n; ring
    rw [hgeom] at hsub
    linarith
  have hS1_val : ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n = (1 - q)⁻¹ * (1 - q)⁻¹ := by
    calc ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n
        = (1 - q)⁻¹ * ((1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = (1 - q)⁻¹ * (1 - q)⁻¹ := by rw [hS1]
  have hsum_n2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * q ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum2
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq0 n)
  have hS2 : (1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) =
      2 * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n) - (∑' n : ℕ, q ^ n) := by
    have hshift2 : q * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) = ∑' n : ℕ, (n : ℝ) ^ 2 * q ^ n := by
      rw [← tsum_mul_left, hsum_n2.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add]
      congr 1; ext n; push_cast; rw [pow_succ]; ring
    have hsub2 : (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) - (∑' n : ℕ, (n : ℝ) ^ 2 * q ^ n) =
        2 * (∑' n : ℕ, ((n : ℝ) + 1) * q ^ n) - (∑' n : ℕ, q ^ n) := by
      rw [← hsum2.tsum_sub hsum_n2, ← tsum_mul_left,
          ← (hsum1.mul_left 2).tsum_sub (summable_geometric_of_lt_one hq0 hq1)]
      congr 1; ext n; ring
    linarith
  have hval : ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n =
      (2 * ((1 - q)⁻¹ * (1 - q)⁻¹) - (1 - q)⁻¹) / (1 - q) := by
    rw [eq_div_iff hne, mul_comm, hS2, hS1_val, hgeom]
  rw [hval, div_le_div_iff₀ h1q (pow_pos h1q 3)]
  have hinv : (1 - q)⁻¹ * (1 - q) = 1 := inv_mul_cancel₀ hne
  have hinv2 : (1 - q)⁻¹ * (1 - q)⁻¹ * (1 - q) ^ 3 = 1 - q := by
    calc (1 - q)⁻¹ * (1 - q)⁻¹ * (1 - q) ^ 3
        = ((1 - q)⁻¹ * (1 - q)) * ((1 - q)⁻¹ * (1 - q)) * (1 - q) := by ring
      _ = 1 - q := by rw [hinv]; ring
  have hinv1 : (1 - q)⁻¹ * (1 - q) ^ 3 = (1 - q) ^ 2 := by
    calc (1 - q)⁻¹ * (1 - q) ^ 3 = ((1 - q)⁻¹ * (1 - q)) * (1 - q) ^ 2 := by ring
      _ = (1 - q) ^ 2 := by rw [hinv, one_mul]
  nlinarith [sq_nonneg (1 - q)]

lemma abel_bound_l_sq {l : ℕ → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) {N : ℕ}
    (hN : ∀ n, N ≤ n → rowNormSq l n ≤ c₂ * Real.log n ^ 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ < 1 →
      ∑' k : ℕ, l k ^ 2 * ρ ^ (2 * k) ≤ A * Real.log (1 / (1 - ρ)) ^ 2 + B := by
  let S0 : ℝ := rowNormSq l N
  have hS0 : 0 ≤ S0 := rowNormSq_nonneg l N
  refine ⟨12 * c₂, S0 + 48 * c₂ + 1, by positivity, by linarith, ?_⟩
  intro ρ hρhalf hρ1
  have h1ρ : 0 < 1 - ρ := by linarith
  let q : ℝ := ρ ^ 2
  have hq0 : 0 ≤ q := sq_nonneg ρ
  have hq1 : q < 1 := by dsimp [q]; nlinarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨B0, hB0, hB0_le⟩ := l_sq_poly_bound hc₂ hN
  have hsum_lq : Summable (fun k : ℕ => l k ^ 2 * q ^ k) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_sq_mul_pow hq0 hq1).mul_left B0)
    calc l k ^ 2 * q ^ k ≤ (B0 * ((k : ℝ) + 1) ^ 2) * q ^ k :=
          mul_le_mul_of_nonneg_right (hB0_le k) (pow_nonneg hq0 k)
      _ = B0 * (((k : ℝ) + 1) ^ 2 * q ^ k) := by ring
  have hrow_poly : ∀ n : ℕ, rowNormSq l (n + 1) ≤ (S0 + c₂) * ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    by_cases hn : n + 1 < N
    · have hle : rowNormSq l (n + 1) ≤ S0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hn)) (fun _ _ _ => sq_nonneg _)
      nlinarith
    · push Not at hn
      have hle := hN (n + 1) hn
      have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        push_cast; linarith [log_succ_le n]
      have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
      have hsq : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
  have hsum_row : Summable (fun n : ℕ => rowNormSq l (n + 1) * q ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (rowNormSq_nonneg l (n + 1)) (pow_nonneg hq0 n))
      (fun n => ?_) ((summable_sq_mul_pow hq0 hq1).mul_left (S0 + c₂))
    calc rowNormSq l (n + 1) * q ^ n ≤ ((S0 + c₂) * ((n : ℝ) + 1) ^ 2) * q ^ n :=
          mul_le_mul_of_nonneg_right (hrow_poly n) (pow_nonneg hq0 n)
      _ = (S0 + c₂) * (((n : ℝ) + 1) ^ 2 * q ^ n) := by ring
  have habel : ∑' k : ℕ, l k ^ 2 * q ^ k = (1 - q) * ∑' n : ℕ, rowNormSq l (n + 1) * q ^ n := by
    have hprefix : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, l k ^ 2 * q ^ k =
          (1 - q) * (∑ n ∈ Finset.range M, rowNormSq l (n + 1) * q ^ n) +
            rowNormSq l M * q ^ M := by
      intro M
      induction M with
      | zero => simp [rowNormSq]
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hstep : rowNormSq l (M + 1) = rowNormSq l M + l M ^ 2 := by
          simp [rowNormSq, Finset.sum_range_succ]
        rw [hstep, pow_succ]
        ring
    have hrem : Filter.Tendsto (fun M : ℕ => rowNormSq l M * q ^ M) Filter.atTop (nhds 0) := by
      have hsum_m : Summable (fun M : ℕ => rowNormSq l M * q ^ M) := by
        refine Summable.of_nonneg_of_le (fun M => mul_nonneg (rowNormSq_nonneg l M) (pow_nonneg hq0 M))
          (fun M => ?_) hsum_row
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M)) (fun _ _ _ => sq_nonneg _))
          (pow_nonneg hq0 M)
      exact hsum_m.tendsto_atTop_zero
    have hlhs := hsum_lq.hasSum.tendsto_sum_nat
    have hrhs := (hsum_row.hasSum.tendsto_sum_nat.const_mul (1 - q)).add hrem
    simp only [add_zero] at hrhs
    have heq_f : (fun M => ∑ k ∈ Finset.range M, l k ^ 2 * q ^ k) =
        (fun M => (1 - q) * (∑ n ∈ Finset.range M, rowNormSq l (n + 1) * q ^ n) + rowNormSq l M * q ^ M) :=
      funext hprefix
    rw [heq_f] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hpow : (fun k : ℕ => l k ^ 2 * ρ ^ (2 * k)) = (fun k : ℕ => l k ^ 2 * q ^ k) := by
    ext k; rw [pow_mul]
  rw [hpow, habel]
  let L : ℝ := 1 / (1 - ρ)
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hpt : ∀ n : ℕ,
      rowNormSq l (n + 1) ≤ S0 + 2 * c₂ * Real.log L ^ 2 + (2 * c₂ / L ^ 2) * ((n : ℝ) + 1) ^ 2 := by
    intro n
    by_cases hn : n + 1 < N
    · have hle : rowNormSq l (n + 1) ≤ S0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hn)) (fun _ _ _ => sq_nonneg _)
      have hnn : 0 ≤ 2 * c₂ * Real.log L ^ 2 + (2 * c₂ / L ^ 2) * ((n : ℝ) + 1) ^ 2 := by positivity
      linarith
    · push Not at hn
      have hle := hN (n + 1) hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_eq : Real.log ((n + 1 : ℕ) : ℝ) = Real.log L + Real.log (((n + 1 : ℕ) : ℝ) / L) := by
        rw [← Real.log_mul (ne_of_gt hLpos) (ne_of_gt (div_pos hn1_pos hLpos)),
            mul_div_cancel₀ _ (ne_of_gt hLpos)]
      have hlog_div : Real.log (((n + 1 : ℕ) : ℝ) / L) ≤ ((n + 1 : ℕ) : ℝ) / L := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hn1_pos hLpos)]
      have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log L + ((n : ℝ) + 1) / L := by
        rw [hlog_eq]; push_cast at hlog_div ⊢; linarith
      have hsq : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 ≤
          2 * Real.log L ^ 2 + 2 * (((n : ℝ) + 1) / L) ^ 2 := by
        have h1 : Real.log ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.log L + ((n : ℝ) + 1) / L) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        nlinarith [sq_nonneg (Real.log L - ((n : ℝ) + 1) / L)]
      have hdiv_sq : 2 * c₂ * (((n : ℝ) + 1) / L) ^ 2 = (2 * c₂ / L ^ 2) * ((n : ℝ) + 1) ^ 2 := by ring
      nlinarith
  have hsum_const : Summable (fun n : ℕ => (S0 + 2 * c₂ * Real.log L ^ 2) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum_quad : Summable (fun n : ℕ => (2 * c₂ / L ^ 2) * (((n : ℝ) + 1) ^ 2 * q ^ n)) :=
    (summable_sq_mul_pow hq0 hq1).mul_left _
  have htsum_le : ∑' n : ℕ, rowNormSq l (n + 1) * q ^ n ≤
      (S0 + 2 * c₂ * Real.log L ^ 2) * (∑' n : ℕ, q ^ n) +
        (2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) := by
    calc ∑' n : ℕ, rowNormSq l (n + 1) * q ^ n
        ≤ ∑' n : ℕ, ((S0 + 2 * c₂ * Real.log L ^ 2) * q ^ n +
            (2 * c₂ / L ^ 2) * (((n : ℝ) + 1) ^ 2 * q ^ n)) := by
          apply Summable.tsum_le_tsum _ hsum_row (hsum_const.add hsum_quad)
          intro n
          have := mul_le_mul_of_nonneg_right (hpt n) (pow_nonneg hq0 n)
          linarith
      _ = (∑' n : ℕ, (S0 + 2 * c₂ * Real.log L ^ 2) * q ^ n) +
          (∑' n : ℕ, (2 * c₂ / L ^ 2) * (((n : ℝ) + 1) ^ 2 * q ^ n)) :=
          Summable.tsum_add hsum_const hsum_quad
      _ = (S0 + 2 * c₂ * Real.log L ^ 2) * (∑' n : ℕ, q ^ n) +
          (2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) := by
          rw [tsum_mul_left, tsum_mul_left]
  have hgeom : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  have h1q_ge : 1 - ρ ≤ 1 - q := by dsimp [q]; nlinarith
  have hquad_term : (1 - q) * ((2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n)) ≤ 4 * c₂ := by
    have h1 : (1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) ≤ 2 / (1 - q) ^ 2 := by
      calc (1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n)
          ≤ (1 - q) * (2 / (1 - q) ^ 3) :=
            mul_le_mul_of_nonneg_left (tsum_succ_sq_mul_pow_le hq0 hq1) (le_of_lt h1q)
        _ = 2 / (1 - q) ^ 2 := by field_simp [ne_of_gt h1q]
    have h2 : 2 / (1 - q) ^ 2 ≤ 2 * L ^ 2 := by
      dsimp [L]
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h1ρ 2)
        (pow_le_pow_left₀ (le_of_lt h1ρ) h1q_ge 2)
    have h3 : (1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n) ≤ 2 * L ^ 2 := le_trans h1 h2
    calc (1 - q) * ((2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n))
        = (2 * c₂ / L ^ 2) * ((1 - q) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n)) := by ring
      _ ≤ (2 * c₂ / L ^ 2) * (2 * L ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * c₂ := by field_simp [ne_of_gt hLpos]; ring
  calc (1 - q) * ∑' n : ℕ, rowNormSq l (n + 1) * q ^ n
      ≤ (1 - q) * ((S0 + 2 * c₂ * Real.log L ^ 2) * (1 - q)⁻¹ +
          (2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n)) := by
        rw [← hgeom]; exact mul_le_mul_of_nonneg_left htsum_le (le_of_lt h1q)
    _ = (S0 + 2 * c₂ * Real.log L ^ 2) +
        (1 - q) * ((2 * c₂ / L ^ 2) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ n)) := by
        rw [mul_add]; congr 1; field_simp [ne_of_gt h1q]
    _ ≤ (S0 + 2 * c₂ * Real.log L ^ 2) + 4 * c₂ := by linarith
    _ ≤ 12 * c₂ * Real.log L ^ 2 + (S0 + 48 * c₂ + 1) := by nlinarith [sq_nonneg (Real.log L)]

/-- Elementary Cauchy–Schwarz inequality for continuous real-valued functions on `[0, δ]`. -/
lemma cauchy_schwarz_interval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ θ in (0 : ℝ)..δ, f θ * g θ) ^ 2 ≤
      (∫ θ in (0 : ℝ)..δ, f θ ^ 2) * (∫ θ in (0 : ℝ)..δ, g θ ^ 2) := by
  set IL := ∫ θ in (0 : ℝ)..δ, f θ ^ 2
  set IR := ∫ θ in (0 : ℝ)..δ, g θ ^ 2
  set IM := ∫ θ in (0 : ℝ)..δ, f θ * g θ
  have hIL0 : 0 ≤ IL := intervalIntegral.integral_nonneg hδ (fun _ _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * IL - 2 * t * IM + IR := by
    intro t
    have hint : 0 ≤ ∫ θ in (0 : ℝ)..δ, (t * f θ - g θ) ^ 2 :=
      intervalIntegral.integral_nonneg hδ (fun _ _ => sq_nonneg _)
    have hexp : ∫ θ in (0 : ℝ)..δ, (t * f θ - g θ) ^ 2 = t ^ 2 * IL - 2 * t * IM + IR := by
      have h1 : (fun θ => (t * f θ - g θ) ^ 2) =
          (fun θ => (t ^ 2 * f θ ^ 2 - 2 * t * (f θ * g θ)) + g θ ^ 2) := by ext θ; ring
      rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_sub,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
      · exact (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
      · exact ((continuous_const.mul (hf.pow 2)).sub (continuous_const.mul (hf.mul hg))).intervalIntegrable _ _
      · exact (hg.pow 2).intervalIntegrable _ _
    linarith
  by_cases hILz : IL = 0
  · by_contra hlt
    push Not at hlt
    rw [hILz, zero_mul] at hlt
    have hIM_ne : IM ≠ 0 := by intro h; rw [h] at hlt; linarith
    have h3 := hquad ((IR + 1) / (2 * IM))
    rw [hILz, mul_zero, zero_sub] at h3
    have h4 : 2 * ((IR + 1) / (2 * IM)) * IM = IR + 1 := by field_simp [hIM_ne]
    linarith
  · have hILpos : 0 < IL := lt_of_le_of_ne hIL0 (Ne.symm hILz)
    have h := hquad (IM / IL)
    have hmul := mul_nonneg h (le_of_lt hILpos)
    have hsimp : ((IM / IL) ^ 2 * IL - 2 * (IM / IL) * IM + IR) * IL = IL * IR - IM ^ 2 := by
      field_simp [ne_of_gt hILpos]; ring
    linarith

/-- Subinterval monotonicity for nonnegative continuous functions on `[0, 2π]`. -/
lemma integral_arc_le_full {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ θ, 0 ≤ f θ)
    {δ : ℝ} (hδ : δ ≤ 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..δ, f θ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := δ) (c := 2 * Real.pi)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have htail : 0 ≤ ∫ θ in δ..(2 * Real.pi), f θ :=
    intervalIntegral.integral_nonneg hδ (fun θ _ => hnn θ)
  linarith

/-- Head contribution to the small-arc `L^2` bound for `R(ρ e^{iθ})`. -/
lemma arc_Rhead_sq_le {r : ℕ → ℝ} {C ε δ ρ : ℝ} {M : ℕ}
    (hC : ∀ n, colNormSq r n ≤ C)
    (hδ_pos : 0 < δ)
    (hδ_head : 2 * δ * ((M : ℝ) * C) ≤ ε / 2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..δ,
      2 * ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 ≤ ε / 2 := by
  have hRhead_cont : Continuous (fun θ : ℝ =>
      ∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) :=
    continuous_finset_sum' _ _ fun m _ => continuous_power_term (r m) ρ m
  have hhead_pt : ∀ θ : ℝ,
      ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 ≤ (M : ℝ) * C := by
    intro θ
    have h1 : ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ≤
        ∑ m ∈ Finset.range M, |r m| := by
      calc ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖
          ≤ ∑ m ∈ Finset.range M, ‖(r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ :=
            norm_sum_le _ _
        _ = ∑ m ∈ Finset.range M, |r m| * ρ ^ m := by
            apply Finset.sum_congr rfl; intro m _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
                Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ ∑ m ∈ Finset.range M, |r m| := by
            apply Finset.sum_le_sum; intro m _
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hρ0 (le_of_lt hρ1))
    have hcs : (∑ m ∈ Finset.range M, |r m|) ^ 2 ≤ (M : ℝ) * ∑ m ∈ Finset.range M, r m ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun _ => (1 : ℝ)) (fun m => |r m|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        sq_abs] at h
      exact h
    calc ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2
        ≤ (∑ m ∈ Finset.range M, |r m|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (M : ℝ) * ∑ m ∈ Finset.range M, r m ^ 2 := hcs
      _ ≤ (M : ℝ) * C := mul_le_mul_of_nonneg_left (hC M) (Nat.cast_nonneg M)
  calc ∫ θ in (0 : ℝ)..δ,
        2 * ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2
      ≤ ∫ _ in (0 : ℝ)..δ, (2 * ((M : ℝ) * C)) := by
        apply intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
          ((continuous_const.mul (hRhead_cont.norm.pow 2)).intervalIntegrable _ _)
          intervalIntegrable_const
        intro θ _; exact mul_le_mul_of_nonneg_left (hhead_pt θ) (by norm_num : (0 : ℝ) ≤ 2)
    _ = (δ - 0) • (2 * ((M : ℝ) * C)) := intervalIntegral.integral_const _
    _ = 2 * δ * ((M : ℝ) * C) := by rw [sub_zero, smul_eq_mul]; ring
    _ ≤ ε / 2 := hδ_head

/-- Tail contribution to the small-arc `L^2` bound for `R(ρ e^{iθ})`. -/
lemma arc_Rtail_sq_le {r : ℕ → ℝ} {C ε δ ρ : ℝ} {M : ℕ}
    (hC : ∀ n, colNormSq r n ≤ C)
    (hM : ∑' k : ℕ, r (k + M) ^ 2 < ε / (8 * Real.pi))
    (hδ_le_2pi : δ ≤ 2 * Real.pi)
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hr_abs : Summable (fun m : ℕ => |r m| * ρ ^ m))
    (hRtail_cont : Continuous (fun θ : ℝ =>
      ∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M))) :
    ∫ θ in (0 : ℝ)..δ,
      2 * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2 ≤ ε / 2 := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ_pos
  have htail_norm : ∀ θ : ℝ,
      ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ =
      ρ ^ M * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ := by
    intro θ
    have hfac : (∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)) =
        ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ M *
        ∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k; rw [pow_add]; ring
    rw [hfac, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hr_shift_abs : Summable (fun k : ℕ => |r (k + M)| * ρ ^ k) := by
    have h := hr_abs.comp_injective (add_left_injective M)
    have hne : ρ ^ M ≠ 0 := ne_of_gt (pow_pos hρ_pos M)
    refine (h.mul_left (ρ ^ M)⁻¹).congr fun k => ?_
    dsimp [Function.comp]
    rw [pow_add]
    calc (ρ ^ M)⁻¹ * (|r (k + M)| * (ρ ^ k * ρ ^ M))
        = (|r (k + M)| * ρ ^ k) * ((ρ ^ M)⁻¹ * ρ ^ M) := by ring
      _ = |r (k + M)| * ρ ^ k := by rw [inv_mul_cancel₀ hne, mul_one]
  have hsub := integral_arc_le_full
    (f := fun θ => ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2)
    (hRtail_cont.norm.pow 2) (fun _ => sq_nonneg _) hδ_le_2pi
  have hparseval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2 =
      ρ ^ (2 * M) * (2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k)) := by
    have hsq : ∀ θ : ℝ,
        ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2 =
        ρ ^ (2 * M) * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k‖ ^ 2 := by
      intro θ; rw [htail_norm θ, mul_pow, ← pow_mul, mul_comm M 2]
    simp_rw [hsq]
    rw [intervalIntegral.integral_const_mul, parseval_tsum hρ0 hr_shift_abs]
  have htsum_le : ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k) ≤ ∑' k : ℕ, r (k + M) ^ 2 := by
    have hsum_shift : Summable (fun k : ℕ => r (k + M) ^ 2) :=
      (summable_r_sq hC).comp_injective (add_left_injective M)
    apply Summable.tsum_le_tsum _ _ hsum_shift
    · intro k; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ0 (le_of_lt hρ1))
    · exact Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hρ0 (le_of_lt hρ1))) hsum_shift
  have hle_tail : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2 ≤
      2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 := by
    rw [hparseval]
    have hρ2M : ρ ^ (2 * M) ≤ 1 := pow_le_one₀ hρ0 (le_of_lt hρ1)
    have hnn : 0 ≤ 2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k) :=
      mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
    calc ρ ^ (2 * M) * (2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k))
        ≤ 1 * (2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_right hρ2M hnn
      _ = 2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 * ρ ^ (2 * k) := one_mul _
      _ ≤ 2 * Real.pi * ∑' k : ℕ, r (k + M) ^ 2 :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
  rw [intervalIntegral.integral_const_mul]
  have h4pi : 4 * Real.pi * (∑' k : ℕ, r (k + M) ^ 2) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hM (by positivity : (0 : ℝ) < 4 * Real.pi)
    have hrhs : 4 * Real.pi * (ε / (8 * Real.pi)) = ε / 2 := by
      field_simp [ne_of_gt Real.pi_pos]; ring
    linarith
  linarith

/-- Uniform small-arc `L^2` bound for `R(ρ e^{iθ})` by splitting at `M`. -/
lemma arc_R_sq_le {r : ℕ → ℝ} {C ε δ ρ : ℝ} {M : ℕ}
    (hC : ∀ n, colNormSq r n ≤ C)
    (hM : ∑' k : ℕ, r (k + M) ^ 2 < ε / (8 * Real.pi))
    (hδ_pos : 0 < δ) (hδ_le_2pi : δ ≤ 2 * Real.pi)
    (hδ_head : 2 * δ * ((M : ℝ) * C) ≤ ε / 2)
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..δ, ‖∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 ≤ ε := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ_pos
  have hr_abs : Summable (fun m : ℕ => |r m| * ρ ^ m) := by
    have h := (summable_r_mul_pow hC (z := (ρ : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1)).norm
    refine h.congr fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
  have hR_cont : Continuous (fun θ : ℝ => ∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) := by
    apply continuous_tsum (u := fun m => |r m| * ρ ^ m)
    · intro m; exact continuous_power_term (r m) ρ m
    · exact hr_abs
    · intro m θ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsplit : ∀ θ : ℝ,
      (∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) =
      (∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) +
      (∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)) := by
    intro θ
    have hsum_c : Summable (fun m : ℕ => (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) := by
      refine Summable.of_norm (hr_abs.congr fun m => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hsum_c.sum_add_tsum_nat_add M).symm
  have hRhead_cont : Continuous (fun θ : ℝ =>
      ∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) :=
    continuous_finset_sum' _ _ fun m _ => continuous_power_term (r m) ρ m
  have hRtail_cont : Continuous (fun θ : ℝ =>
      ∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)) := by
    have h : (fun θ : ℝ => ∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)) =
        fun θ : ℝ => (∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) -
          (∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m) := by
      ext θ; linear_combination -(hsplit θ)
    rw [h]; exact hR_cont.sub hRhead_cont
  have hpt_R : ∀ θ : ℝ,
      ‖∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 ≤
      2 * ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 +
      2 * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2 := by
    intro θ
    rw [hsplit θ]
    set a := ∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m
    set b := ∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hint_head := arc_Rhead_sq_le hC hδ_pos hδ_head hρ0 hρ1
  have hint_tail := arc_Rtail_sq_le hC hM hδ_le_2pi hρ_pos hρ1 hr_abs hRtail_cont
  calc ∫ θ in (0 : ℝ)..δ, ‖∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2
      ≤ ∫ θ in (0 : ℝ)..δ,
          (2 * ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2 +
           2 * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
          ((hR_cont.norm.pow 2).intervalIntegrable _ _)
          (((continuous_const.mul (hRhead_cont.norm.pow 2)).add
            (continuous_const.mul (hRtail_cont.norm.pow 2))).intervalIntegrable _ _)
        intro θ _; exact hpt_R θ
    _ = (∫ θ in (0 : ℝ)..δ, 2 * ‖∑ m ∈ Finset.range M, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m‖ ^ 2) +
        (∫ θ in (0 : ℝ)..δ, 2 * ‖∑' k : ℕ, (r (k + M) : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + M)‖ ^ 2) :=
        intervalIntegral.integral_add
          ((continuous_const.mul (hRhead_cont.norm.pow 2)).intervalIntegrable _ _)
          ((continuous_const.mul (hRtail_cont.norm.pow 2)).intervalIntegrable _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add hint_head hint_tail
    _ = ε := by ring

/-- **Main Theorem**: Complete disproof (`¬ Goal`) of Jacobsen–Fawaz Open Question 1 (NeurIPS 2025). -/
theorem not_goal : ¬ Goal := by
  rintro ⟨l, r, hF, ⟨C, hC⟩, c₁, c₂, hc₁, hc₂, N, _, hN⟩
  have hC0 : 0 ≤ C := le_trans (colNormSq_nonneg r 0) (hC 0)
  have hN_upper : ∀ n, N ≤ n → rowNormSq l n ≤ c₂ * Real.log n ^ 2 := fun n hn => (hN n hn).2
  obtain ⟨A, B, hA, hB, hAbel⟩ := abel_bound_l_sq hc₂ hN_upper
  let ε : ℝ := 1 / (16 * Real.pi * A)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M, hM⟩ := exists_tail_r_sq_lt hC (ε := ε / (8 * Real.pi)) (by positivity)
  let δ : ℝ := min 1 (ε / (4 * ((M : ℝ) * C + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_2pi : δ ≤ 2 * Real.pi := le_trans (min_le_left _ _) (by linarith [Real.pi_gt_three])
  have hδ_head : 2 * δ * ((M : ℝ) * C) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (4 * ((M : ℝ) * C + 1)) := min_le_right _ _
    have hpos : 0 < (M : ℝ) * C + 1 := by positivity
    calc 2 * δ * ((M : ℝ) * C) ≤ 2 * (ε / (4 * ((M : ℝ) * C + 1))) * ((M : ℝ) * C) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg M) hC0]
      _ ≤ 2 * (ε / (4 * ((M : ℝ) * C + 1))) * ((M : ℝ) * C + 1) := by
          nlinarith [div_nonneg (le_of_lt hε) (by positivity : (0 : ℝ) ≤ 4 * ((M : ℝ) * C + 1))]
      _ = ε / 2 := by field_simp [ne_of_gt hpos]; ring
  have hkey : ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ < 1 →
      Real.log ((1 - ρ + δ) / (1 - ρ)) ^ 2 ≤
        (2 * Real.pi * (A * Real.log (1 / (1 - ρ)) ^ 2 + B)) * ε := by
    intro ρ hρhalf hρ1
    have hρ_pos : 0 < ρ := by linarith
    have hρ0 : 0 ≤ ρ := le_of_lt hρ_pos
    set Lfn : ℝ → ℂ := fun θ => ∑' k : ℕ, (l k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ k
    set Rfn : ℝ → ℂ := fun θ => ∑' m : ℕ, (r m : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) ^ m
    have hl_abs : Summable (fun k : ℕ => |l k| * ρ ^ k) := by
      have h := (summable_l_mul_pow hc₂ hN_upper (z := (ρ : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1)).norm
      refine h.congr fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
    have hr_abs : Summable (fun m : ℕ => |r m| * ρ ^ m) := by
      have h := (summable_r_mul_pow hC (z := (ρ : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1)).norm
      refine h.congr fun m => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]
    have hL_cont : Continuous Lfn := by
      apply continuous_tsum (u := fun k => |l k| * ρ ^ k)
      · intro k; exact continuous_power_term (l k) ρ k
      · exact hl_abs
      · intro k θ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
            Complex.norm_exp_ofReal_mul_I, mul_one]
    have hR_cont : Continuous Rfn := by
      apply continuous_tsum (u := fun m => |r m| * ρ ^ m)
      · intro m; exact continuous_power_term (r m) ρ m
      · exact hr_abs
      · intro m θ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hρ0, mul_comm Complex.I (θ : ℂ),
            Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfact : ∀ θ : ℝ,
        ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ = ‖Lfn θ‖ * ‖Rfn θ‖ := by
      intro θ
      have hz : ‖(ρ : ℂ) * Complex.exp (Complex.I * θ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
            mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ1
      have h := power_series_factorization hF hC hc₂ hN_upper hz
      have hn := congr_arg norm h
      rw [norm_mul, norm_inv] at hn
      exact hn.symm
    have hL_bound : ∫ θ in (0 : ℝ)..δ, ‖Lfn θ‖ ^ 2 ≤
        2 * Real.pi * (A * Real.log (1 / (1 - ρ)) ^ 2 + B) := by
      have hsub := integral_arc_le_full (f := fun θ => ‖Lfn θ‖ ^ 2) (hL_cont.norm.pow 2) (fun _ => sq_nonneg _) hδ_le_2pi
      rw [parseval_tsum hρ0 hl_abs] at hsub
      exact le_trans hsub (mul_le_mul_of_nonneg_left (hAbel ρ hρhalf hρ1) (by positivity))
    have hR_bound : ∫ θ in (0 : ℝ)..δ, ‖Rfn θ‖ ^ 2 ≤ ε :=
      arc_R_sq_le hC hM hδ_pos hδ_le_2pi hδ_head hρ_pos hρ1
    have harc := arc_integral_inv_lower_bound hρ0 hρ1 hδ_pos
    simp_rw [hfact] at harc
    have hlog_nn : 0 ≤ Real.log ((1 - ρ + δ) / (1 - ρ)) := by
      apply Real.log_nonneg; rw [one_le_div (by linarith)]; linarith
    have hIR_nn : 0 ≤ ∫ θ in (0 : ℝ)..δ, ‖Rfn θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt hδ_pos) (fun _ _ => sq_nonneg _)
    calc Real.log ((1 - ρ + δ) / (1 - ρ)) ^ 2
        ≤ (∫ θ in (0 : ℝ)..δ, ‖Lfn θ‖ * ‖Rfn θ‖) ^ 2 := pow_le_pow_left₀ hlog_nn harc 2
      _ ≤ (∫ θ in (0 : ℝ)..δ, ‖Lfn θ‖ ^ 2) * (∫ θ in (0 : ℝ)..δ, ‖Rfn θ‖ ^ 2) :=
          cauchy_schwarz_interval hL_cont.norm hR_cont.norm (le_of_lt hδ_pos)
      _ ≤ (2 * Real.pi * (A * Real.log (1 / (1 - ρ)) ^ 2 + B)) * ε :=
          mul_le_mul hL_bound hR_bound hIR_nn (by positivity)
  let T : ℝ := max 2 (max (2 * |Real.log δ| + 2) (Real.sqrt (8 * Real.pi * B * ε + 1) * 4 + 2))
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT_δ : 2 * |Real.log δ| + 2 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_B : Real.sqrt (8 * Real.pi * B * ε + 1) * 4 + 2 ≤ T :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let ρ : ℝ := 1 - Real.exp (-T)
  have hexp_pos : 0 < Real.exp (-T) := Real.exp_pos (-T)
  have hexp_le : Real.exp (-T) ≤ 1 / 2 := by
    have h1 : Real.exp (-T) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg 2] at h1
    calc Real.exp (-T) ≤ (Real.exp 2)⁻¹ := h1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos h2
      _ = 1 / 2 := by norm_num
  have hρhalf : 1 / 2 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hmain := hkey ρ hρhalf hρ1
  have h1ρ_eq : 1 - ρ = Real.exp (-T) := by dsimp [ρ]; ring
  have hlog_inv : Real.log (1 / (1 - ρ)) = T := by
    rw [h1ρ_eq, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_lhs : T / 2 ≤ Real.log ((1 - ρ + δ) / (1 - ρ)) := by
    have h1 : δ / (1 - ρ) ≤ (1 - ρ + δ) / (1 - ρ) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : Real.log (δ / (1 - ρ)) ≤ Real.log ((1 - ρ + δ) / (1 - ρ)) :=
      Real.log_le_log (div_pos hδ_pos (by linarith)) h1
    have h3 : Real.log (δ / (1 - ρ)) = Real.log δ + T := by
      rw [Real.log_div (ne_of_gt hδ_pos) (ne_of_gt (by linarith : (0 : ℝ) < 1 - ρ)), h1ρ_eq, Real.log_exp]; ring
    have h4 : -|Real.log δ| ≤ Real.log δ := neg_abs_le _
    linarith [h2, h3, h4, hT_δ]
  have hlhs_sq : T ^ 2 / 4 ≤ Real.log ((1 - ρ + δ) / (1 - ρ)) ^ 2 := by
    calc T ^ 2 / 4 = (T / 2) ^ 2 := by ring
      _ ≤ Real.log ((1 - ρ + δ) / (1 - ρ)) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_lhs 2
  rw [hlog_inv] at hmain
  have hcoeff : 2 * Real.pi * A * ε = 1 / 8 := by
    dsimp [ε]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hA]; ring
  have hrhs_eq : (2 * Real.pi * (A * T ^ 2 + B)) * ε = T ^ 2 / 8 + 2 * Real.pi * B * ε := by
    calc (2 * Real.pi * (A * T ^ 2 + B)) * ε
        = (2 * Real.pi * A * ε) * T ^ 2 + 2 * Real.pi * B * ε := by ring
      _ = T ^ 2 / 8 + 2 * Real.pi * B * ε := by rw [hcoeff]; ring
  rw [hrhs_eq] at hmain
  have hB_lt : 2 * Real.pi * B * ε < T ^ 2 / 8 := by
    have hsq : Real.sqrt (8 * Real.pi * B * ε + 1) * 4 ≤ T := by linarith
    have hsq2 : (Real.sqrt (8 * Real.pi * B * ε + 1) * 4) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsq 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq2
    have hpi : 0 ≤ Real.pi * B * ε := by positivity
    have hsq3 : 128 * (Real.pi * B * ε) + 16 ≤ T ^ 2 := by
      calc 128 * (Real.pi * B * ε) + 16 = (8 * Real.pi * B * ε + 1) * 4 ^ 2 := by ring
        _ ≤ T ^ 2 := hsq2
    linarith
  linarith

end Boundless.Problems.Curated.LtToepCountingFactorization

theorem BR.solution : ¬ Boundless.Problems.Curated.LtToepCountingFactorization.Goal :=
  Boundless.Problems.Curated.LtToepCountingFactorization.not_goal
