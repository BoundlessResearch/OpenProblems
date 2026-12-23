import Boundless.Problems.Fair.FederatedFairnessLowerBounds
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
open scoped NNReal
open Boundless.Problems.Fair.FederatedFairnessLowerBounds

private noncomputable def centeredSum {Ω : Type*} {K n : ℕ}
    (R : Fin K → ℝ) (X : Fin K → Fin n → Ω → ℝ) (k : Fin K) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X k i ω - R k)

private noncomputable def centeredRisk {Ω : Type*} {K n : ℕ}
    (R : Fin K → ℝ) (X : Fin K → Fin n → Ω → ℝ) (k : Fin K) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * centeredSum R X k ω

private lemma empRisk_eq_centeredRisk_add {Ω : Type*} {K n : ℕ} (hn : 0 < n)
    (R : Fin K → ℝ) (X : Fin K → Fin n → Ω → ℝ) (k : Fin K) (ω : Ω) :
    empRisk X k ω = centeredRisk R X k ω + R k := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold empRisk centeredRisk centeredSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]
  ring

private lemma integrable_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => max (f ω) (g ω)) μ := by
  have h : (fun ω => max (f ω) (g ω)) = fun ω => (f ω + g ω + |f ω - g ω|) / 2 := by
    ext ω
    rcases le_total (f ω) (g ω) with hfg | hgf
    · rw [max_eq_right hfg, abs_of_nonpos (sub_nonpos.mpr hfg)]
      ring
    · rw [max_eq_left hgf, abs_of_nonneg (sub_nonneg.mpr hgf)]
      ring
  rw [h]
  exact ((hf.add hg).add (hf.sub hg).abs).div_const 2

private lemma integrable_sup'_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => s.sup' hs (fun i => f i ω)) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have h2 : Integrable (fun ω => s.sup' hs (fun i => f i ω)) μ :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have hEq : (fun ω => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => f i ω)) =
        fun ω => max (f a ω) (s.sup' hs (fun i => f i ω)) :=
      funext fun ω => Finset.sup'_cons hs (fun i => f i ω)
    rw [hEq]
    exact integrable_max h1 h2

private lemma exp_integral_le_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hexp : Integrable (fun ω => Real.exp (f ω)) μ) :
    Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hpt : ∀ ω, f ω - m + 1 ≤ Real.exp (-m) * Real.exp (f ω) := fun ω => by
    calc f ω - m + 1
        ≤ Real.exp (f ω - m) := Real.add_one_le_exp (f ω - m)
      _ = Real.exp (-m + f ω) := by ring_nf
      _ = Real.exp (-m) * Real.exp (f ω) := Real.exp_add (-m) (f ω)
  have hint1 : Integrable (fun ω => f ω - m + 1) μ :=
    (hf.sub (integrable_const m)).add (integrable_const 1)
  have hint2 : Integrable (fun ω => Real.exp (-m) * Real.exp (f ω)) μ :=
    hexp.const_mul (Real.exp (-m))
  have hmono := integral_mono hint1 hint2 hpt
  have hlhs : ∫ ω, (f ω - m + 1) ∂μ = 1 := by
    have hfm : Integrable (fun ω => f ω - m) μ := hf.sub (integrable_const m)
    rw [integral_add hfm (integrable_const (1 : ℝ)), integral_sub hf (integrable_const m)]
    simp [m]
  rw [hlhs, integral_const_mul] at hmono
  calc Real.exp m
      = Real.exp m * 1 := (mul_one _).symm
    _ ≤ Real.exp m * (Real.exp (-m) * ∫ ω, Real.exp (f ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos m).le
    _ = (Real.exp m * Real.exp (-m)) * ∫ ω, Real.exp (f ω) ∂μ := by ring
    _ = ∫ ω, Real.exp (f ω) ∂μ := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma exp_mul_sup'_le_sum_exp {Ω : Type*} {K : ℕ}
    (hU : (Finset.univ : Finset (Fin K)).Nonempty)
    (Z : Fin K → Ω → ℝ) (t : ℝ) (ω : Ω) :
    Real.exp (t * Finset.univ.sup' hU (fun k => Z k ω)) ≤
      ∑ k : Fin K, Real.exp (t * Z k ω) := by
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup' hU (fun k => Z k ω)
  rw [hmax]
  exact Finset.single_le_sum (f := fun k => Real.exp (t * Z k ω))
    (fun k _ => (Real.exp_pos _).le) hk0

private lemma subgaussian_max_bound (K n : ℕ) (hK : 0 < K) (hn : 0 < n) (σ : ℝ≥0) (E : ℝ)
    (hBound : ∀ t : ℝ, 0 < t → E ≤ Real.log K / t + ((σ : ℝ) ^ 2 / (n : ℝ)) * t / 2) :
    E ≤ (σ : ℝ) * Real.sqrt (2 * Real.log K / n) := by
  set v : ℝ := (σ : ℝ) ^ 2 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv_nn : 0 ≤ v := div_nonneg (sq_nonneg _) hn_pos.le
  by_cases hK1 : K = 1
  · subst hK1
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ht_pos : 0 < ε / (v + 1) := div_pos hε (by linarith)
    have h1 := hBound (ε / (v + 1)) ht_pos
    simp only [Nat.cast_one, Real.log_one, zero_div, zero_add] at h1
    have h2 : v * (ε / (v + 1)) / 2 ≤ ε := by
      have hv1_pos : (0 : ℝ) < v + 1 := by linarith
      rw [mul_div_assoc', div_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hK_gt : 1 < K := lt_of_le_of_ne hK (Ne.symm hK1)
    have hlogK_pos : 0 < Real.log K := Real.log_pos (Nat.one_lt_cast.mpr hK_gt)
    by_cases hσ0 : (σ : ℝ) = 0
    · have hv0 : v = 0 := by simp [v, hσ0]
      rw [hσ0, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have ht_pos : 0 < (Real.log K + 1) / ε := div_pos (by linarith) hε
      have h1 := hBound ((Real.log K + 1) / ε) ht_pos
      rw [hv0, zero_mul, zero_div, add_zero] at h1
      have h2 : Real.log K / ((Real.log K + 1) / ε) ≤ ε := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have hσ_pos : 0 < (σ : ℝ) := lt_of_le_of_ne σ.coe_nonneg (Ne.symm hσ0)
      have hv_pos : 0 < v := div_pos (sq_pos_of_pos hσ_pos) hn_pos
      set t : ℝ := Real.sqrt (2 * Real.log K / v)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlogK_pos) hv_pos)
      have ht_sq : t ^ 2 = 2 * Real.log K / v :=
        Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlogK_pos.le) hv_pos.le)
      have h1 := hBound t ht_pos
      have hlhs_nn : 0 ≤ Real.log K / t + v * t / 2 := by positivity
      have hrhs_nn : 0 ≤ (σ : ℝ) * Real.sqrt (2 * Real.log K / n) := by positivity
      have hlhs_sq : (Real.log K / t + v * t / 2) ^ 2 = 2 * v * Real.log K := by
        have hstep : Real.log K / t + v * t / 2 = 2 * Real.log K / t := by
          have hvt : v * t ^ 2 = 2 * Real.log K := by
            rw [ht_sq]
            exact mul_div_cancel₀ _ hv_pos.ne'
          field_simp [ht_pos.ne']
          linarith
        rw [hstep, div_pow, ht_sq]
        field_simp [hv_pos.ne', hlogK_pos.ne']
      have hrhs_sq : ((σ : ℝ) * Real.sqrt (2 * Real.log K / n)) ^ 2 = 2 * v * Real.log K := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hlogK_pos.le) hn_pos.le)]
        dsimp only [v]
        ring
      have heq : Real.log K / t + v * t / 2 = (σ : ℝ) * Real.sqrt (2 * Real.log K / n) := by
        calc Real.log K / t + v * t / 2
            = Real.sqrt ((Real.log K / t + v * t / 2) ^ 2) := (Real.sqrt_sq hlhs_nn).symm
          _ = Real.sqrt (((σ : ℝ) * Real.sqrt (2 * Real.log K / n)) ^ 2) := by
                rw [hlhs_sq, hrhs_sq]
          _ = (σ : ℝ) * Real.sqrt (2 * Real.log K / n) := Real.sqrt_sq hrhs_nn
      linarith

/-- Complete proof of CS-J-FAIR-0026: plug-in worst-client bias is at most σ √(2 log K / n). -/
theorem goal_true : Goal := by
  intro Ω _ μ _ K n hK hn σ R X hIndep hSub
  set hU : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hU R
  set v : ℝ := (σ : ℝ) ^ 2 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Sub-Gaussian MGF for the centered sum of each client k.
  have hS : ∀ k : Fin K, HasSubgaussianMGF (centeredSum R X k) (∑ _i : Fin n, σ ^ 2) μ := by
    intro k
    have hIndep_sub : iIndepFun (fun i ω => X k i ω - R k) μ :=
      (hIndep k).comp (fun _ x => x - R k) (fun _ => measurable_id.sub_const (R k))
    exact HasSubgaussianMGF.sum_of_iIndepFun hIndep_sub (fun i _ => hSub k i)
  -- Integrability of centeredRisk and empRisk for every client k.
  have hIntZ : ∀ k : Fin K, Integrable (centeredRisk R X k) μ := fun k =>
    (hS k).integrable.const_mul (1 / (n : ℝ))
  have hIntEmp : ∀ k : Fin K, Integrable (empRisk X k) μ := by
    intro k
    have hEq : empRisk X k = fun ω => centeredRisk R X k ω + R k :=
      funext (empRisk_eq_centeredRisk_add hn R X k)
    rw [hEq]
    exact (hIntZ k).add (integrable_const (R k))
  set Zmax : Ω → ℝ := fun ω => Finset.univ.sup' hU (fun k => centeredRisk R X k ω)
  have hIntZmax : Integrable Zmax μ :=
    integrable_sup'_finset hU (fun k _ => hIntZ k)
  have hIntEmpMax : Integrable (fun ω => Finset.univ.sup' hU (fun k => empRisk X k ω)) μ :=
    integrable_sup'_finset hU (fun k _ => hIntEmp k)
  -- Step 1: Reduction E[max_k R̂_k] - max_k R_k ≤ E[max_k (R̂_k - R_k)].
  have hReduce :
      (∫ ω, (Finset.univ.sup' hU fun k => empRisk X k ω) ∂μ) - M ≤ ∫ ω, Zmax ω ∂μ := by
    have hpt : ∀ ω, (Finset.univ.sup' hU fun k => empRisk X k ω) - M ≤ Zmax ω := by
      intro ω
      rw [sub_le_iff_le_add]
      refine Finset.sup'_le hU _ fun k hk => ?_
      rw [empRisk_eq_centeredRisk_add hn R X k ω]
      exact add_le_add (Finset.le_sup' (fun j => centeredRisk R X j ω) hk)
        (Finset.le_sup' R hk)
    have hsub := integral_sub hIntEmpMax (integrable_const M)
    have hconst : ∫ _ω, M ∂μ = M := by simp
    rw [← hconst, ← hsub]
    exact integral_mono (hIntEmpMax.sub (integrable_const M)) hIntZmax hpt
  -- Step 2: Exponential integrability and MGF bound for each centeredRisk k.
  have hIntExp : ∀ (k : Fin K) (t : ℝ),
      Integrable (fun ω => Real.exp (t * centeredRisk R X k ω)) μ := by
    intro k t
    have hEq : (fun ω => Real.exp (t * centeredRisk R X k ω)) =
        fun ω => Real.exp ((t / (n : ℝ)) * centeredSum R X k ω) := by
      ext ω
      unfold centeredRisk
      congr 1
      ring
    rw [hEq]
    exact (hS k).integrable_exp_mul (t / (n : ℝ))
  have hMGF : ∀ (k : Fin K) (t : ℝ),
      ∫ ω, Real.exp (t * centeredRisk R X k ω) ∂μ ≤ Real.exp (v * t ^ 2 / 2) := by
    intro k t
    have hEq : (fun ω => Real.exp (t * centeredRisk R X k ω)) =
        fun ω => Real.exp ((t / (n : ℝ)) * centeredSum R X k ω) := by
      ext ω
      unfold centeredRisk
      congr 1
      ring
    rw [hEq]
    have hle := (hS k).mgf_le (t / (n : ℝ))
    have hexp_eq :
        (n : ℝ) * (σ : ℝ) ^ 2 * (t / (n : ℝ)) ^ 2 / 2 = v * t ^ 2 / 2 := by
      dsimp only [v]
      field_simp [hn_ne]
    have hle' : ∫ ω, Real.exp ((t / (n : ℝ)) * centeredSum R X k ω) ∂μ ≤
        Real.exp ((n : ℝ) * (σ : ℝ) ^ 2 * (t / (n : ℝ)) ^ 2 / 2) := by
      simpa [mgf] using hle
    simpa [hexp_eq] using hle'
  -- Step 3: For every t > 0, E[Zmax] ≤ log K / t + v * t / 2 via Jensen + union bound.
  have hBound : ∀ t : ℝ, 0 < t → ∫ ω, Zmax ω ∂μ ≤ Real.log K / t + v * t / 2 := by
    intro t ht
    have hdom_gen : ∀ s : Finset (Fin K),
        Integrable (fun ω => ∑ k ∈ s, Real.exp (t * centeredRisk R X k ω)) μ ∧
        ∫ ω, (∑ k ∈ s, Real.exp (t * centeredRisk R X k ω)) ∂μ =
          ∑ k ∈ s, ∫ ω, Real.exp (t * centeredRisk R X k ω) ∂μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_cons]; exact (hIntExp a t).add ih.1
        · simp only [Finset.sum_cons]
          rw [integral_add (hIntExp a t) ih.1, ih.2]
    have hdom : Integrable (fun ω => ∑ k : Fin K, Real.exp (t * centeredRisk R X k ω)) μ :=
      (hdom_gen Finset.univ).1
    have hIntExpMax : Integrable (fun ω => Real.exp (t * Zmax ω)) μ := by
      refine Integrable.mono' hdom ?_ ?_
      · exact Real.continuous_exp.comp_aestronglyMeasurable
          (hIntZmax.aestronglyMeasurable.const_mul t)
      · exact Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact exp_mul_sup'_le_sum_exp hU (centeredRisk R X) t ω
    have h_exp : Real.exp (t * ∫ ω, Zmax ω ∂μ) ≤ (K : ℝ) * Real.exp (v * t ^ 2 / 2) := by
      calc Real.exp (t * ∫ ω, Zmax ω ∂μ)
          = Real.exp (∫ ω, t * Zmax ω ∂μ) := by rw [integral_const_mul]
        _ ≤ ∫ ω, Real.exp (t * Zmax ω) ∂μ :=
            exp_integral_le_integral_exp (hIntZmax.const_mul t) hIntExpMax
        _ ≤ ∫ ω, (∑ k : Fin K, Real.exp (t * centeredRisk R X k ω)) ∂μ :=
            integral_mono hIntExpMax hdom (exp_mul_sup'_le_sum_exp hU (centeredRisk R X) t)
        _ = ∑ k : Fin K, ∫ ω, Real.exp (t * centeredRisk R X k ω) ∂μ :=
            (hdom_gen Finset.univ).2
        _ ≤ ∑ _k : Fin K, Real.exp (v * t ^ 2 / 2) :=
            Finset.sum_le_sum (fun k _ => hMGF k t)
        _ = (K : ℝ) * Real.exp (v * t ^ 2 / 2) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h_log := Real.log_le_log (Real.exp_pos _) h_exp
    rw [Real.log_exp, Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h_log
    have h1 : (t * ∫ ω, Zmax ω ∂μ) / t ≤ (Real.log K + v * t ^ 2 / 2) / t :=
      div_le_div_of_nonneg_right h_log ht.le
    have h2 : (t * ∫ ω, Zmax ω ∂μ) / t = ∫ ω, Zmax ω ∂μ := mul_div_cancel_left₀ _ ht.ne'
    have h3 : (Real.log K + v * t ^ 2 / 2) / t = Real.log K / t + v * t / 2 := by
      field_simp [ht.ne']
    linarith
  -- Step 4: Optimize over t > 0 and combine with Step 1.
  exact le_trans hReduce (subgaussian_max_bound K n hK hn σ (∫ ω, Zmax ω ∂μ) hBound)

theorem BR.solution : Boundless.Problems.Fair.FederatedFairnessLowerBounds.Goal := goal_true
