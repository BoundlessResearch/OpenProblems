import Boundless.Problems.OL.ContinuumConstant
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace BR

open Filter Topology Boundless.Problems.OL.ContinuumConstant

private noncomputable def auxF (t : ℝ) : ℝ :=
  (t + 1) * Real.log ((t + 1) / 2) - t * Real.log t

private lemma hasDerivAt_auxF {t : ℝ} (ht : 0 < t) :
    HasDerivAt auxF (Real.log ((t + 1) / (2 * t))) t := by
  have ht1 : 0 < t + 1 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id' t).add_const 1
  have h2 : HasDerivAt (fun x : ℝ => (x + 1) / 2) (1 / 2) t := h1.div_const 2
  have h3 : HasDerivAt (fun x : ℝ => Real.log ((x + 1) / 2)) ((1 / 2) / ((t + 1) / 2)) t :=
    h2.log (by positivity)
  have h4 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log ((x + 1) / 2))
      (1 * Real.log ((t + 1) / 2) + (t + 1) * ((1 / 2) / ((t + 1) / 2))) t :=
    h1.mul h3
  have h5 : HasDerivAt (fun x : ℝ => x * Real.log x)
      (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id' t).mul (Real.hasDerivAt_log (ne_of_gt ht))
  have hsub : HasDerivAt auxF
      ((1 * Real.log ((t + 1) / 2) + (t + 1) * ((1 / 2) / ((t + 1) / 2))) -
        (1 * Real.log t + t * t⁻¹)) t :=
    h4.sub h5
  have heq : (1 * Real.log ((t + 1) / 2) + (t + 1) * ((1 / 2) / ((t + 1) / 2))) -
      (1 * Real.log t + t * t⁻¹) = Real.log ((t + 1) / (2 * t)) := by
    have htne : t ≠ 0 := ne_of_gt ht
    have ht1ne : t + 1 ≠ 0 := ne_of_gt ht1
    have hlogdiv : Real.log ((t + 1) / 2) - Real.log t = Real.log ((t + 1) / (2 * t)) := by
      rw [← Real.log_div (by positivity) htne]
      congr 1
      field_simp
    have hcancel1 : (t + 1) * ((1 / 2) / ((t + 1) / 2)) = 1 := by field_simp
    have hcancel2 : t * t⁻¹ = 1 := mul_inv_cancel₀ htne
    linarith
  rwa [heq] at hsub

private lemma auxF_lt_zero {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : auxF t < 0 := by
  have hf1 : auxF 1 = 0 := by
    unfold auxF
    norm_num
  have hcont : ContinuousOn auxF (Set.Ioi 0) := by
    intro x hx
    exact (hasDerivAt_auxF hx).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn auxF (Set.Ioc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
      · exact hcont.mono (fun x hx => hx.1)
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_auxF hx.1).deriv]
        apply Real.log_pos
        rw [one_lt_div (by linarith [hx.1])]
        linarith [hx.2]
    have := hmono ⟨ht, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
    linarith
  · have hanti : StrictAntiOn auxF (Set.Ici 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 1)
      · exact hcont.mono (fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)))
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        rw [(hasDerivAt_auxF hxpos).deriv]
        apply Real.log_neg (by positivity)
        rw [div_lt_one (by positivity)]
        linarith [Set.mem_Ioi.mp hx]
    have := hanti (by norm_num) (le_of_lt hgt) hgt
    linarith

private lemma c_eq_mul {α : ℝ} (hα : 0 < α) :
    c α = (2 * α + 1) * (2 * α) ^ (-(2 * α) / (2 * α + 1)) := by
  unfold c
  set t : ℝ := 2 * α
  have ht : 0 < t := by positivity
  have ht1 : t + 1 ≠ 0 := by positivity
  have hsplit : t ^ (1 / (t + 1)) = t * t ^ (-t / (t + 1)) := by
    conv_lhs =>
      rw [show (1 : ℝ) / (t + 1) = 1 + (-t / (t + 1)) by field_simp; ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [hsplit]
  ring

private lemma c_lt_two {α : ℝ} (hα : 0 < α) (hne : α ≠ 1 / 2) : c α < 2 := by
  rw [c_eq_mul hα]
  set t : ℝ := 2 * α
  have ht : 0 < t := by positivity
  have ht1 : 0 < t + 1 := by linarith
  have htne : t ≠ 1 := by
    intro h
    apply hne
    linarith
  have hlt : auxF t < 0 := auxF_lt_zero ht htne
  unfold auxF at hlt
  have hlog : Real.log ((t + 1) / 2) < (t / (t + 1)) * Real.log t := by
    have h1 : (t + 1) * Real.log ((t + 1) / 2) < t * Real.log t := by linarith
    have h2 := (lt_div_iff₀' ht1).mpr h1
    simpa [div_mul_eq_mul_div, mul_div_assoc] using h2
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at hexp
  have hrpow : Real.exp ((t / (t + 1)) * Real.log t) = t ^ (t / (t + 1)) := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  rw [hrpow] at hexp
  have hmul : (t + 1) * t ^ (-t / (t + 1)) < 2 := by
    have hinv : t ^ (-t / (t + 1)) = (t ^ (t / (t + 1)))⁻¹ := by
      rw [show -t / (t + 1) = -(t / (t + 1)) by ring, Real.rpow_neg (le_of_lt ht)]
    rw [hinv]
    have hp : 0 < t ^ (t / (t + 1)) := Real.rpow_pos_of_pos ht _
    rw [mul_inv_lt_iff₀ hp]
    linarith
  exact hmul

private lemma c_half : c (1 / 2) = 2 := by
  unfold c
  norm_num

private lemma tendsto_t_mul_log : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => Real.log u / u ^ (1 : ℝ)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |> fun h => by
      simpa using h
  have h2 : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h3 : Tendsto (fun t : ℝ => -(Real.log t⁻¹ / (t⁻¹) ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 (-0)) :=
    (h1.comp h2).neg
  rw [neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_one, Real.log_inv, div_inv_eq_mul]
  ring

private lemma tendsto_c_zero : Tendsto c (𝓝[>] 0) (𝓝 1) := by
  have h2a : Tendsto (fun α : ℝ => 2 * α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun α : ℝ => 2 * α) (𝓝 0) (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact Set.mem_Ioi.mpr (mul_pos two_pos (Set.mem_Ioi.mp hα))
  have hden : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  rw [zero_add] at hden
  have hterm1 : Tendsto (fun t : ℝ => t ^ (-t / (t + 1))) (𝓝[>] 0) (𝓝 1) := by
    have hnum : Tendsto (fun t : ℝ => -(t * Real.log t)) (𝓝[>] 0) (𝓝 (-0)) :=
      tendsto_t_mul_log.neg
    rw [neg_zero] at hnum
    have hquot : Tendsto (fun t : ℝ => -(t * Real.log t) / (t + 1)) (𝓝[>] 0) (𝓝 (0 / 1)) :=
      hnum.div hden one_ne_zero
    rw [zero_div] at hquot
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(t * Real.log t) / (t + 1))) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hquot
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_def_of_pos (Set.mem_Ioi.mp ht)]
    congr 1
    ring
  have hterm2 : Tendsto (fun t : ℝ => t ^ (1 / (t + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have hinv : Tendsto (fun t : ℝ => (t + 1)⁻¹) (𝓝[>] 0) (𝓝 (1⁻¹)) :=
      hden.inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hprod : Tendsto (fun t : ℝ => Real.log t * (t + 1)⁻¹) (𝓝[>] 0) atBot :=
      hlog.atBot_mul_pos zero_lt_one hinv
    have hexp : Tendsto (fun t : ℝ => Real.exp (Real.log t * (t + 1)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hprod
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_def_of_pos (Set.mem_Ioi.mp ht)]
    congr 1
    ring
  have hsum : Tendsto (fun t : ℝ => t ^ (-t / (t + 1)) + t ^ (1 / (t + 1))) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    hterm1.add hterm2
  rw [add_zero] at hsum
  exact hsum.comp h2a

theorem solution : Boundless.Problems.OL.ContinuumConstant.Goal := by
  refine ⟨?_, ?_, tendsto_c_zero⟩
  · intro α hα
    by_cases h : α = 1 / 2
    · rw [h, c_half]
    · exact le_of_lt (c_lt_two hα h)
  · intro α hα
    constructor
    · intro heq
      by_contra hne
      linarith [c_lt_two hα hne]
    · intro h
      rw [h, c_half]

end BR
