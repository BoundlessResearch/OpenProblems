import Boundless.Problems.FL.DPCompressionJoint
namespace Boundless.Problems.FL.DPCompressionJoint

open Filter Topology Real

private noncomputable def uRatio (E : ℝ) : ℝ :=
  (E / 2) / (1 - Real.exp (-E / 2))

private lemma one_sub_exp_neg_half_pos {E : ℝ} (hE : 0 < E) :
    0 < 1 - Real.exp (-E / 2) := by
  have h1 : Real.exp (-E / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma uRatio_ge_one {E : ℝ} (hE : 0 < E) : 1 ≤ uRatio E := by
  unfold uRatio
  have hden : 0 < 1 - Real.exp (-E / 2) := one_sub_exp_neg_half_pos hE
  rw [one_le_div hden]
  have hle : -E / 2 + 1 ≤ Real.exp (-E / 2) := Real.add_one_le_exp (-E / 2)
  linarith

private lemma uRatio_le_one_add_half {E : ℝ} (hE : 0 < E) :
    uRatio E ≤ 1 + E / 2 := by
  unfold uRatio
  have hden : 0 < 1 - Real.exp (-E / 2) := one_sub_exp_neg_half_pos hE
  rw [div_le_iff₀ hden]
  have hpos : 0 < 1 + E / 2 := by linarith
  have hexp : 1 + E / 2 ≤ Real.exp (E / 2) := by
    have := Real.add_one_le_exp (E / 2)
    linarith
  have hinv : Real.exp (-E / 2) ≤ (1 + E / 2)⁻¹ := by
    rw [show -E / 2 = -(E / 2) by ring, Real.exp_neg]
    exact inv_anti₀ hpos hexp
  have hmul : (1 + E / 2) * Real.exp (-E / 2) ≤ 1 := by
    calc (1 + E / 2) * Real.exp (-E / 2)
        ≤ (1 + E / 2) * (1 + E / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
  nlinarith

private lemma tendsto_uRatio : Tendsto uRatio (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have h2 : Tendsto (fun E : ℝ => 1 + E / 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hid : Tendsto (fun E : ℝ => E) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hid.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun E hE => uRatio_ge_one hE
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun E hE => uRatio_le_one_add_half hE

private lemma tendsto_logb_uRatio :
    Tendsto (fun E : ℝ => Real.logb 2 (uRatio E)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlog : Tendsto (fun E : ℝ => Real.log (uRatio E)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_uRatio
  have hdiv : Tendsto (fun E : ℝ => Real.log (uRatio E) / Real.log 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 1 / Real.log 2)) := hlog.div_const (Real.log 2)
  simpa [Real.logb, Real.log_one] using hdiv

private lemma tendsto_half_logb_one_add :
    Tendsto (fun E : ℝ => (1 / 2 : ℝ) * Real.logb 2 (1 + E)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1E : Tendsto (fun E : ℝ => 1 + E) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hid : Tendsto (fun E : ℝ => E) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hid
  have hlog : Tendsto (fun E : ℝ => Real.log (1 + E)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h1E
  have hdiv : Tendsto (fun E : ℝ => (1 / 2 : ℝ) * (Real.log (1 + E) / Real.log 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * (Real.log 1 / Real.log 2))) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hlog.div_const (Real.log 2))
  simpa [Real.logb, Real.log_one] using hdiv

private lemma tendsto_logb_inv_atTop :
    Tendsto (fun E : ℝ => Real.logb 2 (1 / E)) (𝓝[>] (0 : ℝ)) atTop := by
  have hinv : Tendsto (fun E : ℝ => 1 / E) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun E : ℝ => Real.log (1 / E)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [Real.logb] using hlog.atTop_div_const hlog2

private lemma tendsto_logb_corr :
    Tendsto (fun E : ℝ =>
      Real.logb 2 (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnum : Tendsto (fun E : ℝ => 2 + Real.logb 2 (uRatio E)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_logb_uRatio
  have hfrac : Tendsto (fun E : ℝ => (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hnum.div_atTop tendsto_logb_inv_atTop
  have harg : Tendsto (fun E : ℝ => 1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
  have hlog : Tendsto (fun E : ℝ =>
      Real.log (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp harg
  simpa [Real.logb, Real.log_one] using hlog.div_const (Real.log 2)

private lemma gap_eq_decomp {E : ℝ} (hE0 : 0 < E) (hE1 : E < 1 / 2) :
    B_PPR E - B_it E -
      ((1 / 2) * Real.logb 2 (1 / E) + Real.logb 2 (Real.logb 2 (1 / E)) + 1) =
    Real.logb 2 (uRatio E) - (1 / 2) * Real.logb 2 (1 + E) +
      Real.logb 2 (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)) := by
  have hden : 0 < 1 - Real.exp (-E / 2) := one_sub_exp_neg_half_pos hE0
  have hu_ge : 1 ≤ uRatio E := uRatio_ge_one hE0
  have hu_pos : 0 < uRatio E := lt_of_lt_of_le zero_lt_one hu_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR_eq : R E / Real.log 2 = 1 + Real.logb 2 (1 / E) + Real.logb 2 (uRatio E) := by
    have hfac : 1 / (1 - Real.exp (-E / 2)) = (2 * (1 / E)) * uRatio E := by
      unfold uRatio
      field_simp [ne_of_gt hE0, ne_of_gt hden]
    have hlogb : R E / Real.log 2 = Real.logb 2 (1 / (1 - Real.exp (-E / 2))) := rfl
    rw [hlogb, hfac, Real.logb_mul (by positivity) (ne_of_gt hu_pos),
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hBit_eq : B_it E = (1 / 2) * Real.logb 2 (1 + E) + (1 / 2) * Real.logb 2 (1 / E) := by
    unfold B_it
    have hfac : 1 + 1 / E = (1 + E) * (1 / E) := by
      field_simp [ne_of_gt hE0]
      ring
    rw [hfac, Real.logb_mul (by linarith) (by positivity)]
    ring
  have hinv_gt : (2 : ℝ) < 1 / E := by
    rw [lt_div_iff₀ hE0]
    linarith
  have hlogE_gt_one : 1 < Real.logb 2 (1 / E) := by
    have hlt : Real.logb 2 2 < Real.logb 2 (1 / E) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) hinv_gt
    rwa [Real.logb_self_eq_one (by norm_num)] at hlt
  have hlogE_pos : 0 < Real.logb 2 (1 / E) := lt_trans zero_lt_one hlogE_gt_one
  have hlogu_nonneg : 0 ≤ Real.logb 2 (uRatio E) :=
    div_nonneg (Real.log_nonneg hu_ge) (le_of_lt hlog2_pos)
  have hcorr_eq : Real.logb 2 (R E / Real.log 2 + 1) =
      Real.logb 2 (Real.logb 2 (1 / E)) +
        Real.logb 2 (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)) := by
    have hfac : R E / Real.log 2 + 1 =
        Real.logb 2 (1 / E) * (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)) := by
      rw [hR_eq]
      field_simp [ne_of_gt hlogE_pos]
      ring
    have harg_pos : 0 < 1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E) := by
      have hq : 0 ≤ (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E) :=
        div_nonneg (by linarith) (le_of_lt hlogE_pos)
      linarith
    rw [hfac, Real.logb_mul (ne_of_gt hlogE_pos) (ne_of_gt harg_pos)]
  unfold B_PPR
  rw [hcorr_eq, hR_eq, hBit_eq]
  ring

/-- Complete proof of `Goal`: `B_PPR(E) - B_it(E) = (1/2) log₂(1/E) + log₂ log₂(1/E) + 1 + o(1)` as `E → 0⁺`. -/
theorem goal_true : Goal := by
  unfold Goal
  have hsum : Tendsto (fun E : ℝ =>
      Real.logb 2 (uRatio E) - (1 / 2) * Real.logb 2 (1 + E) +
        Real.logb 2 (1 + (2 + Real.logb 2 (uRatio E)) / Real.logb 2 (1 / E)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_logb_uRatio.sub tendsto_half_logb_one_add).add tendsto_logb_corr
  refine hsum.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  exact Filter.mem_of_superset hmem fun E hE => (gap_eq_decomp hE.1 hE.2).symm

end Boundless.Problems.FL.DPCompressionJoint

theorem BR.solution : Boundless.Problems.FL.DPCompressionJoint.Goal :=
  Boundless.Problems.FL.DPCompressionJoint.goal_true
