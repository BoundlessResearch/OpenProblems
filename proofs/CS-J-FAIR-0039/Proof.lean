import Boundless.Problems.Fair.IndividualFairnessAttainability
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Boundless.Problems.Fair.IndividualFairnessAttainability

open MeasureTheory
open scoped ENNReal

section Proofs

private lemma measurable_block (δ : ℝ) : Measurable (block δ) :=
  (measurable_id.div_const δ).floor

private lemma block_mul_self (δ : ℝ) (hδ : 0 < δ) (j : ℤ) :
    block δ ((j : ℝ) * δ) = j := by
  unfold block
  rw [mul_div_cancel_right₀ _ (ne_of_gt hδ), Int.floor_intCast]

/-- Any function measurable w.r.t. `comap (fun q => block δ q.1) ⊤` is constant on each δ-block. -/
private lemma eq_block_rep_of_measurable_comap {δ : ℝ} (hδ : 0 < δ) {F : ℝ × ℝ → ℝ}
    (hF : Measurable[MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤] F) (q : ℝ × ℝ) :
    F q = F (((block δ q.1 : ℤ) : ℝ) * δ, 0) := by
  have hmeas : MeasurableSet[MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤]
      (F ⁻¹' {F (((block δ q.1 : ℤ) : ℝ) * δ, 0)}) :=
    hF (MeasurableSet.singleton _)
  rcases hmeas with ⟨S, _, hS⟩
  have hrep : (((block δ q.1 : ℤ) : ℝ) * δ, (0 : ℝ)) ∈
      (fun q : ℝ × ℝ => block δ q.1) ⁻¹' S := by
    rw [hS]; exact Set.mem_singleton _
  simp only [Set.mem_preimage, block_mul_self δ hδ] at hrep
  have hq : q ∈ (fun q : ℝ × ℝ => block δ q.1) ⁻¹' S := hrep
  rw [hS] at hq
  exact hq

/-- Any function measurable w.r.t. `comap Prod.fst` depends only on the first coordinate. -/
private lemma eq_fst_zero_of_measurable_comap {F : ℝ × ℝ → ℝ}
    (hF : Measurable[MeasurableSpace.comap Prod.fst inferInstance] F) (q : ℝ × ℝ) :
    F q = F (q.1, 0) := by
  have hmeas : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance]
      (F ⁻¹' {F (q.1, 0)}) := hF (MeasurableSet.singleton _)
  rcases hmeas with ⟨S, _, hS⟩
  have h0 : (q.1, (0 : ℝ)) ∈ Prod.fst ⁻¹' S := by
    rw [hS]; exact Set.mem_singleton _
  have hq : q ∈ Prod.fst ⁻¹' S := h0
  rw [hS] at hq
  exact hq

/-- Clamped block-average rule: constant on δ-blocks and valued in `[0, 1]`. -/
private noncomputable def optFairRule (μ : Measure (ℝ × ℝ)) (δ : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (blockMean μ δ (((block δ x : ℤ) : ℝ) * δ, 0)))

private lemma optFairRule_mem_Icc (μ : Measure (ℝ × ℝ)) (δ x : ℝ) :
    optFairRule μ δ x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold optFairRule
  constructor
  · exact le_max_left 0 _
  · exact max_le zero_le_one (min_le_left 1 _)

private lemma optFairRule_mem_fair (μ : Measure (ℝ × ℝ)) (δ : ℝ) :
    optFairRule μ δ ∈ FairRules δ := by
  refine ⟨?_, ?_⟩
  · have h_int : Measurable (fun j : ℤ => max (0 : ℝ) (min 1 (blockMean μ δ ((j : ℝ) * δ, 0)))) :=
      measurable_of_countable _
    exact h_int.comp (measurable_block δ)
  · intro x x'
    unfold blockDist
    by_cases hb : block δ x = block δ x'
    · simp only [hb, ↓reduceIte]
      have heq : optFairRule μ δ x = optFairRule μ δ x' := by
        unfold optFairRule; rw [hb]
      rw [heq, sub_self, abs_zero]
    · simp only [hb, ↓reduceIte]
      have hx := optFairRule_mem_Icc μ δ x
      have hx' := optFairRule_mem_Icc μ δ x'
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]

/-- Bounded a.e. response `Y ∈ [0, 1]` is in `L²(μ)`. -/
private lemma memLp_snd_of_ae_Icc (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hY : ∀ᵐ q ∂μ, q.2 ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun q : ℝ × ℝ => q.2) 2 μ := by
  refine MemLp.of_bound measurable_snd.aestronglyMeasurable 1 ?_
  filter_upwards [hY] with q hq
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hq.1, hq.2]

/-- Conditional expectation of a `[0, 1]`-valued a.e. response is `[0, 1]`-valued a.e., so
`optFairRule` agrees a.e. with `blockMean`. -/
private lemma optFairRule_ae_eq_blockMean (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (δ : ℝ) (hδ : 0 < δ) (hY : ∀ᵐ q ∂μ, q.2 ∈ Set.Icc (0 : ℝ) 1) :
    (fun q : ℝ × ℝ => optFairRule μ δ q.1) =ᵐ[μ] blockMean μ δ := by
  have hmB : MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤ ≤
      Prod.instMeasurableSpace := by
    rintro _ ⟨S, _, rfl⟩
    exact ((measurable_block δ).comp measurable_fst) MeasurableSet.of_discrete
  have hY_int : Integrable (fun q : ℝ × ℝ => q.2) μ :=
    (memLp_snd_of_ae_Icc μ hY).integrable one_le_two
  have h0_le : (0 : ℝ × ℝ → ℝ) ≤ᵐ[μ] blockMean μ δ := by
    have h := condExp_mono (integrable_zero _ _ μ) hY_int
      (hY.mono fun q hq => hq.1) (m := MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤)
    simpa [blockMean, condExp_zero] using h
  have h_le1 : blockMean μ δ ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    have h := condExp_mono hY_int (integrable_const (1 : ℝ))
      (hY.mono fun q hq => hq.2) (m := MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤)
    simpa [blockMean, condExp_const hmB] using h
  filter_upwards [h0_le, h_le1] with q hq0 hq1
  have hrep : blockMean μ δ q = blockMean μ δ (((block δ q.1 : ℤ) : ℝ) * δ, 0) :=
    eq_block_rep_of_measurable_comap hδ stronglyMeasurable_condExp.measurable q
  unfold optFairRule
  have hq0' : (0 : ℝ) ≤ blockMean μ δ q := hq0
  rw [← hrep, min_eq_right hq1, max_eq_right hq0']

/-- General `L²` conditional-expectation lower bound: for any sub-σ-algebra `m ≤ inferInstance`
and any `m`-measurable function `g : ℝ × ℝ → ℝ`,
`∫⁻ (Y - E[Y | m])² ≤ ∫⁻ (Y - g)²`. -/
private lemma condExp_l2_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (hY : ∀ᵐ q ∂μ, q.2 ∈ Set.Icc (0 : ℝ) 1)
    {m : MeasurableSpace (ℝ × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable[m] g) :
    ∫⁻ q, ENNReal.ofReal ((q.2 - μ[fun p : ℝ × ℝ => p.2 | m] q) ^ 2) ∂μ ≤
    ∫⁻ q, ENNReal.ofReal ((q.2 - g q) ^ 2) ∂μ := by
  by_cases htop : ∫⁻ q, ENNReal.ofReal ((q.2 - g q) ^ 2) ∂μ = ⊤
  · rw [htop]; exact le_top
  · let Y : ℝ × ℝ → ℝ := fun q => q.2
    let M : ℝ × ℝ → ℝ := μ[Y | m]
    have hY_lp : MemLp Y 2 μ := memLp_snd_of_ae_Icc μ hY
    have hM_lp : MemLp M 2 μ := hY_lp.condExp one_le_two
    have hg_meas : @Measurable _ _ Prod.instMeasurableSpace _ g := @Measurable.mono _ _ m Prod.instMeasurableSpace _ _ g hg_m hm le_rfl
    have hdiff_lp : MemLp (fun q => Y q - g q) 2 μ := by
      refine (memLp_two_iff_integrable_sq (measurable_snd.sub hg_meas).aestronglyMeasurable).mpr ?_
      refine ⟨((measurable_snd.sub hg_meas).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => sq_nonneg _)]
      exact lt_top_iff_ne_top.mpr htop
    have hg_lp : MemLp g 2 μ := by
      have heq : g = fun q => Y q - (Y q - g q) := by ext q; ring
      rw [heq]; exact hY_lp.sub hdiff_lp
    have hu_lp : MemLp (fun q => Y q - M q) 2 μ := hY_lp.sub hM_lp
    have hv_lp : MemLp (fun q => M q - g q) 2 μ := hM_lp.sub hg_lp
    have hv_sm : StronglyMeasurable[m] (fun q => M q - g q) :=
      stronglyMeasurable_condExp.sub hg_m.stronglyMeasurable
    have hu_sq : Integrable (fun q => (Y q - M q) ^ 2) μ := hu_lp.integrable_sq
    have hv_sq : Integrable (fun q => (M q - g q) ^ 2) μ := hv_lp.integrable_sq
    have huv : Integrable (fun q => (Y q - M q) * (M q - g q)) μ := hu_lp.integrable_mul hv_lp
    have hdiff_sq : Integrable (fun q => (Y q - g q) ^ 2) μ := hdiff_lp.integrable_sq
    have horth : ∫ q, (Y q - M q) * (M q - g q) ∂μ = 0 := by
      have hvy_int : Integrable (fun q => (M q - g q) * Y q) μ := hv_lp.integrable_mul hY_lp
      have hvm_int : Integrable (fun q => (M q - g q) * M q) μ := hv_lp.integrable_mul hM_lp
      have h1 : ∫ q, (M q - g q) * M q ∂μ = ∫ q, (M q - g q) * Y q ∂μ := by
        have hce := condExp_mul_of_stronglyMeasurable_left hv_sm hvy_int (hY_lp.integrable one_le_two)
        calc ∫ q, (M q - g q) * M q ∂μ
            = ∫ q, μ[fun p => (M p - g p) * Y p | m] q ∂μ := (integral_congr_ae hce).symm
          _ = ∫ q, (M q - g q) * Y q ∂μ := integral_condExp hm
      have hsub : ∫ q, (Y q - M q) * (M q - g q) ∂μ =
          (∫ q, (M q - g q) * Y q ∂μ) - ∫ q, (M q - g q) * M q ∂μ := by
        rw [← integral_sub hvy_int hvm_int]
        apply integral_congr_ae; filter_upwards with q; ring
      rw [hsub, h1, sub_self]
    have hdecomp : ∫ q, (Y q - g q) ^ 2 ∂μ =
        (∫ q, (Y q - M q) ^ 2 ∂μ) + ∫ q, (M q - g q) ^ 2 ∂μ := by
      have hpt : (fun q => (Y q - g q) ^ 2) =
          fun q => ((Y q - M q) ^ 2 + (M q - g q) ^ 2) + 2 * ((Y q - M q) * (M q - g q)) := by
        ext q; ring
      have hsum_sq : Integrable (fun q => (Y q - M q) ^ 2 + (M q - g q) ^ 2) μ := hu_sq.add hv_sq
      have h2uv : Integrable (fun q => 2 * ((Y q - M q) * (M q - g q))) μ := huv.const_mul 2
      rw [hpt, integral_add hsum_sq h2uv, integral_add hu_sq hv_sq, integral_const_mul, horth, mul_zero, add_zero]
    have hv_nonneg : 0 ≤ ∫ q, (M q - g q) ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
    have hint_le : ∫ q, (Y q - M q) ^ 2 ∂μ ≤ ∫ q, (Y q - g q) ^ 2 ∂μ := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hu_sq (Filter.Eventually.of_forall fun q => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hdiff_sq (Filter.Eventually.of_forall fun q => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hint_le

/-- Complete proof of `Goal`: the clamped block average `optFairRule` attains the fair optimum,
agrees a.e. with `blockMean`, and the fairness cost equals the exact within-block variance
`∫⁻ (condMean - blockMean)²`. -/
theorem goal_true : Goal := by
  intro μ _ δ hδ hY
  have hmB_le_mX : MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤ ≤
      MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance := by
    intro s hs
    rcases hs with ⟨S, _, rfl⟩
    exact ⟨block δ ⁻¹' S, (measurable_block δ) MeasurableSet.of_discrete, rfl⟩
  have hmX_le : MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  have hmB_le : MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤ ≤
      Prod.instMeasurableSpace := le_trans hmB_le_mX hmX_le
  have hae : (fun q : ℝ × ℝ => optFairRule μ δ q.1) =ᵐ[μ] blockMean μ δ :=
    optFairRule_ae_eq_blockMean μ δ hδ hY
  have hrisk_opt : risk μ (optFairRule μ δ) =
      ∫⁻ q, ENNReal.ofReal ((q.2 - blockMean μ δ q) ^ 2) ∂μ := by
    unfold risk
    apply lintegral_congr_ae
    filter_upwards [hae] with q hq
    rw [hq]
  have hfair_inf : ⨅ h ∈ FairRules δ, risk μ h = risk μ (optFairRule μ δ) := by
    apply le_antisymm
    · exact iInf₂_le (optFairRule μ δ) (optFairRule_mem_fair μ δ)
    · refine le_iInf₂ fun h hh => ?_
      rw [hrisk_opt]
      have hh_mB : Measurable[MeasurableSpace.comap (fun q : ℝ × ℝ => block δ q.1) ⊤] (fun q : ℝ × ℝ => h q.1) := by
        have hconst : ∀ q : ℝ × ℝ, h q.1 = h (((block δ q.1 : ℤ) : ℝ) * δ) := by
          intro q
          have hlip := hh.2 q.1 (((block δ q.1 : ℤ) : ℝ) * δ)
          have hbeq : block δ q.1 = block δ (((block δ q.1 : ℤ) : ℝ) * δ) :=
            (block_mul_self δ hδ (block δ q.1)).symm
          unfold blockDist at hlip
          split_ifs at hlip
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
        have heq : (fun q : ℝ × ℝ => h q.1) =
            (fun j : ℤ => h ((j : ℝ) * δ)) ∘ (fun q : ℝ × ℝ => block δ q.1) := by
          ext q; exact hconst q
        rw [heq]
        intro s _
        exact ⟨(fun j : ℤ => h ((j : ℝ) * δ)) ⁻¹' s, trivial, rfl⟩
      exact condExp_l2_le μ hY hmB_le hh_mB
  have hrules_inf : ⨅ h ∈ Rules, risk μ h =
      ∫⁻ q, ENNReal.ofReal ((q.2 - condMean μ q) ^ 2) ∂μ := by
    let gX : ℝ → ℝ := fun x => condMean μ (x, 0)
    have hgX_meas : gX ∈ Rules := by
      have hsec : @Measurable ℝ (ℝ × ℝ) inferInstance (MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance) (fun x => (x, (0 : ℝ))) := by
        intro t ht
        rcases ht with ⟨s, hs, rfl⟩
        exact hs
      exact stronglyMeasurable_condExp.measurable.comp hsec
    have hgX_eq : ∀ q : ℝ × ℝ, gX q.1 = condMean μ q := fun q =>
      (eq_fst_zero_of_measurable_comap stronglyMeasurable_condExp.measurable q).symm
    have hrisk_gX : risk μ gX = ∫⁻ q, ENNReal.ofReal ((q.2 - condMean μ q) ^ 2) ∂μ := by
      unfold risk
      congr 1; ext q; rw [hgX_eq]
    apply le_antisymm
    · rw [← hrisk_gX]
      exact iInf₂_le gX hgX_meas
    · refine le_iInf₂ fun h hh => ?_
      have hh_mX : Measurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] (fun q : ℝ × ℝ => h q.1) := fun s hs => ⟨h ⁻¹' s, hh hs, rfl⟩
      exact condExp_l2_le μ hY hmX_le hh_mX
  refine ⟨⟨optFairRule μ δ, optFairRule_mem_fair μ δ, hae, hfair_inf.symm⟩, ?_⟩
  rw [hfair_inf, hrisk_opt, hrules_inf]
  let Y : ℝ × ℝ → ℝ := fun q => q.2
  have hY_lp : MemLp Y 2 μ := memLp_snd_of_ae_Icc μ hY
  have hX_lp : MemLp (condMean μ) 2 μ := hY_lp.condExp one_le_two
  have hB_lp : MemLp (blockMean μ δ) 2 μ := hY_lp.condExp one_le_two
  have hu_lp : MemLp (fun q => Y q - condMean μ q) 2 μ := hY_lp.sub hX_lp
  have hv_lp : MemLp (fun q => condMean μ q - blockMean μ δ q) 2 μ := hX_lp.sub hB_lp
  have hYB_lp : MemLp (fun q => Y q - blockMean μ δ q) 2 μ := hY_lp.sub hB_lp
  have hv_sm : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] (fun q => condMean μ q - blockMean μ δ q) :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono hmB_le_mX)
  have hu_sq : Integrable (fun q => (Y q - condMean μ q) ^ 2) μ := hu_lp.integrable_sq
  have hv_sq : Integrable (fun q => (condMean μ q - blockMean μ δ q) ^ 2) μ := hv_lp.integrable_sq
  have hYB_sq : Integrable (fun q => (Y q - blockMean μ δ q) ^ 2) μ := hYB_lp.integrable_sq
  have huv : Integrable (fun q => (Y q - condMean μ q) * (condMean μ q - blockMean μ δ q)) μ :=
    hu_lp.integrable_mul hv_lp
  have horth : ∫ q, (Y q - condMean μ q) * (condMean μ q - blockMean μ δ q) ∂μ = 0 := by
    have hvy_int : Integrable (fun q => (condMean μ q - blockMean μ δ q) * Y q) μ := hv_lp.integrable_mul hY_lp
    have hvx_int : Integrable (fun q => (condMean μ q - blockMean μ δ q) * condMean μ q) μ := hv_lp.integrable_mul hX_lp
    have h1 : ∫ q, (condMean μ q - blockMean μ δ q) * condMean μ q ∂μ =
        ∫ q, (condMean μ q - blockMean μ δ q) * Y q ∂μ := by
      have hce := condExp_mul_of_stronglyMeasurable_left hv_sm hvy_int (hY_lp.integrable one_le_two)
      calc ∫ q, (condMean μ q - blockMean μ δ q) * condMean μ q ∂μ
          = ∫ q, μ[fun p => (condMean μ p - blockMean μ δ p) * Y p | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] q ∂μ :=
            (integral_congr_ae hce).symm
        _ = ∫ q, (condMean μ q - blockMean μ δ q) * Y q ∂μ := integral_condExp hmX_le
    have hsub : ∫ q, (Y q - condMean μ q) * (condMean μ q - blockMean μ δ q) ∂μ =
        (∫ q, (condMean μ q - blockMean μ δ q) * Y q ∂μ) -
        ∫ q, (condMean μ q - blockMean μ δ q) * condMean μ q ∂μ := by
      rw [← integral_sub hvy_int hvx_int]
      apply integral_congr_ae; filter_upwards with q; ring
    rw [hsub, h1, sub_self]
  have hpyth : ∫ q, (Y q - blockMean μ δ q) ^ 2 ∂μ =
      (∫ q, (Y q - condMean μ q) ^ 2 ∂μ) + ∫ q, (condMean μ q - blockMean μ δ q) ^ 2 ∂μ := by
    have hpt : (fun q => (Y q - blockMean μ δ q) ^ 2) =
        fun q => ((Y q - condMean μ q) ^ 2 + (condMean μ q - blockMean μ δ q) ^ 2) +
          2 * ((Y q - condMean μ q) * (condMean μ q - blockMean μ δ q)) := by
      ext q; ring
    have hsum_sq : Integrable (fun q => (Y q - condMean μ q) ^ 2 + (condMean μ q - blockMean μ δ q) ^ 2) μ := hu_sq.add hv_sq
    have h2uv : Integrable (fun q => 2 * ((Y q - condMean μ q) * (condMean μ q - blockMean μ δ q))) μ := huv.const_mul 2
    rw [hpt, integral_add hsum_sq h2uv, integral_add hu_sq hv_sq, integral_const_mul, horth, mul_zero, add_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hYB_sq (Filter.Eventually.of_forall fun q => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hu_sq (Filter.Eventually.of_forall fun q => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hv_sq (Filter.Eventually.of_forall fun q => sq_nonneg _),
    hpyth,
    ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

end Proofs

end Boundless.Problems.Fair.IndividualFairnessAttainability

theorem BR.solution : Boundless.Problems.Fair.IndividualFairnessAttainability.Goal :=
  Boundless.Problems.Fair.IndividualFairnessAttainability.goal_true
