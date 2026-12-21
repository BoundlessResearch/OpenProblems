import Boundless.Problems.Curated.GengViswanathQueryIndependentNoise
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Boundless.Problems.Curated.GengViswanathQueryIndependentNoise

open MeasureTheory

/-! No.No. Disproof of `Goal` -/

section Counterexample

open Classical

private def evenInterval (k : ℤ) : Set ℝ := Set.Ico ((2 * k : ℤ) : ℝ) (((2 * k + 1 : ℤ) : ℝ))
private def oddInterval (k : ℤ) : Set ℝ := Set.Ico (((2 * k + 1 : ℤ) : ℝ)) (((2 * k + 2 : ℤ) : ℝ))

private def evenSet : Set ℝ := ⋃ k : ℤ, evenInterval k
private def oddSet : Set ℝ := ⋃ k : ℤ, oddInterval k

private lemma measurableSet_evenInterval (k : ℤ) : MeasurableSet (evenInterval k) :=
  measurableSet_Ico

private lemma measurableSet_oddInterval (k : ℤ) : MeasurableSet (oddInterval k) :=
  measurableSet_Ico

private lemma measurableSet_evenSet : MeasurableSet evenSet :=
  MeasurableSet.iUnion measurableSet_evenInterval

private lemma measurableSet_oddSet : MeasurableSet oddSet :=
  MeasurableSet.iUnion measurableSet_oddInterval

private lemma mem_evenSet_iff (x : ℝ) : x ∈ evenSet ↔ Even ⌊x⌋ := by
  simp only [evenSet, evenInterval, Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hfl : ⌊x⌋ = 2 * k := by
      rw [Int.floor_eq_iff]
      exact ⟨h1, by exact_mod_cast h2⟩
    rw [hfl]
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have hle : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
      have : (2 * k : ℤ) = ⌊x⌋ := by omega
      rw [this]
      exact hle
    · have hlt : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
      have : ((2 * k + 1 : ℤ) : ℝ) = ((⌊x⌋ : ℤ) : ℝ) + 1 := by
        push_cast
        have : (2 * k : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast (show (2 * k : ℤ) = ⌊x⌋ by omega)
        linarith
      rw [this]
      exact hlt

private lemma mem_oddSet_iff (x : ℝ) : x ∈ oddSet ↔ Odd ⌊x⌋ := by
  simp only [oddSet, oddInterval, Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hfl : ⌊x⌋ = 2 * k + 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨h1, ?_⟩
      have : (((2 * k + 1 : ℤ) : ℝ) + 1) = ((2 * k + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      exact h2
    rw [hfl]
    exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have hle : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
      rw [← hk]
      exact hle
    · have hlt : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
      have : ((2 * k + 2 : ℤ) : ℝ) = ((⌊x⌋ : ℤ) : ℝ) + 1 := by
        rw [hk]; push_cast; ring
      rw [this]
      exact hlt

private lemma oddSet_eq_compl_evenSet : oddSet = evenSetᶜ := by
  ext x
  rw [Set.mem_compl_iff, mem_oddSet_iff, mem_evenSet_iff, Int.not_even_iff_odd]

private lemma pairwise_disjoint_evenInterval : Pairwise (Function.onFun Disjoint evenInterval) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  simp only [evenInterval, Set.mem_Ico] at hxj hxk
  have hj : ⌊x⌋ = 2 * j := Int.floor_eq_iff.mpr ⟨hxj.1, by exact_mod_cast hxj.2⟩
  have hk : ⌊x⌋ = 2 * k := Int.floor_eq_iff.mpr ⟨hxk.1, by exact_mod_cast hxk.2⟩
  omega

private lemma pairwise_disjoint_oddInterval : Pairwise (Function.onFun Disjoint oddInterval) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  simp only [oddInterval, Set.mem_Ico] at hxj hxk
  have hj : ⌊x⌋ = 2 * j + 1 := by
    rw [Int.floor_eq_iff]
    refine ⟨hxj.1, ?_⟩
    have : (((2 * j + 1 : ℤ) : ℝ) + 1) = ((2 * j + 2 : ℤ) : ℝ) := by push_cast; ring
    rw [this]; exact hxj.2
  have hk : ⌊x⌋ = 2 * k + 1 := by
    rw [Int.floor_eq_iff]
    refine ⟨hxk.1, ?_⟩
    have : (((2 * k + 1 : ℤ) : ℝ) + 1) = ((2 * k + 2 : ℤ) : ℝ) := by push_cast; ring
    rw [this]; exact hxk.2
  omega

private lemma shift_plus_one_oddInterval (k : ℤ) :
    (fun y : ℝ => y + 1) '' oddInterval k = evenInterval (k + 1) := by
  ext x
  simp only [Set.mem_image, oddInterval, evenInterval, Set.mem_Ico]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨x - 1, ?_, by ring⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith

private lemma shift_minus_one_oddInterval (k : ℤ) :
    (fun y : ℝ => y + (-1)) '' oddInterval k = evenInterval k := by
  ext x
  simp only [Set.mem_image, oddInterval, evenInterval, Set.mem_Ico]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨x + 1, ?_, by ring⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith

/-- Counterexample cost function `L(x) = 1` on `evenSet` and `0` elsewhere. -/
private noncomputable def counterL : ℝ → ℝ :=
  Set.indicator evenSet (fun _ => (1 : ℝ))

private lemma measurable_counterL : Measurable counterL :=
  measurable_const.indicator measurableSet_evenSet

private lemma counterL_nonneg (x : ℝ) : 0 ≤ counterL x := by
  dsimp only [counterL, Set.indicator]
  split_ifs <;> norm_num

private lemma ofReal_counterL (x : ℝ) :
    ENNReal.ofReal (counterL x) = Set.indicator evenSet (fun _ => (1 : ENNReal)) x := by
  dsimp only [counterL, Set.indicator]
  split_ifs <;> simp

private noncomputable def p0 : ℝ := 1 / (1 + Real.exp 1)
private noncomputable def p1 : ℝ := Real.exp 1 / (1 + Real.exp 1)

private lemma p0_pos : 0 < p0 := by
  dsimp only [p0]
  positivity

private lemma p1_pos : 0 < p1 := by
  dsimp only [p1]
  positivity

private lemma p0_add_p1 : p0 + p1 = 1 := by
  dsimp only [p0, p1]
  have hpos : (0 : ℝ) < 1 + Real.exp 1 := by positivity
  field_simp [ne_of_gt hpos]

private lemma p1_eq_exp_mul_p0 : p1 = Real.exp 1 * p0 := by
  dsimp only [p0, p1]
  ring

private lemma p0_le_exp_mul_p1 : p0 ≤ Real.exp 1 * p1 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hp0 : 0 ≤ p0 := le_of_lt p0_pos
  rw [p1_eq_exp_mul_p0]
  calc p0 = 1 * (1 * p0) := by ring
  _ ≤ Real.exp 1 * (Real.exp 1 * p0) := by gcongr

/-- Counterexample query-dependent private family `P(t)`. -/
private noncomputable def counterP (t : ℝ) : Measure ℝ :=
  if -t ∈ evenSet then
    ENNReal.ofReal p0 • Measure.dirac (-t) + ENNReal.ofReal p1 • Measure.dirac (1 - t)
  else
    ENNReal.ofReal p1 • Measure.dirac (-t) + ENNReal.ofReal p0 • Measure.dirac (1 - t)

private lemma counterP_isProb (t : ℝ) : IsProbabilityMeasure (counterP t) := by
  constructor
  dsimp only [counterP]
  split_ifs
  · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one]
    rw [← ENNReal.ofReal_add (le_of_lt p0_pos) (le_of_lt p1_pos), p0_add_p1, ENNReal.ofReal_one]
  · simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one]
    rw [← ENNReal.ofReal_add (le_of_lt p1_pos) (le_of_lt p0_pos), add_comm, p0_add_p1,
      ENNReal.ofReal_one]

private lemma counterP_isPrivate : IsPrivateFamily 1 1 counterP := by
  refine ⟨counterP_isProb, ?_⟩
  intro t₁ t₂ _ S hS
  have hmem0 : -t₁ ∈ S ↔ -t₂ ∈ (fun y => y + (t₁ - t₂)) '' S := by
    constructor
    · intro h; exact ⟨-t₁, h, by ring⟩
    · rintro ⟨y, hy, heq⟩
      have : y = -t₁ := by linarith
      rwa [← this]
  have hmem1 : 1 - t₁ ∈ S ↔ 1 - t₂ ∈ (fun y => y + (t₁ - t₂)) '' S := by
    constructor
    · intro h; exact ⟨1 - t₁, h, by ring⟩
    · rintro ⟨y, hy, heq⟩
      have : y = 1 - t₁ := by linarith
      rwa [← this]
  have hdir0 : Measure.dirac (-t₁) S = Measure.dirac (-t₂) ((fun y => y + (t₁ - t₂)) '' S) := by
    have hS' : MeasurableSet ((fun y => y + (t₁ - t₂)) '' S) :=
      (MeasurableEquiv.addRight (t₁ - t₂)).measurableSet_image.mpr hS
    rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS']
    by_cases h : -t₁ ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem0.mp h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem0.mpr h)]
  have hdir1 : Measure.dirac (1 - t₁) S = Measure.dirac (1 - t₂) ((fun y => y + (t₁ - t₂)) '' S) := by
    have hS' : MeasurableSet ((fun y => y + (t₁ - t₂)) '' S) :=
      (MeasurableEquiv.addRight (t₁ - t₂)).measurableSet_image.mpr hS
    rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS']
    by_cases h : 1 - t₁ ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem1.mp h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem1.mpr h)]
  have h00 : ENNReal.ofReal p0 ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal p0 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 1))]
    apply ENNReal.ofReal_le_ofReal
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [p0_pos]
  have h11 : ENNReal.ofReal p1 ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal p1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 1))]
    apply ENNReal.ofReal_le_ofReal
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [p1_pos]
  have h10 : ENNReal.ofReal p1 ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal p0 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 1)), ← p1_eq_exp_mul_p0]
  have h01 : ENNReal.ofReal p0 ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal p1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 1))]
    exact ENNReal.ofReal_le_ofReal p0_le_exp_mul_p1
  dsimp only [counterP]
  split_ifs <;>
  · simp only [add_apply, smul_apply, smul_eq_mul, hdir0, hdir1, mul_add, ← mul_assoc]
    gcongr

private lemma one_sub_not_mem_evenSet_iff (t : ℝ) : 1 - t ∈ evenSet ↔ -t ∉ evenSet := by
  rw [mem_evenSet_iff, mem_evenSet_iff]
  have hfl : ⌊1 - t⌋ = ⌊-t⌋ + 1 := by
    have : 1 - t = -t + (1 : ℤ) := by push_cast; ring
    rw [this, Int.floor_add_intCast]
  rw [hfl]
  constructor
  · rintro ⟨k, hk⟩ ⟨m, hm⟩; omega
  · intro hne
    rw [Int.not_even_iff_odd] at hne
    rcases hne with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩

private lemma counterP_cost (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (counterL x) ∂(counterP t) = ENNReal.ofReal p0 := by
  have hfun : (fun x => ENNReal.ofReal (counterL x)) =
      Set.indicator evenSet (fun _ => (1 : ENNReal)) := by
    funext x; exact ofReal_counterL x
  rw [hfun, lintegral_indicator measurableSet_evenSet, lintegral_one, Measure.restrict_apply_univ]
  dsimp only [counterP]
  by_cases ht : -t ∈ evenSet
  · simp only [ht, ↓reduceIte]
    have ht1 : 1 - t ∉ evenSet := (one_sub_not_mem_evenSet_iff t).not.mpr (not_not.mpr ht)
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ measurableSet_evenSet, Measure.dirac_apply' _ measurableSet_evenSet,
      Set.indicator_of_mem ht, Set.indicator_of_notMem ht1]
    simp
  · simp only [ht, ↓reduceIte]
    have ht1 : 1 - t ∈ evenSet := (one_sub_not_mem_evenSet_iff t).mpr ht
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ measurableSet_evenSet, Measure.dirac_apply' _ measurableSet_evenSet,
      Set.indicator_of_notMem ht, Set.indicator_of_mem ht1]
    simp

private lemma worstCaseCost_counterP :
    worstCaseCost counterL counterP = ENNReal.ofReal p0 := by
  dsimp only [worstCaseCost]
  simp only [counterP_cost]
  exact ciSup_const

/-- Helper: if `f k ≤ g k` for all `k : ℤ`, `∑' k, f k = ∑' k, g k`, and `∑' k, g k ≠ ⊤`,
    then `f k = g k` for all `k : ℤ`. -/
private lemma eq_of_tsum_eq_of_le {f g : ℤ → ENNReal} (hle : ∀ k, f k ≤ g k)
    (heq : (∑' k, f k) = ∑' k, g k) (hfin : (∑' k, g k) ≠ ⊤) (k : ℤ) : f k = g k := by
  by_contra hne
  have hlt : f k < g k := lt_of_le_of_ne (hle k) hne
  rw [tsum_eq_add_tsum_ite (f := f) k, tsum_eq_add_tsum_ite (f := g) k] at heq
  rw [tsum_eq_add_tsum_ite (f := g) k] at hfin
  have hrest_g_fin := (ENNReal.add_ne_top.mp hfin).2
  refine ne_of_lt ?_ heq
  refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt ?_
  · exact ne_top_of_le_ne_top hrest_g_fin
      (tsum_le_tsum (fun j => by split_ifs <;> [exact le_refl 0; exact hle j]))
  · exact tsum_le_tsum (fun j => by split_ifs <;> [exact le_refl 0; exact hle j])

/-- **Disproof of `CS-C-PRIV-0146` (`Goal`)**:
    There exist `ε = 1 > 0`, `Δ = 1 > 0`, a measurable nonnegative cost `L`, and an
    `ε`-differentially private family `P` such that NO query-output-independent private
    probability measure `μ` achieves `∫⁻ L dμ ≤ worstCaseCost L P`. -/
theorem disproof_Goal : ¬ Goal := by
  intro hGoal
  obtain ⟨μ, hμ_priv, hμ_cost⟩ :=
    hGoal 1 1 zero_lt_one zero_lt_one counterL measurable_counterL counterL_nonneg
      counterP counterP_isPrivate
  have : IsProbabilityMeasure μ := hμ_priv.1 0
  rw [worstCaseCost_counterP] at hμ_cost
  -- Rewrite `∫⁻ counterL dμ = μ evenSet`
  have hμE_le : μ evenSet ≤ ENNReal.ofReal p0 := by
    have hfun : (fun x => ENNReal.ofReal (counterL x)) =
        Set.indicator evenSet (fun _ => (1 : ENNReal)) := by
      funext x; exact ofReal_counterL x
    rwa [hfun, lintegral_indicator measurableSet_evenSet, lintegral_one,
      Measure.restrict_apply_univ] at hμ_cost
  -- Decompose `μ evenSet` and `μ oddSet` as `tsum` over `ℤ`
  have hμE_sum : μ evenSet = ∑' k : ℤ, μ (evenInterval k) :=
    measure_iUnion pairwise_disjoint_evenInterval measurableSet_evenInterval
  have hμO_sum : μ oddSet = ∑' k : ℤ, μ (oddInterval k) :=
    measure_iUnion pairwise_disjoint_oddInterval measurableSet_oddInterval
  -- Privacy bounds on each `oddInterval k`:
  -- `μ (oddInterval k) ≤ e * μ (evenInterval (k + 1))` and `μ (oddInterval k) ≤ e * μ (evenInterval k)`
  have hbound_right : ∀ k : ℤ, μ (oddInterval k) ≤ ENNReal.ofReal (Real.exp 1) * μ (evenInterval (k + 1)) := by
    intro k
    have h := hμ_priv.2 1 0 (by norm_num) (oddInterval k) (measurableSet_oddInterval k)
    simpa only [sub_zero, shift_plus_one_oddInterval] using h
  have hbound_left : ∀ k : ℤ, μ (oddInterval k) ≤ ENNReal.ofReal (Real.exp 1) * μ (evenInterval k) := by
    intro k
    have h := hμ_priv.2 0 1 (by norm_num) (oddInterval k) (measurableSet_oddInterval k)
    simpa only [zero_sub, shift_minus_one_oddInterval] using h
  -- Sum over `k : ℤ` to obtain `μ oddSet ≤ e * μ evenSet`
  have hμO_le : μ oddSet ≤ ENNReal.ofReal (Real.exp 1) * μ evenSet := by
    rw [hμO_sum, hμE_sum, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hbound_left
  -- Also `μ evenSet + μ oddSet = 1`
  have hsum_one : μ evenSet + μ oddSet = 1 := by
    rw [oddSet_eq_compl_evenSet, measure_add_measure_compl measurableSet_evenSet, measure_univ]
  -- Combine with `μ evenSet ≤ p0` to force equality `μ evenSet = p0` and `μ oddSet = e * μ evenSet`
  have h1_eq : (1 + ENNReal.ofReal (Real.exp 1)) * ENNReal.ofReal p0 = 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (le_of_lt (Real.exp_pos 1)),
      ← ENNReal.ofReal_mul (by positivity)]
    dsimp only [p0]
    have hpos : (0 : ℝ) < 1 + Real.exp 1 := by positivity
    rw [mul_one_div_cancel (ne_of_gt hpos), ENNReal.ofReal_one]
  have hμO_eq : μ oddSet = ENNReal.ofReal (Real.exp 1) * μ evenSet := by
    apply le_antisymm hμO_le
    have h1 : (1 : ENNReal) ≤ μ evenSet + ENNReal.ofReal (Real.exp 1) * μ evenSet := by
      rw [← hsum_one]; gcongr
    have h2 : μ evenSet + ENNReal.ofReal (Real.exp 1) * μ evenSet =
        (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet := by ring
    have h3 : (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet ≤ 1 := by
      calc (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet
          ≤ (1 + ENNReal.ofReal (Real.exp 1)) * ENNReal.ofReal p0 := by gcongr
        _ = 1 := h1_eq
    have h_eq1 : μ evenSet + ENNReal.ofReal (Real.exp 1) * μ evenSet = 1 :=
      le_antisymm (by rwa [h2]) h1
    have hμE_ne_top : μ evenSet ≠ ⊤ := measure_ne_top μ evenSet
    have hadd : μ evenSet + μ oddSet = μ evenSet + ENNReal.ofReal (Real.exp 1) * μ evenSet :=
      hsum_one.trans h_eq1.symm
    exact le_of_eq ((ENNReal.add_right_inj hμE_ne_top).mp hadd).symm
  have hμE_eq : μ evenSet = ENNReal.ofReal p0 := by
    apply le_antisymm hμE_le
    have h1 : (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet = 1 := by
      calc (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet
          = μ evenSet + ENNReal.ofReal (Real.exp 1) * μ evenSet := by ring
        _ = μ evenSet + μ oddSet := by rw [hμO_eq]
        _ = 1 := hsum_one
    have hmul : (1 + ENNReal.ofReal (Real.exp 1)) * ENNReal.ofReal p0 =
        (1 + ENNReal.ofReal (Real.exp 1)) * μ evenSet := h1_eq.trans h1.symm
    have hne0 : (1 + ENNReal.ofReal (Real.exp 1)) ≠ 0 := by positivity
    have hnetop : (1 + ENNReal.ofReal (Real.exp 1)) ≠ ⊤ := by simp
    exact le_of_eq ((ENNReal.mul_right_inj hne0 hnetop).mp hmul)
  -- Equality holds termwise in both `hbound_left` and `hbound_right`
  have htsum_fin : (∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval k)) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ← hμE_sum]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ evenSet)
  have htsum_eq_left : (∑' k : ℤ, μ (oddInterval k)) =
      ∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval k) := by
    rw [ENNReal.tsum_mul_left, ← hμE_sum, ← hμO_sum, hμO_eq]
  have htsum_shift : (∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval (k + 1))) =
      ∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval k) :=
    Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
      (fun k => ENNReal.ofReal (Real.exp 1) * μ (evenInterval k))
  have htsum_eq_right : (∑' k : ℤ, μ (oddInterval k)) =
      ∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval (k + 1)) :=
    htsum_eq_left.trans htsum_shift.symm
  have htsum_fin_right : (∑' k : ℤ, ENNReal.ofReal (Real.exp 1) * μ (evenInterval (k + 1))) ≠ ⊤ := by
    rwa [htsum_shift]
  have heq_step : ∀ k : ℤ, μ (evenInterval k) = μ (evenInterval (k + 1)) := by
    intro k
    have hl := eq_of_tsum_eq_of_le hbound_left htsum_eq_left htsum_fin k
    have hr := eq_of_tsum_eq_of_le hbound_right htsum_eq_right htsum_fin_right k
    have hmul : ENNReal.ofReal (Real.exp 1) * μ (evenInterval k) =
        ENNReal.ofReal (Real.exp 1) * μ (evenInterval (k + 1)) := hl.symm.trans hr
    have he0 : ENNReal.ofReal (Real.exp 1) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.exp_pos 1]
    exact (ENNReal.mul_right_inj he0 ENNReal.ofReal_ne_top).mp hmul
  -- By induction, `μ (evenInterval k) = μ (evenInterval 0)` for all `k : ℤ`
  have hconst_nat : ∀ n : ℕ, μ (evenInterval (n : ℤ)) = μ (evenInterval 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [h1, ← heq_step (n : ℤ), ih]
  have hconst_neg : ∀ n : ℕ, μ (evenInterval (-(n : ℤ))) = μ (evenInterval 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [heq_step (-((n + 1 : ℕ) : ℤ)), h1, ih]
  have hconst : ∀ k : ℤ, μ (evenInterval k) = μ (evenInterval 0) := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hconst_nat n
    · exact hconst_neg n
  -- Contradiction: `μ (evenInterval 0)` can be neither `0` nor `> 0`
  by_cases h0 : μ (evenInterval 0) = 0
  · have hE0 : μ evenSet = 0 := by
      rw [hμE_sum]
      simp [hconst, h0]
    rw [hμE_eq] at hE0
    have hp0_ne : ENNReal.ofReal p0 ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [p0_pos]
    exact hp0_ne hE0
  · have hc_pos : 0 < (μ (evenInterval 0)).toReal :=
      ENNReal.toReal_pos h0 (measure_ne_top μ (evenInterval 0))
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ (evenInterval 0)).toReal)
    have hsum_le : (∑ n ∈ Finset.range N, μ (evenInterval (n : ℤ))) ≤ μ evenSet := by
      rw [hμE_sum]
      have hfin_le : (∑ k ∈ (Finset.range N).image (fun n : ℕ => (n : ℤ)), μ (evenInterval k)) ≤
          ∑' k : ℤ, μ (evenInterval k) := sum_le_tsum _
      rwa [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)] at hfin_le
    have hsum_val : (∑ n ∈ Finset.range N, μ (evenInterval (n : ℤ))) =
        (N : ENNReal) * μ (evenInterval 0) := by
      simp [hconst]
    rw [hsum_val] at hsum_le
    have hle1 : (N : ENNReal) * μ (evenInterval 0) ≤ 1 :=
      le_trans hsum_le (by rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _))
    have hreal : (N : ℝ) * (μ (evenInterval 0)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      simpa [ENNReal.toReal_mul] using this
    have hgt1 : 1 < (N : ℝ) * (μ (evenInterval 0)).toReal := by
      rwa [div_lt_iff₀ hc_pos] at hN
    linarith

end Counterexample

end Boundless.Problems.Curated.GengViswanathQueryIndependentNoise

theorem BR.solution : ¬ (Boundless.Problems.Curated.GengViswanathQueryIndependentNoise.Goal) :=
  Boundless.Problems.Curated.GengViswanathQueryIndependentNoise.disproof_Goal
