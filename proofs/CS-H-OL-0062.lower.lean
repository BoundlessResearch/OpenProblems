import Boundless.Problems.OL.LinearBoBGap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

namespace CS_H_OL_0062_Lower

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

open Boundless.Problems.OL.LinearBoBGap

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  obtain ⟨v, hv⟩ := a
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => omega

private lemma isProb_inst (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) :
    IsProbabilityMeasure (inst s Δ σ2 a) := by
  dsimp [inst]
  split_ifs <;> infer_instance

private lemma isMarkov_ofFun {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) :
    IsMarkovKernel (Kernel.ofFunOfCountable ν) :=
  ⟨fun a => by simp [Kernel.ofFunOfCountable]; exact hν a⟩

private lemma isProb_law {K : ℕ} (ν : Fin K → Measure ℝ)
    (hν : ∀ a, IsProbabilityMeasure (ν a)) (π : Policy K) (t : ℕ) :
    IsProbabilityMeasure (law ν π t) := by
  induction t with
  | zero =>
    dsimp [law]
    infer_instance
  | succ t ih =>
    dsimp [law]
    have _ := ih
    have _ := π.markov t
    have _ := isMarkov_ofFun ν hν
    infer_instance

private lemma measurable_snoc {K t : ℕ} :
    Measurable (fun p : Hist K t × (Fin K × ℝ) =>
      Fin.snoc (α := fun _ => Fin K × ℝ) p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma mean_inst_zero (s Δ : ℝ) (σ2 : ℝ≥0) :
    mean (inst s Δ σ2) 0 = s * Δ / 2 := by
  simp [mean, inst]

private lemma mean_inst_one (s Δ : ℝ) (σ2 : ℝ≥0) :
    mean (inst s Δ σ2) 1 = -(s * Δ / 2) := by
  simp [mean, inst]

private lemma iSup_mean_inst {s Δ : ℝ} (hΔ : 0 < Δ) (hs : s = 1 ∨ s = -1) (σ2 : ℝ≥0) :
    (⨆ b : Fin 2, mean (inst s Δ σ2) b) = Δ / 2 := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun b => ?_
    fin_cases b <;> rcases hs with rfl | rfl <;> simp [mean_inst_zero, mean_inst_one] <;> linarith
  · rcases hs with rfl | rfl
    · have h := le_ciSup (Finite.bddAbove_range (mean (inst 1 Δ σ2))) (0 : Fin 2)
      simpa [mean_inst_zero] using h
    · have h := le_ciSup (Finite.bddAbove_range (mean (inst (-1) Δ σ2))) (1 : Fin 2)
      rw [mean_inst_one] at h
      linarith

/-- Likelihood ratio of `inst s Δ σ2 a` with respect to `gaussianReal 0 σ2`. -/
private noncomputable def lr (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) (y : ℝ) : ℝ :=
  Real.exp ((if a = 0 then s else -s) * Δ / (2 * (σ2 : ℝ)) * y - Δ ^ 2 / (8 * (σ2 : ℝ)))

private lemma lr_pos (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) (y : ℝ) :
    0 < lr s Δ σ2 a y := Real.exp_pos _

private lemma lr_nonneg (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) (y : ℝ) :
    0 ≤ lr s Δ σ2 a y := (lr_pos s Δ σ2 a y).le

private lemma lr_mul_symm (Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) (y : ℝ) :
    lr 1 Δ σ2 a y * lr (-1) Δ σ2 a y = Real.exp (-Δ ^ 2 / (4 * (σ2 : ℝ))) := by
  dsimp [lr]
  rw [← Real.exp_add]
  congr 1
  fin_cases a <;> simp <;> ring

private lemma measurable_lr (s Δ : ℝ) (σ2 : ℝ≥0) (a : Fin 2) :
    Measurable (fun y => ENNReal.ofReal (lr s Δ σ2 a y)) :=
  Measurable.ennreal_ofReal (by unfold lr; fun_prop)

private lemma inst_eq_withDensity {s Δ : ℝ} (hs : s = 1 ∨ s = -1) {σ2 : ℝ≥0} (hσ2 : 0 < σ2)
    (a : Fin 2) :
    inst s Δ σ2 a =
      (gaussianReal 0 σ2).withDensity (fun y => ENNReal.ofReal (lr s Δ σ2 a y)) := by
  have hv : σ2 ≠ 0 := hσ2.ne'
  let μ : ℝ := (if a = 0 then s else -s) * Δ / 2
  have hinst : inst s Δ σ2 a = gaussianReal μ σ2 := by
    rcases fin2_cases a with rfl | rfl
    · simp [inst, μ]
    · simp [inst, μ]; congr 1; ring
  have hpdf : gaussianPDF μ σ2 = fun y => gaussianPDF 0 σ2 y * ENNReal.ofReal (lr s Δ σ2 a y) := by
    funext y
    rw [gaussianPDF_def, gaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 σ2 y)]
    have hσ2r : (σ2 : ℝ) ≠ 0 := by exact_mod_cast hv
    have hs2 : (if a = 0 then s else -s) ^ 2 = 1 := by
      rcases fin2_cases a with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
    have hexp : -(y - 0) ^ 2 / (2 * (σ2 : ℝ)) +
        ((if a = 0 then s else -s) * Δ / (2 * (σ2 : ℝ)) * y - Δ ^ 2 / (8 * (σ2 : ℝ))) =
        -(y - μ) ^ 2 / (2 * (σ2 : ℝ)) := by
      dsimp [μ]
      calc
        -(y - 0) ^ 2 / (2 * (σ2 : ℝ)) +
            ((if a = 0 then s else -s) * Δ / (2 * (σ2 : ℝ)) * y - Δ ^ 2 / (8 * (σ2 : ℝ)))
            = -(y ^ 2 - 2 * ((if a = 0 then s else -s) * Δ / 2) * y +
                ((if a = 0 then s else -s) ^ 2 * Δ ^ 2 / 4)) / (2 * (σ2 : ℝ)) := by
              rw [hs2]; field_simp [hσ2r]; ring
        _ = -(y - (if a = 0 then s else -s) * Δ / 2) ^ 2 / (2 * (σ2 : ℝ)) := by ring
    have hreal : gaussianPDFReal μ σ2 y = gaussianPDFReal 0 σ2 y * lr s Δ σ2 a y := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def, lr]
      dsimp only
      rw [mul_assoc ((√(2 * Real.pi * (σ2 : ℝ)))⁻¹), ← Real.exp_add, hexp]
    rw [hreal]
  rw [hinst, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero 0 hv]
  rw [← withDensity_mul volume (measurable_gaussianPDF 0 σ2) (measurable_lr s Δ σ2 a)]
  have hfn : gaussianPDF 0 σ2 * (fun y => ENNReal.ofReal (lr s Δ σ2 a y)) = gaussianPDF μ σ2 := by
    funext y; exact (congrFun hpdf y).symm
  rw [hfn]

/-- Real-valued path likelihood ratio at horizon `t`. -/
private noncomputable def pathLRReal (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : Hist 2 t) : ℝ :=
  ∏ j : Fin t, lr s Δ σ2 (h j).1 (h j).2

private lemma pathLRReal_pos (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : Hist 2 t) :
    0 < pathLRReal s Δ σ2 t h :=
  Finset.prod_pos fun j _ => lr_pos s Δ σ2 (h j).1 (h j).2

private lemma measurable_pathLRReal (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) :
    Measurable (pathLRReal s Δ σ2 t) := by
  refine Finset.measurable_prod univ fun j _ => ?_
  have hm : Measurable (fun p : Fin 2 × ℝ => lr s Δ σ2 p.1 p.2) := by
    have hcoeff : Measurable (fun a : Fin 2 => (if a = 0 then s else -s) * Δ / (2 * (σ2 : ℝ))) :=
      measurable_of_finite _
    unfold lr
    exact Measurable.exp ((hcoeff.comp measurable_fst).mul measurable_snd |>.sub measurable_const)
  exact hm.comp (measurable_pi_apply j)

/-- ENNReal path likelihood ratio at horizon `t`. -/
private noncomputable def pathLR (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : Hist 2 t) : ℝ≥0∞ :=
  ENNReal.ofReal (pathLRReal s Δ σ2 t h)

private lemma measurable_pathLR (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) :
    Measurable (pathLR s Δ σ2 t) :=
  (measurable_pathLRReal s Δ σ2 t).ennreal_ofReal

private lemma pathLR_snoc (s Δ : ℝ) (σ2 : ℝ≥0) (t : ℕ) (h : Hist 2 t) (b : Fin 2) (y : ℝ) :
    pathLR s Δ σ2 (t + 1) (Fin.snoc (α := fun _ => Fin 2 × ℝ) h (b, y)) =
      pathLR s Δ σ2 t h * ENNReal.ofReal (lr s Δ σ2 b y) := by
  dsimp [pathLR, pathLRReal]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => lr_nonneg s Δ σ2 (h j).1 (h j).2)]

private lemma law_eq_withDensity {s Δ : ℝ} (hs : s = 1 ∨ s = -1) {σ2 : ℝ≥0} (hσ2 : 0 < σ2)
    (π : Policy 2) (t : ℕ) :
    law (inst s Δ σ2) π t =
      (law (inst 0 Δ σ2) π t).withDensity (pathLR s Δ σ2 t) := by
  let ν₀ := inst 0 Δ σ2
  have hν₀ : ∀ a, IsProbabilityMeasure (ν₀ a) := isProb_inst 0 Δ σ2
  have hνs : ∀ a, IsProbabilityMeasure (inst s Δ σ2 a) := isProb_inst s Δ σ2
  have hν₀_eq : ∀ b : Fin 2, ν₀ b = gaussianReal 0 σ2 := fun b => by
    dsimp [ν₀, inst]; fin_cases b <;> simp
  induction t with
  | zero =>
    dsimp [law]
    have h1 : pathLR s Δ σ2 0 = 1 := by
      funext h; simp [pathLR, pathLRReal]
    rw [h1, withDensity_one]
  | succ t ih =>
    have _ : IsProbabilityMeasure (law ν₀ π t) := isProb_law ν₀ hν₀ π t
    have _ : IsProbabilityMeasure (law (inst s Δ σ2) π t) := isProb_law (inst s Δ σ2) hνs π t
    have _ : IsMarkovKernel (π.κ t) := π.markov t
    have _ : IsMarkovKernel (Kernel.ofFunOfCountable ν₀) := isMarkov_ofFun ν₀ hν₀
    have _ : IsMarkovKernel (Kernel.ofFunOfCountable (inst s Δ σ2)) :=
      isMarkov_ofFun (inst s Δ σ2) hνs
    let κ₀ : Kernel (Hist 2 t) (Fin 2 × ℝ) :=
      π.κ t ⊗ₖ Kernel.prodMkLeft (Hist 2 t) (Kernel.ofFunOfCountable ν₀)
    let κs : Kernel (Hist 2 t) (Fin 2 × ℝ) :=
      π.κ t ⊗ₖ Kernel.prodMkLeft (Hist 2 t) (Kernel.ofFunOfCountable (inst s Δ σ2))
    let snoc : Hist 2 t × (Fin 2 × ℝ) → Hist 2 (t + 1) :=
      fun p => Fin.snoc (α := fun _ => Fin 2 × ℝ) p.1 p.2
    change (law (inst s Δ σ2) π t ⊗ₘ κs).map snoc =
      ((law ν₀ π t ⊗ₘ κ₀).map snoc).withDensity (pathLR s Δ σ2 (t + 1))
    ext S hS
    have hPre : MeasurableSet (snoc ⁻¹' S) := hS.preimage measurable_snoc
    rw [Measure.map_apply measurable_snoc hS, withDensity_apply _ hS,
      setLIntegral_map hS (measurable_pathLR s Δ σ2 (t + 1)) measurable_snoc]
    rw [Measure.compProd_apply hPre, ih,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_pathLR s Δ σ2 t)
        (Kernel.measurable_kernel_prodMk_left hPre)]
    rw [← lintegral_indicator hPre]
    change (∫⁻ a : Hist 2 t, pathLR s Δ σ2 t a * (κs a) (Prod.mk a ⁻¹' (snoc ⁻¹' S)) ∂law ν₀ π t) =
      ∫⁻ x : Hist 2 t × (Fin 2 × ℝ),
        (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) x ∂(law ν₀ π t ⊗ₘ κ₀)
    rw [Measure.lintegral_compProd
      (Measurable.indicator ((measurable_pathLR s Δ σ2 (t + 1)).comp measurable_snoc) hPre)]
    refine lintegral_congr fun h => ?_
    have hK_s : (κs h) (Prod.mk h ⁻¹' (snoc ⁻¹' S)) =
        ∫⁻ q, (snoc ⁻¹' S).indicator 1 (h, q) ∂κs h := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hPre)]
      rfl
    rw [hK_s]
    have hm_ind_q : Measurable (fun q : Fin 2 × ℝ =>
        (snoc ⁻¹' S).indicator (1 : Hist 2 t × (Fin 2 × ℝ) → ℝ≥0∞) (h, q)) :=
      ((measurable_indicator_const_iff (1 : ℝ≥0∞)).2 hPre).comp measurable_prodMk_left
    have hK_s2 : (∫⁻ q, (snoc ⁻¹' S).indicator 1 (h, q) ∂κs h) =
        ∫⁻ b, ∫⁻ y, (snoc ⁻¹' S).indicator 1 (h, (b, y))
          ∂(inst s Δ σ2 b) ∂(π.κ t h) := by
      dsimp [κs]
      rw [Kernel.lintegral_compProd _ _ h hm_ind_q]
      rfl
    have hm_ind_lr : Measurable (fun q : Fin 2 × ℝ =>
        (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) (h, q)) :=
      (((measurable_pathLR s Δ σ2 (t + 1)).comp measurable_snoc).indicator hPre).comp
        measurable_prodMk_left
    have hK_02 : (∫⁻ q, (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) (h, q) ∂κ₀ h) =
        ∫⁻ b, ∫⁻ y, (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) (h, (b, y))
          ∂(ν₀ b) ∂(π.κ t h) := by
      dsimp [κ₀]
      rw [Kernel.lintegral_compProd _ _ h hm_ind_lr]
      rfl
    rw [hK_s2]
    have hrhs_eq : (∫⁻ q, (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) (h, q) ∂κ₀ h) =
        ∫⁻ b, ∫⁻ y, (snoc ⁻¹' S).indicator (fun p => pathLR s Δ σ2 (t + 1) (snoc p)) (h, (b, y))
          ∂(ν₀ b) ∂(π.κ t h) := hK_02
    change pathLR s Δ σ2 t h * _ =
      ∫⁻ q, (snoc ⁻¹' S).indicator (pathLR s Δ σ2 (t + 1) ∘ snoc) (h, q) ∂κ₀ h
    rw [hrhs_eq]
    have hm_ind : ∀ b, Measurable (fun y =>
        (snoc ⁻¹' S).indicator (1 : Hist 2 t × (Fin 2 × ℝ) → ℝ≥0∞) (h, (b, y))) :=
      fun b => ((measurable_indicator_const_iff (1 : ℝ≥0∞)).2 hPre).comp
        (measurable_prodMk_left.comp measurable_prodMk_left)
    have hinner : ∀ b,
        (∫⁻ y, (snoc ⁻¹' S).indicator 1 (h, (b, y)) ∂(inst s Δ σ2 b)) =
        ∫⁻ y, ENNReal.ofReal (lr s Δ σ2 b y) *
          (snoc ⁻¹' S).indicator 1 (h, (b, y)) ∂(ν₀ b) := fun b => by
      rw [inst_eq_withDensity hs hσ2 b, ← hν₀_eq b]
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_lr s Δ σ2 b) (hm_ind b)
    simp_rw [hinner]
    rw [← lintegral_const_mul _ (measurable_of_finite _)]
    refine lintegral_congr fun b => ?_
    have hm_prod : Measurable (fun y : ℝ =>
        ENNReal.ofReal (lr s Δ σ2 b y) *
          (snoc ⁻¹' S).indicator (1 : Hist 2 t × (Fin 2 × ℝ) → ℝ≥0∞) (h, b, y)) :=
      (measurable_lr s Δ σ2 b).mul (hm_ind b)
    rw [← lintegral_const_mul _ hm_prod]
    refine lintegral_congr fun y => ?_
    by_cases hmem : (h, (b, y)) ∈ snoc ⁻¹' S
    · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      exact (pathLR_snoc s Δ σ2 t h b y).symm
    · simp [Set.indicator_of_notMem hmem]

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hfs, heq⟩ := ih fun j hj => hf j (mem_insert_of_mem hj)
    have hfi : Integrable (f i) μ := hf i (mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp only [sum_insert hi]
      exact hfi.add hfs
    · simp only [sum_insert hi]
      rw [integral_add hfi hfs, heq]

private lemma regret_pos_eq {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {σ2 : ℝ≥0} (π : Policy 2) :
    regret (inst 1 Δ σ2) π T =
      Δ * ∑ j : Fin T, (law (inst 1 Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 1} := by
  have _ : IsProbabilityMeasure (law (inst 1 Δ σ2) π T) := isProb_law _ (isProb_inst 1 Δ σ2) π T
  unfold regret
  rw [iSup_mean_inst hΔ (Or.inl rfl) σ2]
  have hterm : ∀ (h : Hist 2 T) (j : Fin T),
      Δ / 2 - mean (inst 1 Δ σ2) (h j).1 =
        Set.indicator {h : Hist 2 T | (h j).1 = 1} (fun _ => Δ) h := fun h j => by
    rcases fin2_cases (h j).1 with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [h0]), h0, mean_inst_zero]; ring
    · rw [Set.indicator_of_mem (by simp [h1]), h1, mean_inst_one]; ring
  simp_rw [hterm]
  have hm : ∀ j ∈ (univ : Finset (Fin T)),
      Integrable (fun h : Hist 2 T => Set.indicator {h : Hist 2 T | (h j).1 = 1} (fun _ => Δ) h)
        (law (inst 1 Δ σ2) π T) := fun j _ => by
    have hms : MeasurableSet {h : Hist 2 T | (h j).1 = 1} :=
      (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton 1)
    exact (integrable_const Δ).indicator hms
  rw [(integral_finset_sum_local univ _ hm).2]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hms : MeasurableSet {h : Hist 2 T | (h j).1 = 1} :=
    (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton 1)
  rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_comm]

private lemma regret_neg_eq {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) {σ2 : ℝ≥0} (π : Policy 2) :
    regret (inst (-1) Δ σ2) π T =
      Δ * ∑ j : Fin T, (law (inst (-1) Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 0} := by
  have _ : IsProbabilityMeasure (law (inst (-1) Δ σ2) π T) :=
    isProb_law _ (isProb_inst (-1) Δ σ2) π T
  unfold regret
  rw [iSup_mean_inst hΔ (Or.inr rfl) σ2]
  have hterm : ∀ (h : Hist 2 T) (j : Fin T),
      Δ / 2 - mean (inst (-1) Δ σ2) (h j).1 =
        Set.indicator {h : Hist 2 T | (h j).1 = 0} (fun _ => Δ) h := fun h j => by
    rcases fin2_cases (h j).1 with h0 | h1
    · rw [Set.indicator_of_mem (by simp [h0]), h0, mean_inst_zero]; ring
    · rw [Set.indicator_of_notMem (by simp [h1]), h1, mean_inst_one]; ring
  simp_rw [hterm]
  have hm : ∀ j ∈ (univ : Finset (Fin T)),
      Integrable (fun h : Hist 2 T => Set.indicator {h : Hist 2 T | (h j).1 = 0} (fun _ => Δ) h)
        (law (inst (-1) Δ σ2) π T) := fun j _ => by
    have hms : MeasurableSet {h : Hist 2 T | (h j).1 = 0} :=
      (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton 0)
    exact (integrable_const Δ).indicator hms
  rw [(integral_finset_sum_local univ _ hm).2]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hms : MeasurableSet {h : Hist 2 T | (h j).1 = 0} :=
    (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton 0)
  rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_comm]

private lemma two_point_error_ge {T : ℕ} {Δ : ℝ} {σ2 : ℝ≥0} (hσ2 : 0 < σ2)
    (π : Policy 2) (j : Fin T) :
    (1 / 2 : ℝ) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ))) ≤
      (law (inst 1 Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 1} +
        (law (inst (-1) Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 0} := by
  let M := law (inst 0 Δ σ2) π T
  have hM : IsProbabilityMeasure M := isProb_law _ (isProb_inst 0 Δ σ2) π T
  have hP1 : IsProbabilityMeasure (law (inst 1 Δ σ2) π T) := isProb_law _ (isProb_inst 1 Δ σ2) π T
  have hP2 : IsProbabilityMeasure (law (inst (-1) Δ σ2) π T) :=
    isProb_law _ (isProb_inst (-1) Δ σ2) π T
  let E : Set (Hist 2 T) := {h | (h j).1 = 1}
  have hE : MeasurableSet E := (measurable_fst.comp (measurable_pi_apply j)) (measurableSet_singleton 1)
  have hEc : Eᶜ = {h : Hist 2 T | (h j).1 = 0} := by
    ext h; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq]
    match (h j).1 with | 0 => simp | 1 => simp
  let B : ℝ := Real.exp (-(T : ℝ) * Δ ^ 2 / (8 * (σ2 : ℝ)))
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_sq : B ^ 2 = Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ))) := by
    dsimp [B]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hp_mul : ∀ h : Hist 2 T,
      pathLRReal 1 Δ σ2 T h * pathLRReal (-1) Δ σ2 T h = B ^ 2 := fun h => by
    dsimp [pathLRReal]
    rw [← prod_mul_distrib]
    simp_rw [lr_mul_symm]
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    rw [hB_sq]
    congr 1
    ring
  have hbound : ∀ c : ℝ, 0 < c →
      2 * c * B ≤ c ^ 2 * ((law (inst 1 Δ σ2) π T).real E +
        (law (inst (-1) Δ σ2) π T).real Eᶜ) + 2 := fun c hc => by
    have hp1_eq : law (inst 1 Δ σ2) π T = M.withDensity (pathLR 1 Δ σ2 T) :=
      law_eq_withDensity (Or.inl rfl) hσ2 π T
    have hp2_eq : law (inst (-1) Δ σ2) π T = M.withDensity (pathLR (-1) Δ σ2 T) :=
      law_eq_withDensity (Or.inr rfl) hσ2 π T
    have hE_meas : (law (inst 1 Δ σ2) π T) E =
        ∫⁻ h, E.indicator (pathLR 1 Δ σ2 T) h ∂M := by
      rw [hp1_eq, withDensity_apply _ hE, ← lintegral_indicator hE]
    have hEc_meas : (law (inst (-1) Δ σ2) π T) Eᶜ =
        ∫⁻ h, Eᶜ.indicator (pathLR (-1) Δ σ2 T) h ∂M := by
      rw [hp2_eq, withDensity_apply _ hE.compl, ← lintegral_indicator hE.compl]
    have hu_meas : (1 : ℝ≥0∞) = ∫⁻ h, pathLR 1 Δ σ2 T h ∂M := by
      rw [← measure_univ (μ := law (inst 1 Δ σ2) π T), hp1_eq, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ]
    have hv_meas : (1 : ℝ≥0∞) = ∫⁻ h, pathLR (-1) Δ σ2 T h ∂M := by
      rw [← measure_univ (μ := law (inst (-1) Δ σ2) π T), hp2_eq, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ]
    have hpt : ∀ h : Hist 2 T,
        ENNReal.ofReal (2 * c * B) ≤
          ENNReal.ofReal (c ^ 2) * (E.indicator (pathLR 1 Δ σ2 T) h +
            Eᶜ.indicator (pathLR (-1) Δ σ2 T) h) +
          (pathLR 1 Δ σ2 T h + pathLR (-1) Δ σ2 T h) := fun h => by
      let u := pathLRReal 1 Δ σ2 T h
      let v := pathLRReal (-1) Δ σ2 T h
      have hu_pos : 0 < u := pathLRReal_pos 1 Δ σ2 T h
      have hv_pos : 0 < v := pathLRReal_pos (-1) Δ σ2 T h
      have huv : u * v = B ^ 2 := hp_mul h
      have hreal : 2 * c * B ≤ c ^ 2 * (if h ∈ E then u else v) + (u + v) := by
        by_cases hmem : h ∈ E
        · rw [ite_eq_left hmem]
          have hsq : 0 ≤ (c * u - B) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (c * u - B) ^ 2 / u := div_nonneg hsq hu_pos.le
          have hid : (c * u - B) ^ 2 / u = c ^ 2 * u - 2 * c * B + v := by
            calc
              (c * u - B) ^ 2 / u = (c ^ 2 * u ^ 2 - 2 * c * B * u + B ^ 2) / u := by ring
              _ = (c ^ 2 * u ^ 2 - 2 * c * B * u + u * v) / u := by rw [← huv]
              _ = c ^ 2 * u - 2 * c * B + v := by field_simp [hu_pos.ne']
          linarith [hid, hdiv, hv_pos, hu_pos]
        · rw [ite_eq_right hmem]
          have hsq : 0 ≤ (c * v - B) ^ 2 := sq_nonneg _
          have hdiv : 0 ≤ (c * v - B) ^ 2 / v := div_nonneg hsq hv_pos.le
          have hid : (c * v - B) ^ 2 / v = c ^ 2 * v - 2 * c * B + u := by
            calc
              (c * v - B) ^ 2 / v = (c ^ 2 * v ^ 2 - 2 * c * B * v + B ^ 2) / v := by ring
              _ = (c ^ 2 * v ^ 2 - 2 * c * B * v + u * v) / v := by rw [← huv]
              _ = c ^ 2 * v - 2 * c * B + u := by field_simp [hv_pos.ne']
          linarith [hid, hdiv, hv_pos, hu_pos]
      have hif : E.indicator (pathLR 1 Δ σ2 T) h + Eᶜ.indicator (pathLR (-1) Δ σ2 T) h =
          ENNReal.ofReal (if h ∈ E then u else v) := by
        by_cases hmem : h ∈ E
        · simp [hmem, pathLR, u]
        · simp [hmem, pathLR, v]
      rw [hif, pathLR, pathLR]
      rw [← ENNReal.ofReal_mul (sq_nonneg c),
        ← ENNReal.ofReal_add hu_pos.le hv_pos.le,
        ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg c) (by split_ifs <;> linarith [hu_pos, hv_pos]))
          (add_nonneg hu_pos.le hv_pos.le)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hint : (∫⁻ _ : Hist 2 T, ENNReal.ofReal (2 * c * B) ∂M) ≤ _ := lintegral_mono hpt
    rw [lintegral_const, measure_univ, mul_one] at hint
    have hm1 : Measurable (fun h => ENNReal.ofReal (c ^ 2) *
        (E.indicator (pathLR 1 Δ σ2 T) h + Eᶜ.indicator (pathLR (-1) Δ σ2 T) h)) :=
      Measurable.const_mul
        (((measurable_pathLR 1 Δ σ2 T).indicator hE).add
          ((measurable_pathLR (-1) Δ σ2 T).indicator hE.compl)) _
    have hm2 : Measurable (fun h => pathLR 1 Δ σ2 T h + pathLR (-1) Δ σ2 T h) :=
      (measurable_pathLR 1 Δ σ2 T).add (measurable_pathLR (-1) Δ σ2 T)
    have hm_ind_sum : Measurable (fun h : Hist 2 T =>
        E.indicator (pathLR 1 Δ σ2 T) h + Eᶜ.indicator (pathLR (-1) Δ σ2 T) h) :=
      ((measurable_pathLR 1 Δ σ2 T).indicator hE).add
        ((measurable_pathLR (-1) Δ σ2 T).indicator hE.compl)
    have hm_ind1 : Measurable (fun h : Hist 2 T => E.indicator (pathLR 1 Δ σ2 T) h) :=
      (measurable_pathLR 1 Δ σ2 T).indicator hE
    rw [lintegral_add_left hm1, lintegral_const_mul _ hm_ind_sum] at hint
    rw [lintegral_add_left hm_ind1] at hint
    rw [lintegral_add_left (measurable_pathLR 1 Δ σ2 T)] at hint
    rw [← hE_meas, ← hEc_meas, ← hu_meas, ← hv_meas] at hint
    have hint_real := ENNReal.toReal_mono (by finiteness) hint
    rw [ENNReal.toReal_ofReal (by positivity)] at hint_real
    have hE_ne : (law (inst 1 Δ σ2) π T) E ≠ ⊤ := measure_ne_top _ _
    have hEc_ne : (law (inst (-1) Δ σ2) π T) Eᶜ ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hE_ne, hEc_ne⟩))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩)] at hint_real
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c), ENNReal.toReal_add hE_ne hEc_ne,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at hint_real
    norm_num at hint_real
    simpa [Measure.real_def] using hint_real
  by_contra hlt
  push Not at hlt
  rw [← hB_sq] at hlt
  have hb := hbound (2 / B) (div_pos (by norm_num) hB_pos)
  have h1 : 2 * (2 / B) * B = 4 := by field_simp [hB_pos.ne']; norm_num
  have h2 : (2 / B) ^ 2 * ((law (inst 1 Δ σ2) π T).real E +
      (law (inst (-1) Δ σ2) π T).real Eᶜ) + 2 < 4 := by
    have hsq_pos : 0 < (2 / B) ^ 2 := sq_pos_of_pos (div_pos (by norm_num) hB_pos)
    have hr := mul_lt_mul_of_pos_left hlt hsq_pos
    have hval : (2 / B) ^ 2 * (1 / 2 * B ^ 2) = 2 := by field_simp [hB_pos.ne']
    rw [← hEc] at hr
    linarith [hr, hval]
  linarith [hb, h1, h2]

private lemma cfac_le_exp_neg {v : ℝ} (hv : 0 ≤ v) :
    cfac v ≤ Real.exp (-v / 2) := by
  have hexp_ge : 1 ≤ Real.exp v := Real.one_le_exp hv
  let u : ℝ := Real.sqrt ((Real.exp v - 1) / 2)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = (Real.exp v - 1) / 2 := Real.sq_sqrt (by linarith)
  have hexp_eq : Real.exp v = 1 + 2 * u ^ 2 := by linarith [hu_sq]
  have hpoly : 0 ≤ u * (u ^ 2 + (u - 1) ^ 2) :=
    mul_nonneg hu_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg (u - 1)))
  have hle_inv : 1 - u ≤ 1 / Real.exp v := by
    rw [le_div_iff₀ (Real.exp_pos v), hexp_eq]
    linarith [hpoly]
  have hinv_le : 1 / Real.exp v ≤ Real.exp (-v / 2) := by
    rw [one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [hv])
  change 1 - u ≤ Real.exp (-v / 2)
  linarith [hle_inv, hinv_le]

theorem lower_solution : Boundless.Problems.OL.LinearBoBGap.Lower := by
  intro T Δ σ2 hT hΔ _hΔ2 hσ2 π
  have hpos := regret_pos_eq (T := T) (σ2 := σ2) hΔ π
  have hneg := regret_neg_eq (T := T) (σ2 := σ2) hΔ π
  have hsum : (Δ * T / 2) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ))) ≤
      regret (inst 1 Δ σ2) π T + regret (inst (-1) Δ σ2) π T := by
    rw [hpos, hneg, ← mul_add, ← sum_add_distrib]
    have hbh : (T : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ)))) ≤
        ∑ j : Fin T, ((law (inst 1 Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 1} +
          (law (inst (-1) Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 0}) := by
      calc
        (T : ℝ) * ((1 / 2 : ℝ) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ))))
            = ∑ _j : Fin T, ((1 / 2 : ℝ) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ)))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin T, ((law (inst 1 Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 1} +
              (law (inst (-1) Δ σ2) π T).real {h : Hist 2 T | (h j).1 = 0}) :=
              sum_le_sum fun j _ => two_point_error_ge hσ2 π j
    have hm := mul_le_mul_of_nonneg_left hbh hΔ.le
    linarith [hm]
  have hmax : (Δ * T / 4) * Real.exp (-(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ))) ≤
      max (regret (inst 1 Δ σ2) π T) (regret (inst (-1) Δ σ2) π T) := by
    have h1 := le_max_left (regret (inst 1 Δ σ2) π T) (regret (inst (-1) Δ σ2) π T)
    have h2 := le_max_right (regret (inst 1 Δ σ2) π T) (regret (inst (-1) Δ σ2) π T)
    linarith [hsum, h1, h2]
  have hv_nonneg : 0 ≤ (T : ℝ) * Δ ^ 2 / (2 * (σ2 : ℝ)) := by positivity
  have hexp_eq : -(T : ℝ) * Δ ^ 2 / (4 * (σ2 : ℝ)) = -((T : ℝ) * Δ ^ 2 / (2 * (σ2 : ℝ))) / 2 := by
    ring
  rw [hexp_eq] at hmax
  refine ⟨?_, ?_⟩
  · have hc := cfac_le_exp_neg hv_nonneg
    have hΔT : 0 ≤ Δ * (T : ℝ) / 4 := by positivity
    exact (mul_le_mul_of_nonneg_left hc hΔT).trans hmax
  · intro hsmall
    have hv_le : (T : ℝ) * Δ ^ 2 / (2 * (σ2 : ℝ)) ≤ 1 / 2 := by
      have hσ2r : (0 : ℝ) < (σ2 : ℝ) := hσ2
      rw [div_le_iff₀ (by positivity)]
      linarith [hsmall]
    have hexp_lower : (3 / 4 : ℝ) ≤ Real.exp (-((T : ℝ) * Δ ^ 2 / (2 * (σ2 : ℝ))) / 2) := by
      have h1 : (3 / 4 : ℝ) = (-1 / 4 : ℝ) + 1 := by norm_num
      have h2 := Real.add_one_le_exp (-1 / 4 : ℝ)
      have h3 : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (-((T : ℝ) * Δ ^ 2 / (2 * (σ2 : ℝ))) / 2) :=
        Real.exp_le_exp.mpr (by linarith [hv_le])
      linarith [h1, h2, h3]
    have hΔT : 0 ≤ Δ * (T : ℝ) := by positivity
    have hnum : (0.1076 : ℝ) * Δ * (T : ℝ) ≤ (Δ * (T : ℝ) / 4) * (3 / 4) := by
      nlinarith [hΔT]
    have hmul := mul_le_mul_of_nonneg_left hexp_lower (by positivity : 0 ≤ Δ * (T : ℝ) / 4)
    linarith [hnum, hmul, hmax]

end CS_H_OL_0062_Lower

theorem BR.solution : Boundless.Problems.OL.LinearBoBGap.Lower :=
  CS_H_OL_0062_Lower.lower_solution
