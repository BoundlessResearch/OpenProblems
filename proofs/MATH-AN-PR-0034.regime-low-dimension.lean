import Boundless.Problems.Curated.SylvesterRandomSimplexVolume

namespace SylvesterLowDimProof

open MeasureTheory Boundless.Problems.Curated.SylvesterRandomSimplexVolume

private lemma sigmaFinite_smul {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (c : ENNReal) (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by
  refine ⟨⟨{
    set := spanningSets μ
    set_mem := fun _ => trivial
    finite := fun n => ?_
    spanning := iUnion_spanningSets μ
  }⟩⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_spanningSets_lt_top μ n)

private lemma image_convexHull_affine {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) (s : Set (E d)) :
    (fun x => T x + b) '' convexHull ℝ s = convexHull ℝ ((fun x => T x + b) '' s) := by
  have hcomb : ∀ (x y : E d) (a c : ℝ), a + c = 1 →
      T (a • x + c • y) + b = a • (T x + b) + c • (T y + b) := by
    intro x y a c hac
    have hb : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
    calc T (a • x + c • y) + b
        = a • T x + c • T y + (a • b + c • b) := by rw [map_add, map_smul, map_smul, hb]
      _ = a • (T x + b) + c • (T y + b) := by rw [smul_add, smul_add]; abel
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsub : convexHull ℝ s ⊆ (fun z => T z + b) ⁻¹' convexHull ℝ ((fun z => T z + b) '' s) := by
      refine convexHull_min ?_ ?_
      · intro z hz
        exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
      · intro u hu v hv a c ha hc hac
        change T (a • u + c • v) + b ∈ convexHull ℝ ((fun z => T z + b) '' s)
        rw [hcomb u v a c hac]
        exact convex_convexHull ℝ _ hu hv ha hc hac
    exact hsub hx
  · refine convexHull_min (Set.image_mono (subset_convexHull ℝ s)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a c ha hc hac
    refine ⟨a • x + c • y, convex_convexHull ℝ _ hx hy ha hc hac, ?_⟩
    exact hcomb x y a c hac

private noncomputable def affineHomeo {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) : E d ≃ₜ E d :=
  T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)

private noncomputable def affineMeasEquiv {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) : E d ≃ᵐ E d :=
  (affineHomeo T b).toMeasurableEquiv

private noncomputable def unitBallPC (d : ℕ) : TopologicalSpace.PositiveCompacts (E d) where
  carrier := Metric.closedBall (0 : E d) 1
  isCompact' := isCompact_closedBall (0 : E d) 1
  interior_nonempty' :=
    ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E d) 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

private lemma unitBall_vol_pos (d : ℕ) : 0 < volume (Metric.closedBall (0 : E d) 1) :=
  lt_of_lt_of_le
    (IsOpen.measure_pos volume Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩)
    (measure_mono Metric.ball_subset_closedBall)

private lemma unitBall_vol_lt_top (d : ℕ) : volume (Metric.closedBall (0 : E d) 1) < ⊤ :=
  (isCompact_closedBall (0 : E d) 1).measure_lt_top

private noncomputable def haarScale {d : ℕ} (T : E d ≃ₗ[ℝ] E d) : ENNReal :=
  volume ((T : E d → E d) '' Metric.closedBall (0 : E d) 1) /
    volume (Metric.closedBall (0 : E d) 1)

private lemma map_linearEquiv_volume {d : ℕ} (T : E d ≃ₗ[ℝ] E d) :
    Measure.map (affineMeasEquiv T 0) volume = haarScale T.symm • volume := by
  let L : E d ≃L[ℝ] E d := T.toContinuousLinearEquiv
  have hAeq : (affineMeasEquiv T 0 : E d → E d) = (L : E d → E d) := by
    funext x
    change T x + 0 = T x
    simp
  rw [hAeq]
  have hhaar : (Measure.map (L : E d → E d) volume).IsAddHaarMeasure :=
    L.isAddHaarMeasure_map volume
  have hsf : SigmaFinite (Measure.map (L : E d → E d) volume) := hhaar.sigmaFinite
  have hli : (Measure.map (L : E d → E d) volume).IsAddLeftInvariant :=
    hhaar.toIsAddLeftInvariant
  let K₀ := unitBallPC d
  have hu1 := Measure.addHaarMeasure_unique (Measure.map (L : E d → E d) volume) K₀
  have hu2 := Measure.addHaarMeasure_unique (volume : Measure (E d)) K₀
  have hKpos : (volume : Measure (E d)) (K₀ : Set (E d)) ≠ 0 := (unitBall_vol_pos d).ne'
  have hKtop : (volume : Measure (E d)) (K₀ : Set (E d)) ≠ ⊤ := (unitBall_vol_lt_top d).ne
  have hpre : (L : E d → E d) ⁻¹' (K₀ : Set (E d)) =
      (T.symm : E d → E d) '' Metric.closedBall (0 : E d) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨T x, hx, T.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change T (T.symm y) ∈ Metric.closedBall (0 : E d) 1
      rwa [T.apply_symm_apply]
  have hmapK : (Measure.map (L : E d → E d) volume) (K₀ : Set (E d)) =
      haarScale T.symm * volume (K₀ : Set (E d)) := by
    rw [Measure.map_apply L.continuous.measurable K₀.isCompact.measurableSet, hpre]
    dsimp only [haarScale, K₀, unitBallPC]
    exact (ENNReal.div_mul_cancel hKpos hKtop).symm
  calc Measure.map (L : E d → E d) volume
      = (Measure.map (L : E d → E d) volume) (K₀ : Set (E d)) • Measure.addHaarMeasure K₀ := hu1
    _ = (haarScale T.symm * volume (K₀ : Set (E d))) • Measure.addHaarMeasure K₀ := by rw [hmapK]
    _ = haarScale T.symm • (volume (K₀ : Set (E d)) • Measure.addHaarMeasure K₀) :=
        mul_smul _ _ _
    _ = haarScale T.symm • volume := by rw [← hu2]

private lemma map_affineMeasEquiv_volume {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) :
    Measure.map (affineMeasEquiv T b) volume = haarScale T.symm • volume := by
  have hadd_meas : Measurable (fun y : E d => y + b) :=
    (continuous_id.add continuous_const).measurable
  have hcomp : (affineMeasEquiv T b : E d → E d) =
      (fun y : E d => y + b) ∘ (affineMeasEquiv T 0 : E d → E d) := by
    funext x
    change T x + b = (T x + 0) + b
    simp
  rw [hcomp, ← Measure.map_map hadd_meas (affineMeasEquiv T 0).measurable,
    map_linearEquiv_volume, Measure.map_smul _ hadd_meas.aemeasurable]
  congr 1
  ext s hs
  rw [Measure.map_apply hadd_meas hs, measure_preimage_add_right]

private lemma volume_image_affine {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) (s : Set (E d)) :
    volume ((fun x => T x + b) '' s) = haarScale T * volume s := by
  let e : E d ≃ᵐ E d := affineMeasEquiv T.symm (-(T.symm b))
  have hpre : (fun x => T x + b) '' s = e ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change T.symm (T x + b) + (-(T.symm b)) ∈ s
      rw [map_add, T.symm_apply_apply]
      simpa [add_assoc] using hx
    · intro hy
      refine ⟨e y, hy, ?_⟩
      change T (T.symm y + (-(T.symm b))) + b = y
      rw [map_add, map_neg, T.apply_symm_apply, T.apply_symm_apply]
      abel
  rw [hpre, ← e.measurableEmbedding.map_apply volume s, map_affineMeasEquiv_volume,
    smul_apply, smul_eq_mul]
  rfl

private lemma haarScale_ne_zero {d : ℕ} (T : E d ≃ₗ[ℝ] E d) : haarScale T ≠ 0 := by
  dsimp only [haarScale]
  have hne : (volume ((T : E d → E d) '' Metric.closedBall (0 : E d) 1)) ≠ 0 := by
    let e : E d ≃ₜ E d := T.toContinuousLinearEquiv.toHomeomorph
    have hopen : IsOpen (e '' Metric.ball (0 : E d) 1) :=
      e.isOpenMap _ Metric.isOpen_ball
    have hnonempty : (e '' Metric.ball (0 : E d) 1).Nonempty :=
      ⟨e 0, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
    have hsub : e '' Metric.ball (0 : E d) 1 ⊆ (T : E d → E d) '' Metric.closedBall (0 : E d) 1 :=
      Set.image_mono Metric.ball_subset_closedBall
    exact (lt_of_lt_of_le (IsOpen.measure_pos volume hopen hnonempty) (measure_mono hsub)).ne'
  exact ENNReal.div_ne_zero.mpr ⟨hne, (unitBall_vol_lt_top d).ne⟩

private lemma haarScale_ne_top {d : ℕ} (T : E d ≃ₗ[ℝ] E d) : haarScale T ≠ ⊤ := by
  dsimp only [haarScale]
  have hlt : volume ((T : E d → E d) '' Metric.closedBall (0 : E d) 1) < ⊤ :=
    ((isCompact_closedBall (0 : E d) 1).image T.toContinuousLinearEquiv.continuous).measure_lt_top
  exact ENNReal.div_ne_top hlt.ne (unitBall_vol_pos d).ne'

private lemma haarScale_refl (d : ℕ) : haarScale (LinearEquiv.refl ℝ (E d)) = 1 := by
  dsimp only [haarScale]
  have himg : (LinearEquiv.refl ℝ (E d) : E d → E d) '' Metric.closedBall (0 : E d) 1 =
      Metric.closedBall (0 : E d) 1 := Set.image_id _
  rw [himg]
  exact ENNReal.div_self (unitBall_vol_pos d).ne' (unitBall_vol_lt_top d).ne

private lemma haarScale_trans {d : ℕ} (T1 T2 : E d ≃ₗ[ℝ] E d) :
    haarScale (T1.trans T2) = haarScale T2 * haarScale T1 := by
  have hcomp : ((T1.trans T2 : E d ≃ₗ[ℝ] E d) : E d → E d) '' Metric.closedBall (0 : E d) 1 =
      (fun x => T2 x + 0) '' ((fun x => T1 x + 0) '' Metric.closedBall (0 : E d) 1) := by
    ext y
    simp only [Set.mem_image, add_zero, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have h1 : volume ((fun x => (T1.trans T2) x + 0) '' Metric.closedBall (0 : E d) 1) =
      haarScale (T1.trans T2) * volume (Metric.closedBall (0 : E d) 1) :=
    volume_image_affine (T1.trans T2) 0 _
  have h2 : volume ((fun x => (T1.trans T2) x + 0) '' Metric.closedBall (0 : E d) 1) =
      (haarScale T2 * haarScale T1) * volume (Metric.closedBall (0 : E d) 1) := by
    have htmp : (fun x => (T1.trans T2) x + 0) '' Metric.closedBall (0 : E d) 1 =
        (fun x => T2 x + 0) '' ((fun x => T1 x + 0) '' Metric.closedBall (0 : E d) 1) := by
      simpa only [add_zero] using hcomp
    rw [htmp, volume_image_affine, volume_image_affine, mul_assoc]
  have heq : haarScale (T1.trans T2) * volume (Metric.closedBall (0 : E d) 1) =
      (haarScale T2 * haarScale T1) * volume (Metric.closedBall (0 : E d) 1) :=
    h1.symm.trans h2
  exact (ENNReal.mul_left_inj (unitBall_vol_pos d).ne' (unitBall_vol_lt_top d).ne).mp heq

private lemma haarScale_symm_mul {d : ℕ} (T : E d ≃ₗ[ℝ] E d) :
    haarScale T * haarScale T.symm = 1 := by
  rw [← haarScale_trans T.symm T]
  have h : T.symm.trans T = LinearEquiv.refl ℝ (E d) := LinearEquiv.symm_trans_self T
  rw [h, haarScale_refl]

private lemma pi_smul_measure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (c : ENNReal) (hc : c ≠ ⊤) :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  have : ∀ i, SigmaFinite (c • μ i) := fun i => sigmaFinite_smul (μ i) c hc
  refine Measure.pi_eq fun s _ => ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

private lemma ratio_image_affine {d : ℕ} (T : E d ≃ₗ[ℝ] E d) (b : E d) (K : Set (E d)) :
    ratio ((fun x => T x + b) '' K) = ratio K := by
  let A : E d ≃ᵐ E d := affineMeasEquiv T b
  let Φ : (Fin (d + 1) → E d) ≃ᵐ (Fin (d + 1) → E d) :=
    MeasurableEquiv.piCongrRight (fun _ => A)
  have hc_pos : 0 < (haarScale T).toReal :=
    ENNReal.toReal_pos (haarScale_ne_zero T) (haarScale_ne_top T)
  have hmapA : Measure.map A volume = haarScale T.symm • volume :=
    map_affineMeasEquiv_volume T b
  have hc_ne_top : haarScale T.symm ≠ ⊤ := haarScale_ne_top T.symm
  have hsf : ∀ _ : Fin (d + 1), SigmaFinite (Measure.map A (volume : Measure (E d))) := fun _ => by
    rw [hmapA]
    exact sigmaFinite_smul volume _ hc_ne_top
  have hmapΦ : Measure.map Φ (volume : Measure (Fin (d + 1) → E d)) =
      (haarScale T.symm) ^ (d + 1) • volume := by
    change Measure.map (fun x i => A (x i)) (Measure.pi fun _ => volume) = _
    rw [Measure.pi_map_pi (hμ := hsf) (fun _ => A.measurable.aemeasurable)]
    simp_rw [hmapA]
    rw [pi_smul_measure _ _ hc_ne_top, Fintype.card_fin]
    rfl
  have hvol_eq : (volume : Measure (Fin (d + 1) → E d)) =
      (haarScale T) ^ (d + 1) • Measure.map Φ volume := by
    rw [hmapΦ, smul_smul, ← mul_pow, haarScale_symm_mul, one_pow, one_smul]
  let S_img : Set (Fin (d + 1) → E d) := Set.univ.pi (fun _ => (fun x => T x + b) '' K)
  let S_src : Set (Fin (d + 1) → E d) := Set.univ.pi (fun _ => K)
  have hΦ_apply : ∀ (x : Fin (d + 1) → E d) (i : Fin (d + 1)), Φ x i = T (x i) + b :=
    fun _ _ => rfl
  have hpre : Φ ⁻¹' S_img = S_src := by
    ext x
    simp only [Set.mem_preimage, S_img, S_src, Set.mem_univ_pi]
    constructor
    · intro hx i
      rcases hx i with ⟨y, hy, hyeq⟩
      rw [hΦ_apply] at hyeq
      have h1 : T y = T (x i) := by
        have h2 := congrArg (fun z => z + (-b)) hyeq
        simpa [add_assoc] using h2
      rwa [T.injective h1] at hy
    · intro hx i
      exact ⟨x i, hx i, rfl⟩
  have hnum : ∫ y in S_img, (volume (convexHull ℝ (Set.range y))).toReal =
      (haarScale T).toReal ^ (d + 2) *
        ∫ x in S_src, (volume (convexHull ℝ (Set.range x))).toReal := by
    conv_lhs => rw [hvol_eq]
    rw [Measure.restrict_smul, integral_smul_measure]
    rw [Φ.measurableEmbedding.restrict_map, Φ.measurableEmbedding.integral_map, hpre]
    rw [smul_eq_mul, ENNReal.toReal_pow]
    have hfn : (fun x : Fin (d + 1) → E d => (volume (convexHull ℝ (Set.range (Φ x)))).toReal) =
        fun x => (haarScale T).toReal *
          (volume (convexHull ℝ (Set.range x))).toReal := by
      funext x
      have hrng : Set.range (Φ x) = (fun z => T z + b) '' Set.range x := by
        ext y
        simp only [Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨x i, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
      rw [hrng, ← image_convexHull_affine T b, volume_image_affine, ENNReal.toReal_mul]
    rw [hfn, integral_const_mul, ← mul_assoc, ← pow_succ]
  have hden : (volume ((fun x => T x + b) '' K)).toReal ^ (d + 2) =
      (haarScale T).toReal ^ (d + 2) * (volume K).toReal ^ (d + 2) := by
    rw [volume_image_affine, ENNReal.toReal_mul, mul_pow]
  unfold ratio
  change (∫ y in S_img, (volume (convexHull ℝ (Set.range y))).toReal) /
      (volume ((fun x => T x + b) '' K)).toReal ^ (d + 2) =
    (∫ x in S_src, (volume (convexHull ℝ (Set.range x))).toReal) / (volume K).toReal ^ (d + 2)
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero (d + 2) hc_pos.ne')]

private lemma stdSimplex_one_eq : stdSimplex 1 = {x : E 1 | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | ⟨i, rfl⟩)
      · simp
      · fin_cases i
        simp [EuclideanSpace.single]
    · intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · have : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
        rw [this]
        nlinarith [hx.1, hy.1]
      · have : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
        rw [this]
        nlinarith [hx.2, hy.2]
  · intro x hx
    have h0 : (0 : E 1) ∈ stdSimplex 1 :=
      subset_convexHull ℝ _ (Set.mem_insert 0 _)
    have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ stdSimplex 1 :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨0, rfl⟩)
    have hcomb : (1 - x 0) • (0 : E 1) + x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = x := by
      ext i
      fin_cases i
      simp [EuclideanSpace.single]
    rw [← hcomb]
    exact convex_convexHull ℝ _ h0 h1 (by linarith [hx.2]) hx.1 (by ring)

private lemma simplexMaximises_one : SimplexMaximises 1 := by
  intro K ⟨hcomp, hconv, p0, hp0⟩
  have hKne : K.Nonempty := ⟨p0, interior_subset hp0⟩
  have hfcont : Continuous (fun p : E 1 => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  obtain ⟨pmin, hpminK, hmin⟩ := hcomp.exists_isMinOn hKne hfcont.continuousOn
  obtain ⟨pmax, hpmaxK, hmax⟩ := hcomp.exists_isMaxOn hKne hfcont.continuousOn
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p0 hp0
  have hlt : pmin 0 < pmax 0 := by
    let v : E 1 := WithLp.toLp 2 (fun _ => ε / 2)
    have hvnorm : ‖v‖ = ε / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [v, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by linarith)
    have hplus : p0 + v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hvnorm]
      linarith))
    have hminus : p0 - v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hvnorm]
      linarith))
    have h1 : pmin 0 ≤ (p0 - v) 0 := hmin hminus
    have h2 : (p0 + v) 0 ≤ pmax 0 := hmax hplus
    have hm : (p0 - v) 0 = p0 0 - ε / 2 := rfl
    have hp : (p0 + v) 0 = p0 0 + ε / 2 := rfl
    linarith
  let c : ℝ := pmax 0 - pmin 0
  have hc : 0 < c := by linarith
  let T : E 1 ≃ₗ[ℝ] E 1 := LinearEquiv.smulOfNeZero ℝ (E 1) c hc.ne'
  have hKeq : (fun x : E 1 => T x + pmin) '' stdSimplex 1 = K := by
    ext y
    rw [stdSimplex_one_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcomb : (1 - x 0) • pmin + x 0 • pmax = T x + pmin := by
        ext i
        fin_cases i
        change (1 - x 0) * pmin 0 + x 0 * pmax 0 = c * x 0 + pmin 0
        dsimp only [c]
        ring
      dsimp only
      rw [← hcomb]
      exact hconv hpminK hpmaxK (by linarith [hx.2]) hx.1 (by ring)
    · intro hy
      have hymin : pmin 0 ≤ y 0 := hmin hy
      have hymax : y 0 ≤ pmax 0 := hmax hy
      let x : E 1 := WithLp.toLp 2 (fun _ => (y 0 - pmin 0) / c)
      refine ⟨x, ⟨div_nonneg (by linarith) hc.le, ?_⟩, ?_⟩
      · change (y 0 - pmin 0) / c ≤ 1
        rw [div_le_one hc]
        dsimp only [c]
        linarith
      · ext i
        fin_cases i
        change c * ((y 0 - pmin 0) / c) + pmin 0 = y 0
        field_simp [hc.ne']
        ring
  rw [← hKeq, ratio_image_affine]

private def det2 (u v : E 2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma det2_self (u : E 2) : det2 u u = 0 := by
  unfold det2
  ring

private lemma det2_cramer (u v w : E 2) :
    det2 u v • w = det2 w v • u + det2 u w • v := by
  ext i
  fin_cases i <;> simp [det2] <;> ring

private def lin2 (u v : E 2) : E 2 →ₗ[ℝ] E 2 where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private def shearLin (u : E 2) (c : ℝ) : E 2 →ₗ[ℝ] E 2 where
  toFun v := v + (c * det2 u v) • u
  map_add' x y := by
    ext i
    fin_cases i <;> simp [det2] <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [det2] <;> ring

private def shearLinEquiv (u : E 2) (c : ℝ) : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap (shearLin u c) (shearLin u (-c))
    (by
      ext v i
      fin_cases i <;> simp [shearLin, det2] <;> ring)
    (by
      ext v i
      fin_cases i <;> simp [shearLin, det2] <;> ring)

private lemma haarScale_eq_one_of_sq {T : E 2 ≃ₗ[ℝ] E 2}
    (hsq : haarScale T * haarScale T = 1) : haarScale T = 1 := by
  have hxpos : 0 < (haarScale T).toReal :=
    ENNReal.toReal_pos (haarScale_ne_zero T) (haarScale_ne_top T)
  have hxsq : (haarScale T).toReal * (haarScale T).toReal = 1 := by
    rw [← ENNReal.toReal_mul, hsq, ENNReal.toReal_one]
  have hx1 : (haarScale T).toReal = 1 := by nlinarith
  rw [← ENNReal.ofReal_toReal (haarScale_ne_top T), hx1, ENNReal.ofReal_one]

private lemma haarScale_invol {T : E 2 ≃ₗ[ℝ] E 2}
    (h : T.trans T = LinearEquiv.refl ℝ (E 2)) : haarScale T = 1 := by
  apply haarScale_eq_one_of_sq
  rw [← haarScale_trans, h, haarScale_refl]

private lemma haarScale_shearLinEquiv (u : E 2) (c : ℝ) :
    haarScale (shearLinEquiv u c) = 1 := by
  by_cases hu : u = 0
  · have hEq : shearLinEquiv u c = LinearEquiv.refl ℝ (E 2) := by
      ext v i
      simp [shearLinEquiv, shearLin, hu, det2]
    rw [hEq, haarScale_refl]
  · let s : ℝ := u 0 ^ 2 + u 1 ^ 2
    have hs : 0 < s := by
      by_contra hle
      have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      apply hu
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    let reflLin : E 2 →ₗ[ℝ] E 2 :=
      { toFun := fun v => WithLp.toLp 2
          ![((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s,
            (2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s]
        map_add' := fun x y => by
          ext i
          fin_cases i
          · change ((u 0 ^ 2 - u 1 ^ 2) * (x 0 + y 0) + 2 * u 0 * u 1 * (x 1 + y 1)) / s =
              ((u 0 ^ 2 - u 1 ^ 2) * x 0 + 2 * u 0 * u 1 * x 1) / s +
              ((u 0 ^ 2 - u 1 ^ 2) * y 0 + 2 * u 0 * u 1 * y 1) / s
            field_simp [hs.ne']
            ring
          · change (2 * u 0 * u 1 * (x 0 + y 0) + (u 1 ^ 2 - u 0 ^ 2) * (x 1 + y 1)) / s =
              (2 * u 0 * u 1 * x 0 + (u 1 ^ 2 - u 0 ^ 2) * x 1) / s +
              (2 * u 0 * u 1 * y 0 + (u 1 ^ 2 - u 0 ^ 2) * y 1) / s
            field_simp [hs.ne']
            ring
        map_smul' := fun a x => by
          ext i
          fin_cases i
          · change ((u 0 ^ 2 - u 1 ^ 2) * (a * x 0) + 2 * u 0 * u 1 * (a * x 1)) / s =
              a * (((u 0 ^ 2 - u 1 ^ 2) * x 0 + 2 * u 0 * u 1 * x 1) / s)
            field_simp [hs.ne']
          · change (2 * u 0 * u 1 * (a * x 0) + (u 1 ^ 2 - u 0 ^ 2) * (a * x 1)) / s =
              a * ((2 * u 0 * u 1 * x 0 + (u 1 ^ 2 - u 0 ^ 2) * x 1) / s)
            field_simp [hs.ne'] }
    have hRinv : reflLin.comp reflLin = LinearMap.id := by
      ext v i
      fin_cases i
      · change ((u 0 ^ 2 - u 1 ^ 2) *
              (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s) +
            2 * u 0 * u 1 *
              ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s)) / s = v 0
        field_simp [hs.ne']
        dsimp only [s]
        ring
      · change (2 * u 0 * u 1 *
              (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s) +
            (u 1 ^ 2 - u 0 ^ 2) *
              ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s)) / s = v 1
        field_simp [hs.ne']
        dsimp only [s]
        ring
    let R : E 2 ≃ₗ[ℝ] E 2 := LinearEquiv.ofLinearMap reflLin reflLin hRinv hRinv
    have hR1 : haarScale R = 1 := haarScale_invol (by
      ext v i
      have := congrArg (fun f : E 2 →ₗ[ℝ] E 2 => (f v) i) hRinv
      exact this)
    have hconj : (R.trans (shearLinEquiv u c)).trans R = (shearLinEquiv u c).symm := by
      ext v i
      fin_cases i
      · change ((u 0 ^ 2 - u 1 ^ 2) * ((((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s) +
              c * (u 0 * ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) -
                u 1 * (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s)) * u 0) +
            2 * u 0 * u 1 * (((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) +
              c * (u 0 * ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) -
                u 1 * (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s)) * u 1)) / s =
          v 0 + (-c) * (u 0 * v 1 - u 1 * v 0) * u 0
        field_simp [hs.ne']
        dsimp only [s]
        ring
      · change (2 * u 0 * u 1 * ((((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s) +
              c * (u 0 * ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) -
                u 1 * (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s)) * u 0) +
            (u 1 ^ 2 - u 0 ^ 2) * (((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) +
              c * (u 0 * ((2 * u 0 * u 1 * v 0 + (u 1 ^ 2 - u 0 ^ 2) * v 1) / s) -
                u 1 * (((u 0 ^ 2 - u 1 ^ 2) * v 0 + 2 * u 0 * u 1 * v 1) / s)) * u 1)) / s =
          v 1 + (-c) * (u 0 * v 1 - u 1 * v 0) * u 1
        field_simp [hs.ne']
        dsimp only [s]
        ring
    have heq := congrArg haarScale hconj
    rw [haarScale_trans, haarScale_trans, hR1, one_mul, mul_one] at heq
    apply haarScale_eq_one_of_sq
    calc haarScale (shearLinEquiv u c) * haarScale (shearLinEquiv u c)
        = haarScale (shearLinEquiv u c) * haarScale (shearLinEquiv u c).symm := by rw [heq]
      _ = 1 := haarScale_symm_mul (shearLinEquiv u c)

private def swapEquiv : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    (by ext v i; fin_cases i <;> rfl)
    (by ext v i; fin_cases i <;> rfl)

private lemma haarScale_swapEquiv : haarScale swapEquiv = 1 :=
  haarScale_invol (by ext v i; fin_cases i <;> rfl)

private def flip0Equiv : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap
    { toFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    { toFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    (by ext v i; fin_cases i <;> simp)
    (by ext v i; fin_cases i <;> simp)

private lemma haarScale_flip0Equiv : haarScale flip0Equiv = 1 :=
  haarScale_invol (by ext v i; fin_cases i <;> simp [flip0Equiv])

private noncomputable def diagEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a * v 0, b * v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [mul_left_comm] }
    { toFun := fun v => WithLp.toLp 2 ![a⁻¹ * v 0, b⁻¹ * v 1]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [mul_left_comm] }
    (by
      ext v i
      fin_cases i
      · change a * (a⁻¹ * v 0) = v 0
        field_simp [ha]
      · change b * (b⁻¹ * v 1) = v 1
        field_simp [hb])
    (by
      ext v i
      fin_cases i
      · change a⁻¹ * (a * v 0) = v 0
        field_simp [ha]
      · change b⁻¹ * (b * v 1) = v 1
        field_simp [hb])

private def unitSq : Set (E 2) :=
  {x : E 2 | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 < 1}

private lemma measurableSet_unitSq : MeasurableSet unitSq := by
  have hc0 : Continuous (fun x : E 2 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun x : E 2 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have h1 : MeasurableSet {x : E 2 | (0 : ℝ) ≤ x 0} :=
    (isClosed_le continuous_const hc0).measurableSet
  have h2 : MeasurableSet {x : E 2 | x 0 < (1 : ℝ)} :=
    (isOpen_lt hc0 continuous_const).measurableSet
  have h3 : MeasurableSet {x : E 2 | (0 : ℝ) ≤ x 1} :=
    (isClosed_le continuous_const hc1).measurableSet
  have h4 : MeasurableSet {x : E 2 | x 1 < (1 : ℝ)} :=
    (isOpen_lt hc1 continuous_const).measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

private lemma volume_unitSq_pos : 0 < volume unitSq := by
  let c : E 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hsub : Metric.ball c (1 / 4) ⊆ unitSq := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : ∀ i : Fin 2, |x i - c i| ≤ ‖x - c‖ := fun i => by
      have := PiLp.norm_apply_le (x - c) i
      simpa [Real.norm_eq_abs] using this
    have h0 : |x 0 - 1 / 2| < 1 / 4 := lt_of_le_of_lt (hcoord 0) hx
    have h1 : |x 1 - 1 / 2| < 1 / 4 := lt_of_le_of_lt (hcoord 1) hx
    rw [abs_lt] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact lt_of_lt_of_le
    (IsOpen.measure_pos volume Metric.isOpen_ball ⟨c, Metric.mem_ball_self (by norm_num)⟩)
    (measure_mono hsub)

private lemma volume_unitSq_lt_top : volume unitSq < ⊤ := by
  have hsub : unitSq ⊆ Metric.closedBall (0 : E 2) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : E 2) 2).measure_lt_top

private lemma haarScale_diag_nat (n : ℕ) (hn : 0 < n) :
    haarScale (diagEquiv (n : ℝ) 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero) =
      ENNReal.ofReal (n : ℝ) := by
  let e0 : E 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let piece : Fin n → Set (E 2) := fun k => (fun x => x + (k.1 : ℝ) • e0) '' unitSq
  have hpiece_pre : ∀ k : Fin n, piece k = (fun z : E 2 => z + (-(k.1 : ℝ)) • e0) ⁻¹' unitSq := by
    intro k
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (x + (k.1 : ℝ) • e0) + (-(k.1 : ℝ)) • e0 ∈ unitSq
      have : (x + (k.1 : ℝ) • e0) + (-(k.1 : ℝ)) • e0 = x := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rwa [this]
    · intro hy
      refine ⟨y + (-(k.1 : ℝ)) • e0, hy, ?_⟩
      dsimp only
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
  have hunion :
      (fun x => diagEquiv (n : ℝ) 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero x + 0) '' unitSq =
        ⋃ k : Fin n, piece k := by
    ext y
    simp only [Set.mem_image, add_zero, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hy0 : 0 ≤ (n : ℝ) * x 0 := mul_nonneg (Nat.cast_nonneg n) hx.1
      have hyn : (n : ℝ) * x 0 < (n : ℝ) := by
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        nlinarith [hx.2.1]
      let k : ℕ := Nat.floor ((n : ℝ) * x 0)
      have hkn : k < n := (Nat.floor_lt hy0).mpr hyn
      refine ⟨⟨k, hkn⟩, WithLp.toLp 2 ![(n : ℝ) * x 0 - (k : ℝ), x 1], ?_, ?_⟩
      · refine ⟨sub_nonneg.mpr (Nat.floor_le hy0), ?_, hx.2.2.1, hx.2.2.2⟩
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * x 0)
        change (n : ℝ) * x 0 - (k : ℝ) < 1
        linarith
      · ext i
        fin_cases i
        · change ((n : ℝ) * x 0 - (k : ℝ)) + (k : ℝ) * e0 0 = (n : ℝ) * x 0
          have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
          rw [he00]
          ring
        · change x 1 + (k : ℝ) * e0 1 = 1 * x 1
          have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
          rw [he01]
          ring
    · rintro ⟨k, x, hx, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by
        have : k.1 + 1 ≤ n := k.2
        exact_mod_cast this
      refine ⟨WithLp.toLp 2 ![(x 0 + (k.1 : ℝ)) / (n : ℝ), x 1], ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k.1]) hn_pos.le, ?_,
          hx.2.2.1, hx.2.2.2⟩
        change (x 0 + (k.1 : ℝ)) / (n : ℝ) < 1
        rw [div_lt_one hn_pos]
        linarith [hx.2.1]
      · ext i
        fin_cases i
        · change (n : ℝ) * ((x 0 + (k.1 : ℝ)) / (n : ℝ)) = x 0 + (k.1 : ℝ) * e0 0
          have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
          rw [he00]
          field_simp [hn_pos.ne']
        · change 1 * x 1 = x 1 + (k.1 : ℝ) * e0 1
          have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
          rw [he01]
          ring
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro k1 k2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x1, hx1, rfl⟩ ⟨x2, hx2, heq⟩
    have h0 := congrArg (fun z : E 2 => z 0) heq
    have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
    change x2 0 + (k2.1 : ℝ) * e0 0 = x1 0 + (k1.1 : ℝ) * e0 0 at h0
    rw [he00, mul_one, mul_one] at h0
    have hlt1 : (k1.1 : ℝ) < (k2.1 : ℝ) + 1 := by linarith [hx1.1, hx2.2.1]
    have hlt2 : (k2.1 : ℝ) < (k1.1 : ℝ) + 1 := by linarith [hx2.1, hx1.2.1]
    have hnat1 : k1.1 < k2.1 + 1 := by exact_mod_cast hlt1
    have hnat2 : k2.1 < k1.1 + 1 := by exact_mod_cast hlt2
    apply hne
    exact Fin.ext (by omega)
  have hmeas : ∀ k : Fin n, MeasurableSet (piece k) := fun k => by
    rw [hpiece_pre k]
    exact measurableSet_unitSq.preimage (continuous_id.add continuous_const).measurable
  have hvol_piece : ∀ k : Fin n, volume (piece k) = volume unitSq := fun k => by
    rw [hpiece_pre k, measure_preimage_add_right]
  have hlhs := volume_image_affine
    (diagEquiv (n : ℝ) 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero) 0 unitSq
  rw [hunion, measure_iUnion hdisj hmeas] at hlhs
  simp_rw [hvol_piece] at hlhs
  rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlhs
  have heq : haarScale (diagEquiv (n : ℝ) 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero) =
      (n : ENNReal) :=
    (ENNReal.mul_left_inj volume_unitSq_pos.ne' volume_unitSq_lt_top.ne).mp hlhs.symm
  rw [heq, ENNReal.ofReal_natCast]

private lemma haarScale_diag_pos (a : ℝ) (ha : 0 < a) :
    haarScale (diagEquiv a 1 ha.ne' one_ne_zero) = ENNReal.ofReal a := by
  have hmono : ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y), x ≤ y →
      haarScale (diagEquiv x 1 hx.ne' one_ne_zero) ≤
        haarScale (diagEquiv y 1 hy.ne' one_ne_zero) := by
    intro x y hx hy hxy
    have hsub : (fun z => diagEquiv x 1 hx.ne' one_ne_zero z + 0) '' unitSq ⊆
        (fun z => diagEquiv y 1 hy.ne' one_ne_zero z + 0) '' unitSq := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨WithLp.toLp 2 ![(x / y) * z 0, z 1], ?_, ?_⟩
      · refine ⟨mul_nonneg (div_nonneg hx.le hy.le) hz.1, ?_, hz.2.2.1, hz.2.2.2⟩
        have hdiv : x / y ≤ 1 := (div_le_one hy).mpr hxy
        change (x / y) * z 0 < 1
        nlinarith [hz.1, hz.2.1]
      · ext i
        fin_cases i
        · change y * ((x / y) * z 0) + 0 = x * z 0 + 0
          field_simp [hy.ne']
        · change 1 * z 1 + 0 = 1 * z 1 + 0
          rfl
    have hle := measure_mono (μ := (volume : Measure (E 2))) hsub
    rw [volume_image_affine, volume_image_affine] at hle
    have hle' := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (haarScale_ne_top _)) volume_unitSq_lt_top).ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hle'
    have hQpos : 0 < (volume unitSq).toReal :=
      ENNReal.toReal_pos volume_unitSq_pos.ne' volume_unitSq_lt_top.ne
    have hle_r : (haarScale (diagEquiv x 1 hx.ne' one_ne_zero)).toReal ≤
        (haarScale (diagEquiv y 1 hy.ne' one_ne_zero)).toReal :=
      le_of_mul_le_mul_right hle' hQpos
    exact (ENNReal.toReal_le_toReal (haarScale_ne_top _) (haarScale_ne_top _)).mp hle_r
  have hrat : ∀ (q : ℚ) (hq : 0 < q),
      haarScale (diagEquiv (q : ℝ) 1 (Rat.cast_pos.mpr hq).ne' one_ne_zero) =
        ENNReal.ofReal (q : ℝ) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    let p : ℕ := q.num.toNat
    have hp_pos : 0 < p := by omega
    have hd_pos : 0 < q.den := q.pos
    have hp_cast : (p : ℝ) = (q.num : ℝ) := by
      have : (p : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast this
    have hq_eq : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, hp_cast]
    let Tp := diagEquiv (p : ℝ) 1 (Nat.cast_ne_zero.mpr hp_pos.ne') one_ne_zero
    let Td := diagEquiv (q.den : ℝ) 1 (Nat.cast_ne_zero.mpr hd_pos.ne') one_ne_zero
    have htrans : diagEquiv (q : ℝ) 1 (Rat.cast_pos.mpr hq).ne' one_ne_zero =
        Td.symm.trans Tp := by
      ext v i
      fin_cases i
      · change (q : ℝ) * v 0 = (p : ℝ) * ((q.den : ℝ)⁻¹ * v 0)
        rw [hq_eq]
        ring
      · change 1 * v 1 = 1 * ((1 : ℝ)⁻¹ * v 1)
        ring
    rw [htrans, haarScale_trans]
    have hTp : haarScale Tp = ENNReal.ofReal (p : ℝ) := haarScale_diag_nat p hp_pos
    have hTd : haarScale Td = ENNReal.ofReal (q.den : ℝ) := haarScale_diag_nat q.den hd_pos
    have hTd_symm : haarScale Td.symm = (ENNReal.ofReal (q.den : ℝ))⁻¹ := by
      have hm := haarScale_symm_mul Td
      rw [hTd] at hm
      have hne0 : ENNReal.ofReal (q.den : ℝ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
      calc haarScale Td.symm
          = (ENNReal.ofReal (q.den : ℝ))⁻¹ * (ENNReal.ofReal (q.den : ℝ) * haarScale Td.symm) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
        _ = (ENNReal.ofReal (q.den : ℝ))⁻¹ := by rw [hm, mul_one]
    rw [hTp, hTd_symm, hq_eq, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg p),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd_pos)]
  let L : ℝ := (haarScale (diagEquiv a 1 ha.ne' one_ne_zero)).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hLa : L = a := by
    rcases lt_trichotomy L a with hlt | heq | hgt
    · exfalso
      obtain ⟨q, hLq, hqa⟩ := exists_rat_btwn hlt
      have hq_pos : 0 < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hL_nonneg hLq
        exact_mod_cast this
      have hle := hmono (q : ℝ) a (Rat.cast_pos.mpr hq_pos) ha hqa.le
      rw [hrat q hq_pos] at hle
      have hle' := ENNReal.toReal_mono (haarScale_ne_top _) hle
      rw [ENNReal.toReal_ofReal (Rat.cast_pos.mpr hq_pos).le] at hle'
      linarith
    · exact heq
    · exfalso
      obtain ⟨q, haq, hqL⟩ := exists_rat_btwn hgt
      have hq_pos : 0 < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_trans ha haq
        exact_mod_cast this
      have hle := hmono a (q : ℝ) ha (Rat.cast_pos.mpr hq_pos) haq.le
      rw [hrat q hq_pos] at hle
      have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rw [ENNReal.toReal_ofReal (Rat.cast_pos.mpr hq_pos).le] at hle'
      linarith
  rw [← ENNReal.ofReal_toReal (haarScale_ne_top _)]
  exact congrArg ENNReal.ofReal hLa

private lemma haarScale_diag_one (a : ℝ) (ha : a ≠ 0) :
    haarScale (diagEquiv a 1 ha one_ne_zero) = ENNReal.ofReal |a| := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hpos' : 0 < -a := by linarith
    have hEq : diagEquiv a 1 ha one_ne_zero =
        flip0Equiv.trans (diagEquiv (-a) 1 hpos'.ne' one_ne_zero) := by
      ext v i
      fin_cases i
      · change a * v 0 = (-a) * (-v 0)
        ring
      · change 1 * v 1 = 1 * v 1
        rfl
    rw [hEq, haarScale_trans, haarScale_flip0Equiv, mul_one, haarScale_diag_pos (-a) hpos',
      abs_of_neg hneg]
  · rw [haarScale_diag_pos a hpos, abs_of_pos hpos]

private lemma haarScale_diagEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    haarScale (diagEquiv a b ha hb) = ENNReal.ofReal (|a| * |b|) := by
  have hEq : diagEquiv a b ha hb =
      (diagEquiv a 1 ha one_ne_zero).trans
        (swapEquiv.trans ((diagEquiv b 1 hb one_ne_zero).trans swapEquiv)) := by
    ext v i
    fin_cases i
    · change a * v 0 = 1 * (a * v 0)
      ring
    · change b * v 1 = b * (1 * v 1)
      ring
  rw [hEq, haarScale_trans, haarScale_trans, haarScale_trans, haarScale_swapEquiv,
    haarScale_diag_one a ha, haarScale_diag_one b hb, one_mul, mul_one,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]

private noncomputable def lin2Equiv (u v : E 2) (h : det2 u v ≠ 0) : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap (lin2 u v)
    { toFun := fun y => WithLp.toLp 2 ![det2 y v / det2 u v, det2 u y / det2 u v]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · change det2 (x + y) v / det2 u v = det2 x v / det2 u v + det2 y v / det2 u v
          field_simp [h]
          simp only [det2, PiLp.add_apply]
          ring
        · change det2 u (x + y) / det2 u v = det2 u x / det2 u v + det2 u y / det2 u v
          field_simp [h]
          simp only [det2, PiLp.add_apply]
          ring
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · change det2 (c • x) v / det2 u v = c * (det2 x v / det2 u v)
          field_simp [h]
          simp only [det2, PiLp.smul_apply, smul_eq_mul]
          ring
        · change det2 u (c • x) / det2 u v = c * (det2 u x / det2 u v)
          field_simp [h]
          simp only [det2, PiLp.smul_apply, smul_eq_mul]
          ring }
    (by
      ext y i
      fin_cases i
      · change (det2 y v / det2 u v) * u 0 + (det2 u y / det2 u v) * v 0 = y 0
        field_simp [h]
        simp only [det2]
        ring
      · change (det2 y v / det2 u v) * u 1 + (det2 u y / det2 u v) * v 1 = y 1
        field_simp [h]
        simp only [det2]
        ring)
    (by
      ext x i
      fin_cases i
      · change det2 (x 0 • u + x 1 • v) v / det2 u v = x 0
        field_simp [h]
        simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · change det2 u (x 0 • u + x 1 • v) / det2 u v = x 1
        field_simp [h]
        simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring)

private lemma haarScale_lin2Equiv (u v : E 2) (h : det2 u v ≠ 0) :
    haarScale (lin2Equiv u v h) = ENNReal.ofReal |det2 u v| := by
  let e0 : E 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
  have he10 : e1 0 = 0 := by simp [e1, EuclideanSpace.single]
  have he11 : e1 1 = 1 := by simp [e1, EuclideanSpace.single]
  have hcase : ∀ (p q : E 2) (hpq : det2 p q ≠ 0), p 0 ≠ 0 →
      haarScale (lin2Equiv p q hpq) = ENNReal.ofReal |det2 p q| := by
    intro p q hpq hp0
    have hd_ne : det2 p q / p 0 ≠ 0 := div_ne_zero hpq hp0
    let S1 : E 2 ≃ₗ[ℝ] E 2 := shearLinEquiv e0 (q 0 / p 0)
    let D0 : E 2 ≃ₗ[ℝ] E 2 := diagEquiv (p 0) (det2 p q / p 0) hp0 hd_ne
    let S2 : E 2 ≃ₗ[ℝ] E 2 := shearLinEquiv e1 (-(p 1 / p 0))
    have hfact : lin2Equiv p q hpq = S1.trans (D0.trans S2) := by
      ext x i
      fin_cases i
      · change x 0 * p 0 + x 1 * q 0 =
            p 0 * (x 0 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 0) +
            (-(p 1 / p 0)) * (e1 0 * (det2 p q / p 0 *
                (x 1 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 1)) -
              e1 1 * (p 0 * (x 0 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 0))) * e1 0
        rw [he00, he01, he10, he11]
        field_simp [hp0]
        ring
      · change x 0 * p 1 + x 1 * q 1 =
            det2 p q / p 0 * (x 1 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 1) +
            (-(p 1 / p 0)) * (e1 0 * (det2 p q / p 0 *
                (x 1 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 1)) -
              e1 1 * (p 0 * (x 0 + (q 0 / p 0) * (e0 0 * x 1 - e0 1 * x 0) * e0 0))) * e1 1
        rw [he00, he01, he10, he11]
        field_simp [hp0]
        simp only [det2]
        ring
    rw [hfact, haarScale_trans, haarScale_trans, haarScale_shearLinEquiv, haarScale_shearLinEquiv,
      haarScale_diagEquiv, one_mul, mul_one, abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hp0)]
  by_cases hu0 : u 0 ≠ 0
  · exact hcase u v h hu0
  · push Not at hu0
    have hv0 : v 0 ≠ 0 := by
      intro hv0
      apply h
      simp [det2, hu0, hv0]
    have hvu : det2 v u ≠ 0 := by
      intro h0
      apply h
      have : det2 u v = -det2 v u := by simp only [det2]; ring
      linarith
    have hEq : lin2Equiv u v h = swapEquiv.trans (lin2Equiv v u hvu) := by
      ext x i
      fin_cases i
      · change x 0 * u 0 + x 1 * v 0 = x 1 * v 0 + x 0 * u 0
        ring
      · change x 0 * u 1 + x 1 * v 1 = x 1 * v 1 + x 0 * u 1
        ring
    rw [hEq, haarScale_trans, haarScale_swapEquiv, mul_one, hcase v u hvu hv0]
    have habs : |det2 v u| = |det2 u v| := by
      have : det2 v u = -det2 u v := by simp only [det2]; ring
      rw [this, abs_neg]
    rw [habs]

private lemma stdSimplex_two_eq :
    stdSimplex 2 = {x : E 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | ⟨i, rfl⟩)
      · simp
      · fin_cases i <;> simp [EuclideanSpace.single]
    · intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ a * x 0 + b * y 0
        nlinarith [hx.1, hy.1]
      · change 0 ≤ a * x 1 + b * y 1
        nlinarith [hx.2.1, hy.2.1]
      · change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1
        nlinarith [hx.2.2, hy.2.2]
  · intro x hx
    have h0 : (0 : E 2) ∈ stdSimplex 2 :=
      subset_convexHull ℝ _ (Set.mem_insert 0 _)
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ stdSimplex 2 :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨0, rfl⟩)
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ stdSimplex 2 :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 ⟨1, rfl⟩)
    by_cases hsum : x 0 + x 1 = 0
    · have hx0 : x = 0 := by
        ext i
        fin_cases i <;> simp <;> linarith [hx.1, hx.2.1]
      rwa [hx0]
    · have hspos : 0 < x 0 + x 1 := lt_of_le_of_ne (by linarith [hx.1, hx.2.1]) (Ne.symm hsum)
      let y : E 2 := (x 0 / (x 0 + x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 1 / (x 0 + x 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hy : y ∈ stdSimplex 2 :=
        convex_convexHull ℝ _ he0 he1 (div_nonneg hx.1 hspos.le) (div_nonneg hx.2.1 hspos.le)
          (by field_simp [hspos.ne'])
      have hcomb : (1 - (x 0 + x 1)) • (0 : E 2) + (x 0 + x 1) • y = x := by
        ext i
        fin_cases i <;> simp [y, EuclideanSpace.single] <;> field_simp [hspos.ne']
      rw [← hcomb]
      exact convex_convexHull ℝ _ h0 hy (by linarith [hx.2.2]) hspos.le (by ring)

private lemma interior_stdSimplex_two_nonempty : (interior (stdSimplex 2)).Nonempty := by
  let c : E 2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (1 / 8), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [stdSimplex_two_eq]
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord : ∀ i : Fin 2, |x i - c i| ≤ ‖x - c‖ := fun i => by
    have := PiLp.norm_apply_le (x - c) i
    simpa [Real.norm_eq_abs] using this
  have h0 : |x 0 - 1 / 4| < 1 / 8 := lt_of_le_of_lt (hcoord 0) hx
  have h1 : |x 1 - 1 / 4| < 1 / 8 := lt_of_le_of_lt (hcoord 1) hx
  rw [abs_lt] at h0 h1
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma convexHull_triple_eq_image (a b c : E 2) (h : det2 (b - a) (c - a) ≠ 0) :
    convexHull ℝ ({a, b, c} : Set (E 2)) =
      (fun y => lin2Equiv (b - a) (c - a) h y + a) '' stdSimplex 2 := by
  let T := lin2Equiv (b - a) (c - a) h
  have himg : (fun y => T y + a) '' (insert (0 : E 2)
      (Set.range fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ))) = {a, b, c} := by
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | ⟨i, rfl⟩, rfl⟩
      · left
        simp
      · fin_cases i
        · right
          left
          ext k
          fin_cases k <;> simp [T, lin2Equiv, lin2, EuclideanSpace.single]
        · right
          right
          ext k
          fin_cases k <;> simp [T, lin2Equiv, lin2, EuclideanSpace.single]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp⟩
      · refine ⟨EuclideanSpace.single 0 1, Or.inr ⟨0, rfl⟩, ?_⟩
        ext k
        fin_cases k <;> simp [T, lin2Equiv, lin2, EuclideanSpace.single]
      · refine ⟨EuclideanSpace.single 1 1, Or.inr ⟨1, rfl⟩, ?_⟩
        ext k
        fin_cases k <;> simp [T, lin2Equiv, lin2, EuclideanSpace.single]
  rw [← himg, ← image_convexHull_affine T a]
  rfl

private lemma interior_convexHull_triple_nonempty (a b c : E 2) (h : det2 (b - a) (c - a) ≠ 0) :
    (interior (convexHull ℝ ({a, b, c} : Set (E 2)))).Nonempty := by
  rw [convexHull_triple_eq_image a b c h]
  let e : E 2 ≃ₜ E 2 := affineHomeo (lin2Equiv (b - a) (c - a) h) a
  obtain ⟨p, hp⟩ := interior_stdSimplex_two_nonempty
  refine ⟨e p, ?_⟩
  have h1 : e '' interior (stdSimplex 2) = interior (e '' stdSimplex 2) :=
    e.image_interior (stdSimplex 2)
  change e p ∈ interior (e '' stdSimplex 2)
  rw [← h1]
  exact ⟨p, hp, rfl⟩

private lemma volume_xAxis_eq_zero : volume {x : E 2 | x 1 = 0} = 0 := by
  let e0 : E 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
  let S : ℕ → Set (E 2) := fun n => {x : E 2 | -(n : ℝ) ≤ x 0 ∧ x 0 < (n : ℝ) ∧ x 1 = 0}
  have hunion : {x : E 2 | x 1 = 0} = ⋃ n : ℕ, S n := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hx1
      obtain ⟨n, hn⟩ := exists_nat_gt |x 0|
      rw [abs_lt] at hn
      exact ⟨n, hn.1.le, hn.2, hx1⟩
    · rintro ⟨_, _, _, hx1⟩
      exact hx1
  rw [hunion]
  refine measure_iUnion_null fun n => ?_
  have hbound : ∀ ε : ℝ, 0 < ε →
      volume (S n) ≤ ENNReal.ofReal ((2 * (n : ℝ) + 1) * ε) * volume unitSq := by
    intro ε hε
    have hpos : 0 < 2 * (n : ℝ) + 1 := by positivity
    let D0 := diagEquiv (2 * (n : ℝ) + 1) ε hpos.ne' hε.ne'
    have hsub : S n ⊆ (fun z => D0 z + (-(n : ℝ)) • e0) '' unitSq := by
      intro x hx
      refine ⟨WithLp.toLp 2 ![(x 0 + (n : ℝ)) / (2 * (n : ℝ) + 1), 0], ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith [hx.1]) hpos.le, ?_, le_rfl, zero_lt_one⟩
        change (x 0 + (n : ℝ)) / (2 * (n : ℝ) + 1) < 1
        rw [div_lt_one hpos]
        linarith [hx.2.1]
      · ext i
        fin_cases i
        · change (2 * (n : ℝ) + 1) * ((x 0 + (n : ℝ)) / (2 * (n : ℝ) + 1)) +
              (-(n : ℝ)) * e0 0 = x 0
          rw [he00]
          field_simp [hpos.ne']
          ring
        · change ε * 0 + (-(n : ℝ)) * e0 1 = x 1
          rw [he01, hx.2.2]
          ring
    have hle := measure_mono (μ := (volume : Measure (E 2))) hsub
    rw [volume_image_affine, haarScale_diagEquiv, abs_of_pos hpos, abs_of_pos hε] at hle
    exact hle
  have hlt_top : volume (S n) < ⊤ :=
    lt_of_le_of_lt (hbound 1 zero_lt_one)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_unitSq_lt_top)
  by_contra hne0
  have hSpos : 0 < (volume (S n)).toReal := ENNReal.toReal_pos hne0 hlt_top.ne
  have hQpos : 0 < (volume unitSq).toReal :=
    ENNReal.toReal_pos volume_unitSq_pos.ne' volume_unitSq_lt_top.ne
  have hpos : 0 < 2 * (n : ℝ) + 1 := by positivity
  let ε : ℝ := (volume (S n)).toReal / (2 * (2 * (n : ℝ) + 1) * (volume unitSq).toReal)
  have hε : 0 < ε := by positivity
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_unitSq_lt_top).ne (hbound ε hε)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  have hcalc : (2 * (n : ℝ) + 1) * ε * (volume unitSq).toReal = (volume (S n)).toReal / 2 := by
    dsimp only [ε]
    field_simp [hpos.ne', hQpos.ne']
  linarith

private lemma volume_convexHull_triple_eq_zero (a b c : E 2) (h : det2 (b - a) (c - a) = 0) :
    volume (convexHull ℝ ({a, b, c} : Set (E 2))) = 0 := by
  let u := b - a
  let v := c - a
  have hline : ∃ T : E 2 ≃ₗ[ℝ] E 2,
      ({a, b, c} : Set (E 2)) ⊆ (fun y => T y + a) '' {x : E 2 | x 1 = 0} := by
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · refine ⟨LinearEquiv.refl ℝ (E 2), ?_⟩
        rintro z (hz | hz | hz)
        · rw [hz]
          exact ⟨0, by simp, by simp⟩
        · have hba : b = a := sub_eq_zero.mp hu
          rw [hz, hba]
          exact ⟨0, by simp, by simp⟩
        · have hca : c = a := sub_eq_zero.mp hv
          rw [hz, hca]
          exact ⟨0, by simp, by simp⟩
      · let w : E 2 := WithLp.toLp 2 ![-v 1, v 0]
        have hvw : det2 v w ≠ 0 := by
          intro h0
          have hval : v 0 * v 0 - v 1 * (-v 1) = 0 := h0
          apply hv
          ext i
          fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        refine ⟨lin2Equiv v w hvw, ?_⟩
        rintro z (hz | hz | hz)
        · rw [hz]
          exact ⟨0, by simp, by simp⟩
        · have hba : b = a := sub_eq_zero.mp hu
          rw [hz, hba]
          exact ⟨0, by simp, by simp⟩
        · rw [hz]
          refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
            by simp [EuclideanSpace.single], ?_⟩
          ext i
          fin_cases i <;> simp [lin2Equiv, lin2, v, EuclideanSpace.single]
    · let w : E 2 := WithLp.toLp 2 ![-u 1, u 0]
      have huw : det2 u w ≠ 0 := by
        intro h0
        have hval : u 0 * u 0 - u 1 * (-u 1) = 0 := h0
        apply hu
        ext i
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      refine ⟨lin2Equiv u w huw, ?_⟩
      rintro z (hz | hz | hz)
      · rw [hz]
        exact ⟨0, by simp, by simp⟩
      · rw [hz]
        refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          by simp [EuclideanSpace.single], ?_⟩
        ext i
        fin_cases i <;> simp [lin2Equiv, lin2, u, EuclideanSpace.single]
      · rw [hz]
        let t : ℝ := det2 v w / det2 u w
        refine ⟨WithLp.toLp 2 ![t, 0], rfl, ?_⟩
        have hc := det2_cramer u w v
        have hduv : det2 u v = 0 := h
        rw [hduv, zero_smul, add_zero] at hc
        ext i
        have h1i := congrArg (fun y : E 2 => y i) hc
        simp only [PiLp.smul_apply, smul_eq_mul] at h1i
        change t * u i + 0 * w i + a i = c i
        dsimp only [t, v] at h1i ⊢
        simp only [PiLp.sub_apply] at h1i
        field_simp [huw]
        linarith
  obtain ⟨T, hTsub⟩ := hline
  have hconv_axis : Convex ℝ {x : E 2 | x 1 = 0} := by
    intro x hx y hy r s _ _ _
    change r * x 1 + s * y 1 = 0
    have hx' : x 1 = 0 := hx
    have hy' : y 1 = 0 := hy
    rw [hx', hy']
    ring
  have hconv_img : Convex ℝ ((fun y => T y + a) '' {x : E 2 | x 1 = 0}) := by
    rw [← convexHull_eq_self.mpr hconv_axis, image_convexHull_affine]
    exact convex_convexHull ℝ _
  have hsub : convexHull ℝ ({a, b, c} : Set (E 2)) ⊆
      (fun y => T y + a) '' {x : E 2 | x 1 = 0} := convexHull_min hTsub hconv_img
  have hvol0 : volume ((fun y => T y + a) '' {x : E 2 | x 1 = 0}) = 0 := by
    rw [volume_image_affine, volume_xAxis_eq_zero, mul_zero]
  exact measure_mono_null hsub hvol0

private lemma volume_convexHull_fin3 (x : Fin 3 → E 2) :
    (volume (convexHull ℝ (Set.range x))).toReal =
      (volume (stdSimplex 2)).toReal * |det2 (x 1 - x 0) (x 2 - x 0)| := by
  have hrng : Set.range x = {x 0, x 1, x 2} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hrng]
  by_cases h : det2 (x 1 - x 0) (x 2 - x 0) = 0
  · rw [h, abs_zero, mul_zero, volume_convexHull_triple_eq_zero _ _ _ h, ENNReal.toReal_zero]
  · rw [convexHull_triple_eq_image (x 0) (x 1) (x 2) h, volume_image_affine,
      haarScale_lin2Equiv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]

private noncomputable def shearFun (B C D : E 2) (t : ℝ) (x : E 2) : E 2 :=
  x + (t * max 0 (det2 (D - B) (x - B) / det2 (D - B) (C - B))) • (D - B)

private lemma det2_shearFun (B C D : E 2) (t : ℝ) (x : E 2) :
    det2 (D - B) (shearFun B C D t x - B) = det2 (D - B) (x - B) := by
  simp only [shearFun, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma shearFun_comp_neg (B C D : E 2) (t : ℝ) (x : E 2) :
    shearFun B C D (-t) (shearFun B C D t x) = x := by
  have hd := det2_shearFun B C D t x
  rw [shearFun, hd]
  ext i
  fin_cases i <;>
    simp only [shearFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] <;> ring

private lemma continuous_det2_right (u : E 2) : Continuous (fun x : E 2 => det2 u x) := by
  unfold det2
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).sub
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))

private lemma continuous_shearFun (B C D : E 2) (t : ℝ) : Continuous (shearFun B C D t) := by
  have hdet : Continuous (fun x : E 2 => det2 (D - B) (x - B)) :=
    (continuous_det2_right (D - B)).comp (continuous_id.sub continuous_const)
  have h1 : Continuous (fun x : E 2 => det2 (D - B) (x - B) / det2 (D - B) (C - B)) :=
    hdet.div_const (det2 (D - B) (C - B))
  have h2 : Continuous (fun x : E 2 =>
      max (0 : ℝ) (det2 (D - B) (x - B) / det2 (D - B) (C - B))) :=
    (continuous_const (y := (0 : ℝ))).max h1
  have h3 : Continuous (fun x : E 2 =>
      t * max (0 : ℝ) (det2 (D - B) (x - B) / det2 (D - B) (C - B))) :=
    (continuous_const (y := t)).mul h2
  exact continuous_id.add (h3.smul continuous_const)

private noncomputable def shearHomeo (B C D : E 2) (t : ℝ) : E 2 ≃ₜ E 2 where
  toFun := shearFun B C D t
  invFun := shearFun B C D (-t)
  left_inv x := shearFun_comp_neg B C D t x
  right_inv x := by
    have h := shearFun_comp_neg B C D (-t) x
    simpa only [neg_neg] using h
  continuous_toFun := continuous_shearFun B C D t
  continuous_invFun := continuous_shearFun B C D (-t)

private noncomputable def shearMeasEquiv (B C D : E 2) (t : ℝ) : E 2 ≃ᵐ E 2 :=
  (shearHomeo B C D t).toMeasurableEquiv

private lemma measurePreserving_shear (B C D : E 2) (hΔ : 0 < det2 (D - B) (C - B)) (t : ℝ) :
    MeasurePreserving (shearMeasEquiv B C D t) volume volume := by
  refine ⟨(shearMeasEquiv B C D t).measurable, ?_⟩
  let u := D - B
  let Δ := det2 u (C - B)
  let c := t / Δ
  let bvec := (-(c * det2 u B)) • u
  let A : E 2 → E 2 := fun x => shearLinEquiv u c x + bvec
  have hA_def : ∀ x : E 2, A x = x + (c * det2 u x) • u + bvec := fun _ => rfl
  have hA_pre : ∀ s : Set (E 2), volume (A ⁻¹' s) = volume s := by
    intro s
    let e : E 2 ≃ᵐ E 2 := affineMeasEquiv (shearLinEquiv u c) bvec
    have hpre : A ⁻¹' s = e ⁻¹' s := rfl
    rw [hpre, ← e.measurableEmbedding.map_apply volume s, map_affineMeasEquiv_volume,
      smul_apply, smul_eq_mul]
    have hsymm : (shearLinEquiv u c).symm = shearLinEquiv u (-c) := by
      ext v i
      rfl
    rw [hsymm, haarScale_shearLinEquiv, one_mul]
  have hdet_A : ∀ x : E 2, det2 u (A x - B) = det2 u (x - B) := by
    intro x
    rw [hA_def]
    simp only [bvec, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hA_eq : ∀ x : E 2, 0 ≤ det2 u (x - B) → shearFun B C D t x = A x := by
    intro x hx
    have hdiv : 0 ≤ det2 u (x - B) / Δ := div_nonneg hx hΔ.le
    rw [shearFun, hA_def]
    have hmax : max 0 (det2 (D - B) (x - B) / det2 (D - B) (C - B)) = det2 u (x - B) / Δ :=
      max_eq_right hdiv
    rw [hmax]
    ext i
    fin_cases i <;>
      simp only [bvec, u, Δ, c, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring
  have hid_eq : ∀ x : E 2, det2 u (x - B) < 0 → shearFun B C D t x = x := by
    intro x hx
    have hdiv : det2 u (x - B) / Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le hΔ.le
    have hmax : max 0 (det2 (D - B) (x - B) / det2 (D - B) (C - B)) = 0 := max_eq_left hdiv
    rw [shearFun, hmax]
    simp
  let H : Set (E 2) := {x : E 2 | 0 ≤ det2 u (x - B)}
  have hH_meas : MeasurableSet H :=
    (isClosed_le continuous_const
      ((continuous_det2_right u).comp (continuous_id.sub continuous_const))).measurableSet
  ext s hs
  rw [Measure.map_apply (shearMeasEquiv B C D t).measurable hs]
  rw [← measure_inter_add_sdiff (shearMeasEquiv B C D t ⁻¹' s) hH_meas]
  rw [← measure_inter_add_sdiff s hH_meas]
  have h1 : shearMeasEquiv B C D t ⁻¹' s ∩ H = A ⁻¹' (s ∩ H) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, H, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxs, hxH⟩
      have hfx : shearFun B C D t x ∈ s := hxs
      rw [hA_eq x hxH] at hfx
      exact ⟨hfx, by rwa [hdet_A]⟩
    · rintro ⟨hAs, hAH⟩
      rw [hdet_A] at hAH
      refine ⟨?_, hAH⟩
      change shearFun B C D t x ∈ s
      rwa [hA_eq x hAH]
  have h2 : shearMeasEquiv B C D t ⁻¹' s \ H = s \ H := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, H, Set.mem_ofPred_eq, not_le]
    constructor
    · rintro ⟨hxs, hxH⟩
      have hfx : shearFun B C D t x ∈ s := hxs
      rw [hid_eq x hxH] at hfx
      exact ⟨hfx, hxH⟩
    · rintro ⟨hxs, hxH⟩
      refine ⟨?_, hxH⟩
      change shearFun B C D t x ∈ s
      rwa [hid_eq x hxH]
  rw [h1, h2, hA_pre]

private lemma det2_shearFun_triple (B C D : E 2) (t : ℝ) (x : Fin 3 → E 2) :
    det2 (shearFun B C D t (x 1) - shearFun B C D t (x 0))
         (shearFun B C D t (x 2) - shearFun B C D t (x 0)) =
      det2 (x 1 - x 0) (x 2 - x 0) +
        t * ((max 0 (det2 (D - B) (x 1 - B) / det2 (D - B) (C - B)) -
              max 0 (det2 (D - B) (x 0 - B) / det2 (D - B) (C - B))) *
                det2 (D - B) (x 2 - x 0) +
             (max 0 (det2 (D - B) (x 2 - B) / det2 (D - B) (C - B)) -
              max 0 (det2 (D - B) (x 0 - B) / det2 (D - B) (C - B))) *
                det2 (x 1 - x 0) (D - B)) := by
  simp only [shearFun, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma continuous_abs_det2_triple :
    Continuous (fun x : Fin 3 → E 2 => |det2 (x 1 - x 0) (x 2 - x 0)|) := by
  refine Continuous.abs ?_
  unfold det2
  have hcoord : ∀ (i : Fin 3) (j : Fin 2), Continuous (fun x : Fin 3 → E 2 => x i j) :=
    fun i j => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp (continuous_apply i)
  exact ((hcoord 1 0).sub (hcoord 0 0)).mul ((hcoord 2 1).sub (hcoord 0 1)) |>.sub
    (((hcoord 1 1).sub (hcoord 0 1)).mul ((hcoord 2 0).sub (hcoord 0 0)))

private lemma continuous_integrableOn_pi_compact {P : Set (E 2)} (hP : IsCompact P)
    {f : (Fin 3 → E 2) → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (Set.univ.pi (fun _ : Fin 3 => P))) := by
  let S : Set (Fin 3 → E 2) := Set.univ.pi (fun _ : Fin 3 => P)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => hP)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  have hvol : (volume : Measure (Fin 3 → E 2)) S < ⊤ := by
    change (Measure.pi fun _ : Fin 3 => (volume : Measure (E 2))) S < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top (fun _ _ => hP.measure_lt_top)
  have hfin : IsFiniteMeasure ((volume : Measure (Fin 3 → E 2)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol⟩
  exact (integrable_const C).mono'
    hf.aestronglyMeasurable (ae_restrict_of_forall_mem hS.measurableSet hC)

private lemma ratio_le_max_shear (B C D : E 2) (hΔ : 0 < det2 (D - B) (C - B))
    (P0 : Set (E 2)) (hP0 : IsCompact P0) {t1 t2 : ℝ} (ht1 : t1 < 0) (ht2 : 0 < t2) :
    ratio P0 ≤ max (ratio (shearFun B C D t1 '' P0)) (ratio (shearFun B C D t2 '' P0)) := by
  have hvol_eq : ∀ t : ℝ, volume (shearFun B C D t '' P0) = volume P0 := by
    intro t
    have himg : shearFun B C D t '' P0 = shearMeasEquiv B C D (-t) ⁻¹' P0 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change shearFun B C D (-t) (shearFun B C D t x) ∈ P0
        rwa [shearFun_comp_neg]
      · intro hy
        refine ⟨shearFun B C D (-t) y, hy, ?_⟩
        have h := shearFun_comp_neg B C D (-t) y
        simpa only [neg_neg] using h
    rw [himg]
    exact (measurePreserving_shear B C D hΔ (-t)).measure_preimage
      hP0.measurableSet.nullMeasurableSet
  have hint_eq : ∀ t : ℝ,
      ∫ y in Set.univ.pi (fun _ : Fin 3 => shearFun B C D t '' P0),
        |det2 (y 1 - y 0) (y 2 - y 0)| =
      ∫ x in Set.univ.pi (fun _ : Fin 3 => P0),
        |det2 (shearFun B C D t (x 1) - shearFun B C D t (x 0))
              (shearFun B C D t (x 2) - shearFun B C D t (x 0))| := by
    intro t
    let φ : E 2 ≃ᵐ E 2 := shearMeasEquiv B C D t
    let Φ : (Fin 3 → E 2) ≃ᵐ (Fin 3 → E 2) := MeasurableEquiv.piCongrRight (fun _ => φ)
    have hmpφ : MeasurePreserving φ volume volume := measurePreserving_shear B C D hΔ t
    have hsf : ∀ _ : Fin 3, SigmaFinite (Measure.map φ (volume : Measure (E 2))) := fun _ => by
      rw [hmpφ.map_eq]
      infer_instance
    have hmpΦ : MeasurePreserving Φ (volume : Measure (Fin 3 → E 2)) volume := by
      refine ⟨Φ.measurable, ?_⟩
      change Measure.map (fun x i => φ (x i)) (Measure.pi fun _ => volume) = _
      rw [Measure.pi_map_pi (hμ := hsf) (fun _ => φ.measurable.aemeasurable)]
      simp_rw [hmpφ.map_eq]
      rfl
    have hpre : Φ ⁻¹' Set.univ.pi (fun _ : Fin 3 => shearFun B C D t '' P0) =
        Set.univ.pi (fun _ : Fin 3 => P0) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hx i
        rcases hx i with ⟨y, hy, hyeq⟩
        have hy' : shearFun B C D t y = shearFun B C D t (x i) := hyeq
        have hyx : y = x i := by
          have h1 := congrArg (shearFun B C D (-t)) hy'
          simpa only [shearFun_comp_neg] using h1
        rwa [hyx] at hy
      · intro hx i
        exact ⟨x i, hx i, rfl⟩
    conv_lhs => rw [← hmpΦ.map_eq]
    rw [Φ.measurableEmbedding.restrict_map, Φ.measurableEmbedding.integral_map, hpre]
    rfl
  let θ : ℝ := t2 / (t2 - t1)
  have hden_pos : 0 < t2 - t1 := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg ht2.le hden_pos.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = (-t1) / (t2 - t1) := by
      dsimp only [θ]
      field_simp [hden_pos.ne']
      ring
    rw [this]
    exact div_nonneg (by linarith) hden_pos.le
  have hθ_comb : θ * t1 + (1 - θ) * t2 = 0 := by
    dsimp only [θ]
    field_simp [hden_pos.ne']
    ring
  let f : ℝ → (Fin 3 → E 2) → ℝ := fun t x =>
    |det2 (shearFun B C D t (x 1) - shearFun B C D t (x 0))
          (shearFun B C D t (x 2) - shearFun B C D t (x 0))|
  have hpt : ∀ x : Fin 3 → E 2,
      |det2 (x 1 - x 0) (x 2 - x 0)| ≤ θ * f t1 x + (1 - θ) * f t2 x := by
    intro x
    let a := det2 (x 1 - x 0) (x 2 - x 0)
    let b := (max 0 (det2 (D - B) (x 1 - B) / det2 (D - B) (C - B)) -
              max 0 (det2 (D - B) (x 0 - B) / det2 (D - B) (C - B))) *
                det2 (D - B) (x 2 - x 0) +
             (max 0 (det2 (D - B) (x 2 - B) / det2 (D - B) (C - B)) -
              max 0 (det2 (D - B) (x 0 - B) / det2 (D - B) (C - B))) *
                det2 (x 1 - x 0) (D - B)
    have hf1 : f t1 x = |a + t1 * b| := by
      dsimp only [f, a, b]
      rw [det2_shearFun_triple]
    have hf2 : f t2 x = |a + t2 * b| := by
      dsimp only [f, a, b]
      rw [det2_shearFun_triple]
    rw [hf1, hf2]
    have ha_eq : a = θ * (a + t1 * b) + (1 - θ) * (a + t2 * b) := by
      calc a = a + 0 * b := by ring
        _ = a + (θ * t1 + (1 - θ) * t2) * b := by rw [hθ_comb]
        _ = θ * (a + t1 * b) + (1 - θ) * (a + t2 * b) := by ring
    calc |a| = |θ * (a + t1 * b) + (1 - θ) * (a + t2 * b)| := by rw [← ha_eq]
      _ ≤ |θ * (a + t1 * b)| + |(1 - θ) * (a + t2 * b)| := abs_add_le _ _
      _ = θ * |a + t1 * b| + (1 - θ) * |a + t2 * b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg hθ1]
  let S0 : Set (Fin 3 → E 2) := Set.univ.pi (fun _ : Fin 3 => P0)
  have hcont_f : ∀ t : ℝ, Continuous (f t) := fun t => by
    dsimp only [f]
    refine Continuous.abs ?_
    unfold det2
    have hcoord : ∀ (i : Fin 3) (j : Fin 2),
        Continuous (fun x : Fin 3 → E 2 => shearFun B C D t (x i) j) := fun i j =>
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
        ((continuous_shearFun B C D t).comp (continuous_apply i))
    exact ((hcoord 1 0).sub (hcoord 0 0)).mul ((hcoord 2 1).sub (hcoord 0 1)) |>.sub
      (((hcoord 1 1).sub (hcoord 0 1)).mul ((hcoord 2 0).sub (hcoord 0 0)))
  have hint0 : Integrable (fun x : Fin 3 → E 2 => |det2 (x 1 - x 0) (x 2 - x 0)|)
      (volume.restrict S0) :=
    continuous_integrableOn_pi_compact hP0 continuous_abs_det2_triple
  have hint1 : Integrable (f t1) (volume.restrict S0) :=
    continuous_integrableOn_pi_compact hP0 (hcont_f t1)
  have hint2 : Integrable (f t2) (volume.restrict S0) :=
    continuous_integrableOn_pi_compact hP0 (hcont_f t2)
  have hJ_le : ∫ x in S0, |det2 (x 1 - x 0) (x 2 - x 0)| ≤
      θ * (∫ x in S0, f t1 x) + (1 - θ) * (∫ x in S0, f t2 x) := by
    have h1 := integral_mono hint0 ((hint1.const_mul θ).add (hint2.const_mul (1 - θ))) hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add (hint1.const_mul θ) (hint2.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hratio_eq : ∀ K : Set (E 2),
      ratio K = (volume (stdSimplex 2)).toReal *
        (∫ x in Set.univ.pi (fun _ : Fin 3 => K), |det2 (x 1 - x 0) (x 2 - x 0)|) /
        (volume K).toReal ^ 4 := by
    intro K
    unfold ratio
    have hfn : (fun x : Fin 3 → E 2 => (volume (convexHull ℝ (Set.range x))).toReal) =
        fun x => (volume (stdSimplex 2)).toReal * |det2 (x 1 - x 0) (x 2 - x 0)| :=
      funext volume_convexHull_fin3
    rw [hfn, integral_const_mul]
  rw [hratio_eq P0, hratio_eq (shearFun B C D t1 '' P0), hratio_eq (shearFun B C D t2 '' P0),
    hvol_eq t1, hvol_eq t2, hint_eq t1, hint_eq t2]
  have hc2 : 0 ≤ (volume (stdSimplex 2)).toReal := ENNReal.toReal_nonneg
  have hden0 : 0 ≤ (volume P0).toReal ^ 4 := pow_nonneg ENNReal.toReal_nonneg 4
  have hcomb_ratio :
      (volume (stdSimplex 2)).toReal * (∫ x in S0, |det2 (x 1 - x 0) (x 2 - x 0)|) /
        (volume P0).toReal ^ 4 ≤
      θ * ((volume (stdSimplex 2)).toReal * (∫ x in S0, f t1 x) / (volume P0).toReal ^ 4) +
      (1 - θ) * ((volume (stdSimplex 2)).toReal * (∫ x in S0, f t2 x) /
        (volume P0).toReal ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left hJ_le hc2
    have hdiv := div_le_div_of_nonneg_right hmul hden0
    calc (volume (stdSimplex 2)).toReal * (∫ x in S0, |det2 (x 1 - x 0) (x 2 - x 0)|) /
            (volume P0).toReal ^ 4
        ≤ (volume (stdSimplex 2)).toReal *
            (θ * (∫ x in S0, f t1 x) + (1 - θ) * (∫ x in S0, f t2 x)) /
            (volume P0).toReal ^ 4 := hdiv
      _ = θ * ((volume (stdSimplex 2)).toReal * (∫ x in S0, f t1 x) / (volume P0).toReal ^ 4) +
          (1 - θ) * ((volume (stdSimplex 2)).toReal * (∫ x in S0, f t2 x) /
            (volume P0).toReal ^ 4) := by ring
  refine le_trans hcomb_ratio ?_
  let R1 : ℝ := (volume (stdSimplex 2)).toReal * (∫ x in S0, f t1 x) / (volume P0).toReal ^ 4
  let R2 : ℝ := (volume (stdSimplex 2)).toReal * (∫ x in S0, f t2 x) / (volume P0).toReal ^ 4
  calc θ * R1 + (1 - θ) * R2
      ≤ θ * max R1 R2 + (1 - θ) * max R1 R2 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left R1 R2) hθ0)
          (mul_le_mul_of_nonneg_left (le_max_right R1 R2) hθ1)
    _ = max R1 R2 := by ring

private lemma det2_convex_comb_right (u p x y : E 2) (a b : ℝ) (hab : a + b = 1) :
    det2 u ((a • x + b • y) - p) = a * det2 u (x - p) + b * det2 u (y - p) := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det2_convex_comb_left (u p x y : E 2) (a b : ℝ) (hab : a + b = 1) :
    det2 ((a • x + b • y) - p) u = a * det2 (x - p) u + b * det2 (y - p) u := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma convexHull_triple_iff (B C D : E 2) (hΔ : 0 < det2 (D - B) (C - B)) (y : E 2) :
    y ∈ convexHull ℝ ({B, C, D} : Set (E 2)) ↔
      0 ≤ det2 (D - B) (y - B) ∧ 0 ≤ det2 (y - B) (C - B) ∧ 0 ≤ det2 (C - D) (y - D) := by
  constructor
  · intro hy
    have hsub : convexHull ℝ ({B, C, D} : Set (E 2)) ⊆
        {z : E 2 | 0 ≤ det2 (D - B) (z - B) ∧ 0 ≤ det2 (z - B) (C - B) ∧
          0 ≤ det2 (C - D) (z - D)} := by
      refine convexHull_min ?_ ?_
      · rintro z (hz | hz | hz)
        · rw [hz]
          refine ⟨by simp [det2], by simp [det2], ?_⟩
          have heq : det2 (C - D) (B - D) = det2 (D - B) (C - B) := by
            simp only [det2, PiLp.sub_apply]
            ring
          linarith
        · rw [hz]
          exact ⟨hΔ.le, by rw [det2_self], by rw [det2_self]⟩
        · rw [hz]
          exact ⟨by rw [det2_self], hΔ.le, by simp [det2]⟩
      · intro x hx w hw a b ha hb hab
        refine ⟨?_, ?_, ?_⟩
        · rw [det2_convex_comb_right _ _ _ _ _ _ hab]
          nlinarith [hx.1, hw.1]
        · rw [det2_convex_comb_left _ _ _ _ _ _ hab]
          nlinarith [hx.2.1, hw.2.1]
        · rw [det2_convex_comb_right _ _ _ _ _ _ hab]
          nlinarith [hx.2.2, hw.2.2]
    exact hsub hy
  · rintro ⟨h1, h2, h3⟩
    have hset : ({B, C, D} : Set (E 2)) = {B, D, C} := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset, convexHull_triple_eq_image B D C hΔ.ne']
    let Δ := det2 (D - B) (C - B)
    let z : E 2 := WithLp.toLp 2 ![det2 (y - B) (C - B) / Δ, det2 (D - B) (y - B) / Δ]
    refine ⟨z, ?_, ?_⟩
    · rw [stdSimplex_two_eq]
      refine ⟨div_nonneg h2 hΔ.le, div_nonneg h1 hΔ.le, ?_⟩
      change det2 (y - B) (C - B) / Δ + det2 (D - B) (y - B) / Δ ≤ 1
      rw [← add_div, div_le_one hΔ]
      have hsum : det2 (y - B) (C - B) + det2 (D - B) (y - B) + det2 (C - D) (y - D) = Δ := by
        simp only [Δ, det2, PiLp.sub_apply]
        ring
      linarith
    · have hΔ' : det2 (D - B) (C - B) ≠ 0 := hΔ.ne'
      ext i
      fin_cases i
      · change (det2 (y - B) (C - B) / det2 (D - B) (C - B)) * (D - B) 0 +
            (det2 (D - B) (y - B) / det2 (D - B) (C - B)) * (C - B) 0 + B 0 = y 0
        field_simp [hΔ']
        simp only [det2, PiLp.sub_apply]
        ring
      · change (det2 (y - B) (C - B) / det2 (D - B) (C - B)) * (D - B) 1 +
            (det2 (D - B) (y - B) / det2 (D - B) (C - B)) * (C - B) 1 + B 1 = y 1
        field_simp [hΔ']
        simp only [det2, PiLp.sub_apply]
        ring

private lemma convex_union_poly_triangle (Q : Set (E 2)) (hQ : Convex ℝ Q)
    (B C' D : E 2) (hB : B ∈ Q) (hD : D ∈ Q) (hΔ : 0 < det2 (D - B) (C' - B))
    (hQ1 : ∀ q ∈ Q, det2 (D - B) (q - B) ≤ 0)
    (hQ2 : ∀ q ∈ Q, 0 ≤ det2 (q - B) (C' - B))
    (hQ3 : ∀ q ∈ Q, 0 ≤ det2 (C' - D) (q - D)) :
    Convex ℝ (Q ∪ convexHull ℝ ({B, C', D} : Set (E 2))) := by
  let T : Set (E 2) := convexHull ℝ ({B, C', D} : Set (E 2))
  let Δ := det2 (D - B) (C' - B)
  have hseg : ∀ z : E 2, det2 (D - B) (z - B) = 0 → 0 ≤ det2 (z - B) (C' - B) →
      0 ≤ det2 (C' - D) (z - D) → z ∈ Q := by
    intro z hz1 hz2 hz3
    let μ : ℝ := det2 (z - B) (C' - B) / Δ
    have hsum : det2 (z - B) (C' - B) + det2 (D - B) (z - B) + det2 (C' - D) (z - D) = Δ := by
      simp only [Δ, det2, PiLp.sub_apply]
      ring
    have hμ0 : 0 ≤ μ := div_nonneg hz2 hΔ.le
    have hμ1 : 0 ≤ 1 - μ := by
      dsimp only [μ]
      rw [sub_nonneg, div_le_one hΔ]
      linarith
    have hcomb : (1 - μ) • B + μ • D = z := by
      have hc := det2_cramer (D - B) (C' - B) (z - B)
      rw [hz1, zero_smul, add_zero] at hc
      have hΔ' : Δ ≠ 0 := hΔ.ne'
      ext i
      have hci := congrArg (fun v : E 2 => v i) hc
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hci
      change (1 - μ) * B i + μ * D i = z i
      dsimp only [μ, Δ] at *
      field_simp [hΔ']
      linarith
    rw [← hcomb]
    exact hQ hB hD hμ1 hμ0 (by ring)
  have hmix : ∀ q ∈ Q, ∀ x ∈ T, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • q + b • x ∈ Q ∪ T := by
    intro q hq x hx a b ha hb hab
    obtain ⟨hx1, hx2, hx3⟩ := (convexHull_triple_iff B C' D hΔ x).mp hx
    let y := a • q + b • x
    have hy2 : 0 ≤ det2 (y - B) (C' - B) := by
      rw [det2_convex_comb_left _ _ _ _ _ _ hab]
      nlinarith [hQ2 q hq, hx2]
    have hy3 : 0 ≤ det2 (C' - D) (y - D) := by
      rw [det2_convex_comb_right _ _ _ _ _ _ hab]
      nlinarith [hQ3 q hq, hx3]
    by_cases hy1 : 0 ≤ det2 (D - B) (y - B)
    · exact Or.inr ((convexHull_triple_iff B C' D hΔ y).mpr ⟨hy1, hy2, hy3⟩)
    · push Not at hy1
      by_cases hx10 : det2 (D - B) (x - B) = 0
      · exact Or.inl (hQ hq (hseg x hx10 hx2 hx3) ha hb hab)
      · have hx1pos : 0 < det2 (D - B) (x - B) := lt_of_le_of_ne hx1 (Ne.symm hx10)
        let d1 : ℝ := -det2 (D - B) (q - B)
        let d2 : ℝ := det2 (D - B) (x - B)
        have hd1 : 0 ≤ d1 := by linarith [hQ1 q hq]
        have hdsum : 0 < d1 + d2 := by linarith
        let γ : ℝ := d1 / (d1 + d2)
        have hγ0 : 0 ≤ γ := div_nonneg hd1 hdsum.le
        have hγ1 : 0 ≤ 1 - γ := by
          dsimp only [γ]
          rw [sub_nonneg, div_le_one hdsum]
          linarith
        let z : E 2 := (1 - γ) • q + γ • x
        have hz1 : det2 (D - B) (z - B) = 0 := by
          rw [det2_convex_comb_right _ _ _ _ _ _ (by ring)]
          have hqeq : det2 (D - B) (q - B) = -d1 := by dsimp only [d1]; ring
          rw [hqeq]
          change (1 - γ) * (-d1) + γ * d2 = 0
          dsimp only [γ]
          field_simp [hdsum.ne']
          ring
        have hz2 : 0 ≤ det2 (z - B) (C' - B) := by
          rw [det2_convex_comb_left _ _ _ _ _ _ (by ring)]
          nlinarith [hQ2 q hq, hx2]
        have hz3 : 0 ≤ det2 (C' - D) (z - D) := by
          rw [det2_convex_comb_right _ _ _ _ _ _ (by ring)]
          nlinarith [hQ3 q hq, hx3]
        have hzQ : z ∈ Q := hseg z hz1 hz2 hz3
        have hy_val : det2 (D - B) (y - B) = b * (d1 + d2) - d1 := by
          rw [det2_convex_comb_right _ _ _ _ _ _ hab]
          have haeq : a = 1 - b := by linarith
          have hqeq : det2 (D - B) (q - B) = -d1 := by dsimp only [d1]; ring
          rw [haeq, hqeq]
          change (1 - b) * (-d1) + b * d2 = b * (d1 + d2) - d1
          ring
        have hb_lt_γ : b < γ := by
          dsimp only [γ]
          rw [lt_div_iff₀ hdsum]
          linarith
        have hγpos : 0 < γ := lt_of_le_of_lt hb hb_lt_γ
        have hcomb : (1 - b / γ) • q + (b / γ) • z = y := by
          have haeq : a = 1 - b := by linarith
          ext i
          change (1 - b / γ) * q i + (b / γ) * ((1 - γ) * q i + γ * x i) = a * q i + b * x i
          rw [haeq]
          field_simp [hγpos.ne']
          ring
        refine Or.inl ?_
        change y ∈ Q
        rw [← hcomb]
        exact hQ hq hzQ (by rw [sub_nonneg, div_le_one hγpos]; exact hb_lt_γ.le)
          (div_nonneg hb hγpos.le) (by ring)
  intro u hu v hv a b ha hb hab
  rcases hu with huQ | huT <;> rcases hv with hvQ | hvT
  · exact Or.inl (hQ huQ hvQ ha hb hab)
  · exact hmix u huQ v hvT a b ha hb hab
  · rw [add_comm]
    exact hmix v hvQ u huT b a hb ha (by linarith)
  · exact Or.inr (convex_convexHull ℝ _ huT hvT ha hb hab)

private lemma shearFun_image_union (Q : Set (E 2)) (B C D : E 2)
    (hΔ : 0 < det2 (D - B) (C - B)) (hQ1 : ∀ q ∈ Q, det2 (D - B) (q - B) ≤ 0) (t : ℝ) :
    shearFun B C D t '' (Q ∪ convexHull ℝ ({B, C, D} : Set (E 2))) =
      Q ∪ convexHull ℝ ({B, C + t • (D - B), D} : Set (E 2)) := by
  rw [Set.image_union]
  congr 1
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hdiv : det2 (D - B) (q - B) / det2 (D - B) (C - B) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hQ1 q hq) hΔ.le
      have hfix : shearFun B C D t q = q := by
        rw [shearFun, max_eq_left hdiv]
        simp
      rwa [hfix]
    · intro hy
      refine ⟨y, hy, ?_⟩
      have hdiv : det2 (D - B) (y - B) / det2 (D - B) (C - B) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hQ1 y hy) hΔ.le
      rw [shearFun, max_eq_left hdiv]
      simp
  · let u := D - B
    let Δ := det2 u (C - B)
    let c := t / Δ
    let bvec := (-(c * det2 u B)) • u
    let Aff : E 2 → E 2 := fun x => shearLinEquiv u c x + bvec
    have hAff_def : ∀ x : E 2, Aff x = x + (c * det2 u x) • u + bvec := fun _ => rfl
    have hcongr : shearFun B C D t '' convexHull ℝ ({B, C, D} : Set (E 2)) =
        Aff '' convexHull ℝ ({B, C, D} : Set (E 2)) := by
      refine Set.image_congr fun x hx => ?_
      have hx1 : 0 ≤ det2 u (x - B) := ((convexHull_triple_iff B C D hΔ x).mp hx).1
      have hdiv : 0 ≤ det2 u (x - B) / Δ := div_nonneg hx1 hΔ.le
      rw [shearFun, hAff_def, max_eq_right hdiv]
      ext i
      fin_cases i <;>
        simp only [bvec, u, Δ, c, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
    rw [hcongr, image_convexHull_affine (shearLinEquiv u c) bvec]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hAffB : Aff B = B := by
      rw [hAff_def]
      ext i
      fin_cases i <;> simp [bvec]
    have hAffD : Aff D = D := by
      rw [hAff_def]
      ext i
      fin_cases i <;>
        simp only [bvec, u, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> ring
    have hAffC : Aff C = C + t • (D - B) := by
      rw [hAff_def]
      have hΔ' : (D.ofLp 0 - B.ofLp 0) * (C.ofLp 1 - B.ofLp 1) -
          (D.ofLp 1 - B.ofLp 1) * (C.ofLp 0 - B.ofLp 0) ≠ 0 := hΔ.ne'
      ext i
      fin_cases i <;>
        simp only [bvec, u, Δ, c, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;>
        field_simp [hΔ'] <;> ring
    constructor
    · rintro ⟨w, hw | hw | hw, rfl⟩
      · rw [hw]
        exact Or.inl hAffB
      · rw [hw]
        exact Or.inr (Or.inl hAffC)
      · rw [hw]
        exact Or.inr (Or.inr hAffD)
    · rintro (hz | hz | hz)
      · rw [hz]
        exact ⟨B, Or.inl rfl, hAffB⟩
      · rw [hz]
        exact ⟨C, Or.inr (Or.inl rfl), hAffC⟩
      · rw [hz]
        exact ⟨D, Or.inr (Or.inr rfl), hAffD⟩

private lemma exists_sep_2d (Q : Set (E 2)) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q)
    (hQne : Q.Nonempty) (C : E 2) (hCnotQ : C ∉ Q) :
    ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧
      ∀ q ∈ Q, 0 < a * (C 0 - q 0) + b * (C 1 - q 1) := by
  let distSq : E 2 → ℝ := fun x => (x 0 - C 0) ^ 2 + (x 1 - C 1) ^ 2
  have hcont : Continuous distSq := by
    have h0 : Continuous (fun x : E 2 => x 0 - C 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const
    have h1 : Continuous (fun x : E 2 => x 1 - C 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const
    exact (h0.pow 2).add (h1.pow 2)
  obtain ⟨q0, hq0Q, hq0min⟩ := hQcomp.exists_isMinOn hQne hcont.continuousOn
  let a : ℝ := C 0 - q0 0
  let b : ℝ := C 1 - q0 1
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hCq : C = q0 := by
      ext i
      fin_cases i
      · change C 0 = q0 0
        dsimp only [a] at ha
        linarith
      · change C 1 = q0 1
        dsimp only [b] at hb
        linarith
    exact hCnotQ (hCq ▸ hq0Q)
  refine ⟨a, b, hab_pos, fun q hqQ => ?_⟩
  let u0 : ℝ := q 0 - q0 0
  let u1 : ℝ := q 1 - q0 1
  let d : ℝ := a * u0 + b * u1
  have hd_le : d ≤ 0 := by
    by_contra hd_pos
    push Not at hd_pos
    let s : ℝ := u0 ^ 2 + u1 ^ 2
    have hs_nonneg : 0 ≤ s := by positivity
    let t : ℝ := min (1 / 2) (d / (s + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd_pos (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ d / (s + 1) := min_le_right _ _
    have hts_lt : t * s < d := by
      have h1 : t * (s + 1) ≤ d := (le_div_iff₀ (by linarith)).mp ht_le_div
      linarith
    let qt : E 2 := (1 - t) • q0 + t • q
    have hqtQ : qt ∈ Q := hQconv hq0Q hqQ (by linarith) ht_pos.le (by ring)
    have hmin_qt : distSq q0 ≤ distSq qt := hq0min hqtQ
    have hdiff : distSq qt - distSq q0 = t * (t * s - 2 * d) := by
      have hqt0 : qt 0 - C 0 = -a + t * u0 := by
        change (1 - t) * q0 0 + t * q 0 - C 0 = -(C 0 - q0 0) + t * (q 0 - q0 0)
        ring
      have hqt1 : qt 1 - C 1 = -b + t * u1 := by
        change (1 - t) * q0 1 + t * q 1 - C 1 = -(C 1 - q0 1) + t * (q 1 - q0 1)
        ring
      have hq00 : q0 0 - C 0 = -a := by dsimp only [a]; ring
      have hq01 : q0 1 - C 1 = -b := by dsimp only [b]; ring
      dsimp only [distSq, s, d]
      rw [hqt0, hqt1, hq00, hq01]
      ring
    have hneg : t * (t * s - 2 * d) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith
  have hid : a * (C 0 - q 0) + b * (C 1 - q 1) = (a ^ 2 + b ^ 2) - d := by
    dsimp only [a, b, u0, u1, d]
    ring
  linarith

private lemma ratio_convexHull_finset_le :
    ∀ n : ℕ, ∀ S : Finset (E 2), S.card = n →
      (interior (convexHull ℝ (S : Set (E 2)))).Nonempty →
      ratio (convexHull ℝ (S : Set (E 2))) ≤ ratio (stdSimplex 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hint
    by_cases hred : ∃ v ∈ S, v ∈ convexHull ℝ ((S.erase v : Finset (E 2)) : Set (E 2))
    · obtain ⟨v, hvS, hvconv⟩ := hred
      have heq : convexHull ℝ (S : Set (E 2)) =
          convexHull ℝ ((S.erase v : Finset (E 2)) : Set (E 2)) := by
        apply Set.Subset.antisymm
        · refine convexHull_min ?_ (convex_convexHull ℝ _)
          intro x hx
          by_cases hxv : x = v
          · rwa [hxv]
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩))
        · exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v S))
      rw [heq] at hint ⊢
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
      exact ih (S.erase v).card (by rw [Finset.card_erase_of_mem hvS]; omega) (S.erase v) rfl hint
    · push Not at hred
      have hvol_pos : 0 < volume (convexHull ℝ (S : Set (E 2))) :=
        lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_interior hint)
          (measure_mono interior_subset)
      by_cases hle2 : S.card ≤ 2
      · exfalso
        have hvol0 : volume (convexHull ℝ (S : Set (E 2))) = 0 := by
          rcases Nat.eq_zero_or_pos S.card with h0 | hpos
          · rw [Finset.card_eq_zero.mp h0]
            simp
          · rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt2
            · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
              have hsub : convexHull ℝ (({a, b} : Finset (E 2)) : Set (E 2)) ⊆
                  convexHull ℝ ({a, b, a} : Set (E 2)) :=
                convexHull_mono (by intro x hx; simp at hx ⊢; tauto)
              exact measure_mono_null hsub
                (volume_convexHull_triple_eq_zero a b a (by simp [det2]))
            · have h1 : S.card = 1 := by omega
              obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
              have hsub : convexHull ℝ (({a} : Finset (E 2)) : Set (E 2)) ⊆
                  convexHull ℝ ({a, a, a} : Set (E 2)) :=
                convexHull_mono (by intro x hx; simp at hx ⊢; exact hx)
              exact measure_mono_null hsub
                (volume_convexHull_triple_eq_zero a a a (by simp [det2]))
        exact hvol_pos.ne' hvol0
      · by_cases heq3 : S.card = 3
        · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp heq3
          have hcoe : (({a, b, c} : Finset (E 2)) : Set (E 2)) = {a, b, c} := by
            ext x
            simp
          rw [hcoe] at hvol_pos ⊢
          have hdet : det2 (b - a) (c - a) ≠ 0 := by
            intro h0
            exact hvol_pos.ne' (volume_convexHull_triple_eq_zero a b c h0)
          rw [convexHull_triple_eq_image a b c hdet, ratio_image_affine]
        · have hge4 : 4 ≤ S.card := by omega
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨C, hCS⟩ := hSne
          let S' : Finset (E 2) := S.erase C
          have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hCS
          have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
          let Q : Set (E 2) := convexHull ℝ (S' : Set (E 2))
          have hQcomp : IsCompact Q := S'.finite_toSet.isCompact_convexHull ℝ
          have hQconv : Convex ℝ Q := convex_convexHull ℝ _
          have hCnotQ : C ∉ Q := hred C hCS
          have hQne : Q.Nonempty := by
            obtain ⟨p0, hp0⟩ := hS'ne
            exact ⟨p0, subset_convexHull ℝ _ (Finset.mem_coe.mpr hp0)⟩
          obtain ⟨a, b, hab_pos, hsep⟩ := exists_sep_2d Q hQcomp hQconv hQne C hCnotQ
          let f : E 2 → ℝ := fun x => a * x 0 + b * x 1
          have hfpos : ∀ p ∈ S', 0 < f (C - p) := fun p hp =>
            hsep p (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))
          let g : E 2 → ℝ := fun x => -b * x 0 + a * x 1
          let slope : E 2 → ℝ := fun p => g (p - C) / f (C - p)
          have hslope_id : ∀ p ∈ S', ∀ q ∈ S',
              (a ^ 2 + b ^ 2) * det2 (p - C) (q - C) =
                f (C - p) * f (C - q) * (slope p - slope q) := by
            intro p hp q hq
            have hfp : f (C - p) ≠ 0 := (hfpos p hp).ne'
            have hfq : f (C - q) ≠ 0 := (hfpos q hq).ne'
            dsimp only [slope]
            field_simp [hfp, hfq]
            simp only [f, g, det2, PiLp.sub_apply]
            ring
          have hslope_inj : ∀ p ∈ S', ∀ q ∈ S', slope p = slope q → p = q := by
            intro p hp q hq hspq
            by_contra hpq
            have hfp : 0 < f (C - p) := hfpos p hp
            have hfq : 0 < f (C - q) := hfpos q hq
            have hgpq : f (C - q) * g (p - C) = f (C - p) * g (q - C) := by
              dsimp only [slope] at hspq
              have h1 := (div_eq_div_iff hfp.ne' hfq.ne').mp hspq
              linarith
            let w : E 2 := f (C - q) • (p - C) - f (C - p) • (q - C)
            have hfw : a * w 0 + b * w 1 = 0 := by
              simp only [w, f, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have hgw : -b * w 0 + a * w 1 = 0 := by
              have : -b * w 0 + a * w 1 = f (C - q) * g (p - C) - f (C - p) * g (q - C) := by
                simp only [w, g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              linarith
            have hw0 : w = 0 := by
              have hx0 : (a ^ 2 + b ^ 2) * w 0 = 0 := by
                calc (a ^ 2 + b ^ 2) * w 0
                    = a * (a * w 0 + b * w 1) - b * (-b * w 0 + a * w 1) := by ring
                  _ = 0 := by rw [hfw, hgw]; ring
              have hx1 : (a ^ 2 + b ^ 2) * w 1 = 0 := by
                calc (a ^ 2 + b ^ 2) * w 1
                    = b * (a * w 0 + b * w 1) + a * (-b * w 0 + a * w 1) := by ring
                  _ = 0 := by rw [hfw, hgw]; ring
              ext i
              fin_cases i
              · exact (mul_eq_zero.mp hx0).resolve_left hab_pos.ne'
              · exact (mul_eq_zero.mp hx1).resolve_left hab_pos.ne'
            have hpS : p ∈ S := Finset.mem_of_mem_erase hp
            have hqS : q ∈ S := Finset.mem_of_mem_erase hq
            have hpC : p ≠ C := Finset.ne_of_mem_erase hp
            have hqC : q ≠ C := Finset.ne_of_mem_erase hq
            rcases lt_trichotomy (f (C - p)) (f (C - q)) with hlt | heq | hgt
            · have hp_comb : (1 - f (C - p) / f (C - q)) • C +
                  (f (C - p) / f (C - q)) • q = p := by
                ext i
                have hwi := congrArg (fun z : E 2 => z i) hw0
                simp only [w, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hwi
                change (1 - f (C - p) / f (C - q)) * C i + (f (C - p) / f (C - q)) * q i = p i
                field_simp [hfq.ne']
                linarith
              have hCmem : C ∈ convexHull ℝ ((S.erase p : Finset (E 2)) : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hpC.symm, hCS⟩))
              have hqmem : q ∈ convexHull ℝ ((S.erase p : Finset (E 2)) : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hpq, hqS⟩))
              have hpmem : (1 - f (C - p) / f (C - q)) • C + (f (C - p) / f (C - q)) • q ∈
                  convexHull ℝ ((S.erase p : Finset (E 2)) : Set (E 2)) :=
                convex_convexHull ℝ _ hCmem hqmem
                  (by rw [sub_nonneg, div_le_one hfq]; exact hlt.le)
                  (div_nonneg hfp.le hfq.le) (by ring)
              rw [hp_comb] at hpmem
              exact hred p hpS hpmem
            · apply hpq
              ext i
              have hwi := congrArg (fun z : E 2 => z i) hw0
              simp only [w, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hwi
              rw [heq] at hwi
              nlinarith
            · have hq_comb : (1 - f (C - q) / f (C - p)) • C +
                  (f (C - q) / f (C - p)) • p = q := by
                ext i
                have hwi := congrArg (fun z : E 2 => z i) hw0
                simp only [w, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hwi
                change (1 - f (C - q) / f (C - p)) * C i + (f (C - q) / f (C - p)) * p i = q i
                field_simp [hfp.ne']
                linarith
              have hCmem : C ∈ convexHull ℝ ((S.erase q : Finset (E 2)) : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqC.symm, hCS⟩))
              have hpmem : p ∈ convexHull ℝ ((S.erase q : Finset (E 2)) : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hpq, hpS⟩))
              have hqmem : (1 - f (C - q) / f (C - p)) • C + (f (C - q) / f (C - p)) • p ∈
                  convexHull ℝ ((S.erase q : Finset (E 2)) : Set (E 2)) :=
                convex_convexHull ℝ _ hCmem hpmem
                  (by rw [sub_nonneg, div_le_one hfp]; exact hgt.le)
                  (div_nonneg hfq.le hfp.le) (by ring)
              rw [hq_comb] at hqmem
              exact hred q hqS hqmem
          obtain ⟨B, hBS', hBmax⟩ := Finset.exists_max_image S' slope hS'ne
          obtain ⟨D, hDS', hDmin⟩ := Finset.exists_min_image S' slope hS'ne
          have hBD : B ≠ D := by
            intro hEq
            have hcard1 : S'.card ≤ 1 := by
              have hsub : S' ⊆ {B} := by
                intro p hp
                rw [Finset.mem_singleton]
                have hle : slope p ≤ slope B := hBmax p hp
                have hge : slope B ≤ slope p := by rw [hEq]; exact hDmin p hp
                exact hslope_inj p hp B hBS' (le_antisymm hle hge)
              exact le_trans (Finset.card_le_card hsub) (by simp)
            omega
          have hslopeDB : slope D < slope B :=
            lt_of_le_of_ne (hDmin B hBS') (fun h => hBD (hslope_inj B hBS' D hDS' h.symm))
          have hΔ : 0 < det2 (D - B) (C - B) := by
            have hid := hslope_id B hBS' D hDS'
            have hdet_eq : det2 (D - B) (C - B) = det2 (B - C) (D - C) := by
              simp only [det2, PiLp.sub_apply]
              ring
            rw [hdet_eq]
            have hrhs : 0 < f (C - B) * f (C - D) * (slope B - slope D) :=
              mul_pos (mul_pos (hfpos B hBS') (hfpos D hDS')) (by linarith)
            nlinarith
          let R : Finset (E 2) := (S'.erase B).erase D
          have hDmem_erase : D ∈ S'.erase B := Finset.mem_erase.mpr ⟨hBD.symm, hDS'⟩
          have hRcard : R.card = S.card - 3 := by
            dsimp only [R]
            rw [Finset.card_erase_of_mem hDmem_erase, Finset.card_erase_of_mem hBS', hS'card]
            omega
          have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
          have hR_props : ∀ p ∈ R, 0 < det2 (p - B) (C - B) ∧ 0 < det2 (C - D) (p - D) ∧
              det2 (D - B) (p - B) < 0 := by
            intro p hpR
            have hpD : p ≠ D := Finset.ne_of_mem_erase hpR
            have hp_eB : p ∈ S'.erase B := Finset.mem_of_mem_erase hpR
            have hpB : p ≠ B := Finset.ne_of_mem_erase hp_eB
            have hpS' : p ∈ S' := Finset.mem_of_mem_erase hp_eB
            have hpS : p ∈ S := Finset.mem_of_mem_erase hpS'
            have hpC : p ≠ C := Finset.ne_of_mem_erase hpS'
            have hs_ltB : slope p < slope B :=
              lt_of_le_of_ne (hBmax p hpS') (fun h => hpB (hslope_inj p hpS' B hBS' h))
            have hs_gtD : slope D < slope p :=
              lt_of_le_of_ne (hDmin p hpS') (fun h => hpD (hslope_inj p hpS' D hDS' h.symm))
            have h1 : 0 < det2 (p - B) (C - B) := by
              have hid := hslope_id B hBS' p hpS'
              have heq : det2 (p - B) (C - B) = det2 (B - C) (p - C) := by
                simp only [det2, PiLp.sub_apply]
                ring
              rw [heq]
              have hrhs : 0 < f (C - B) * f (C - p) * (slope B - slope p) :=
                mul_pos (mul_pos (hfpos B hBS') (hfpos p hpS')) (by linarith)
              nlinarith
            have h2 : 0 < det2 (C - D) (p - D) := by
              have hid := hslope_id p hpS' D hDS'
              have heq : det2 (C - D) (p - D) = det2 (p - C) (D - C) := by
                simp only [det2, PiLp.sub_apply]
                ring
              rw [heq]
              have hrhs : 0 < f (C - p) * f (C - D) * (slope p - slope D) :=
                mul_pos (mul_pos (hfpos p hpS') (hfpos D hDS')) (by linarith)
              nlinarith
            have h3 : det2 (D - B) (p - B) < 0 := by
              by_contra hge
              push Not at hge
              have hpT : p ∈ convexHull ℝ ({B, C, D} : Set (E 2)) :=
                (convexHull_triple_iff B C D hΔ p).mpr ⟨hge, h1.le, h2.le⟩
              have hsub : ({B, C, D} : Set (E 2)) ⊆ ((S.erase p : Finset (E 2)) : Set (E 2)) := by
                rintro z (rfl | rfl | rfl)
                · exact Finset.mem_coe.mpr
                    (Finset.mem_erase.mpr ⟨hpB.symm, Finset.mem_of_mem_erase hBS'⟩)
                · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hpC.symm, hCS⟩)
                · exact Finset.mem_coe.mpr
                    (Finset.mem_erase.mpr ⟨hpD.symm, Finset.mem_of_mem_erase hDS'⟩)
              exact hred p hpS (convexHull_mono hsub hpT)
            exact ⟨h1, h2, h3⟩
          let tB : E 2 → ℝ := fun p => det2 (p - B) (C - B) / det2 (D - B) (p - B)
          let tD : E 2 → ℝ := fun p => det2 (C - D) (p - D) / (-det2 (D - B) (p - B))
          obtain ⟨p1, hp1R, hp1max⟩ := Finset.exists_max_image R tB hRne
          obtain ⟨p2, hp2R, hp2min⟩ := Finset.exists_min_image R tD hRne
          let t1 : ℝ := tB p1
          let t2 : ℝ := tD p2
          have ht1 : t1 < 0 := by
            obtain ⟨h1, _, h3⟩ := hR_props p1 hp1R
            exact div_neg_of_pos_of_neg h1 h3
          have ht2 : 0 < t2 := by
            obtain ⟨_, h2, h3⟩ := hR_props p2 hp2R
            exact div_pos h2 (by linarith)
          have hQ1 : ∀ q ∈ Q, det2 (D - B) (q - B) ≤ 0 := by
            have hsub : Q ⊆ {z : E 2 | det2 (D - B) (z - B) ≤ 0} := by
              refine convexHull_min ?_ ?_
              · intro p hp
                have hp' : p ∈ S' := Finset.mem_coe.mp hp
                by_cases hpB : p = B
                · change det2 (D - B) (p - B) ≤ 0
                  rw [hpB]
                  simp [det2]
                · by_cases hpD : p = D
                  · change det2 (D - B) (p - B) ≤ 0
                    rw [hpD, det2_self]
                  · have hpR : p ∈ R :=
                      Finset.mem_erase.mpr ⟨hpD, Finset.mem_erase.mpr ⟨hpB, hp'⟩⟩
                    exact (hR_props p hpR).2.2.le
              · intro x hx y hy s u hs hu hsu
                change det2 (D - B) (x - B) ≤ 0 at hx
                change det2 (D - B) (y - B) ≤ 0 at hy
                change det2 (D - B) ((s • x + u • y) - B) ≤ 0
                rw [det2_convex_comb_right _ _ _ _ _ _ hsu]
                nlinarith
            exact fun q hq => hsub hq
          have hQ_sides : ∀ t : ℝ, t1 ≤ t → t ≤ t2 →
              (∀ q ∈ Q, 0 ≤ det2 (q - B) (C + t • (D - B) - B)) ∧
              (∀ q ∈ Q, 0 ≤ det2 (C + t • (D - B) - D) (q - D)) := by
            intro t ht1le ht2le
            constructor
            · have hsub : Q ⊆ {z : E 2 | 0 ≤ det2 (z - B) (C + t • (D - B) - B)} := by
                refine convexHull_min ?_ ?_
                · intro p hp
                  have hp' : p ∈ S' := Finset.mem_coe.mp hp
                  by_cases hpB : p = B
                  · change 0 ≤ det2 (p - B) (C + t • (D - B) - B)
                    rw [hpB]
                    simp [det2]
                  · by_cases hpD : p = D
                    · change 0 ≤ det2 (p - B) (C + t • (D - B) - B)
                      rw [hpD]
                      have heq : det2 (D - B) (C + t • (D - B) - B) = det2 (D - B) (C - B) := by
                        simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                          smul_eq_mul]
                        ring
                      rw [heq]
                      exact hΔ.le
                    · have hpR : p ∈ R :=
                        Finset.mem_erase.mpr ⟨hpD, Finset.mem_erase.mpr ⟨hpB, hp'⟩⟩
                      obtain ⟨_, _, h3⟩ := hR_props p hpR
                      have htle : tB p ≤ t := le_trans (hp1max p hpR) ht1le
                      have hexp : det2 (p - B) (C + t • (D - B) - B) =
                          det2 (p - B) (C - B) - t * det2 (D - B) (p - B) := by
                        simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                          smul_eq_mul]
                        ring
                      change 0 ≤ det2 (p - B) (C + t • (D - B) - B)
                      rw [hexp]
                      have hmul : t * det2 (D - B) (p - B) ≤ tB p * det2 (D - B) (p - B) :=
                        mul_le_mul_of_nonpos_right htle h3.le
                      have htb : tB p * det2 (D - B) (p - B) = det2 (p - B) (C - B) :=
                        div_mul_cancel₀ _ h3.ne
                      linarith
                · intro x hx y hy s u hs hu hsu
                  change 0 ≤ det2 (x - B) (C + t • (D - B) - B) at hx
                  change 0 ≤ det2 (y - B) (C + t • (D - B) - B) at hy
                  change 0 ≤ det2 ((s • x + u • y) - B) (C + t • (D - B) - B)
                  rw [det2_convex_comb_left _ _ _ _ _ _ hsu]
                  nlinarith
              exact fun q hq => hsub hq
            · have hsub : Q ⊆ {z : E 2 | 0 ≤ det2 (C + t • (D - B) - D) (z - D)} := by
                refine convexHull_min ?_ ?_
                · intro p hp
                  have hp' : p ∈ S' := Finset.mem_coe.mp hp
                  by_cases hpD : p = D
                  · change 0 ≤ det2 (C + t • (D - B) - D) (p - D)
                    rw [hpD]
                    simp [det2]
                  · by_cases hpB : p = B
                    · change 0 ≤ det2 (C + t • (D - B) - D) (p - D)
                      rw [hpB]
                      have heq : det2 (C + t • (D - B) - D) (B - D) = det2 (D - B) (C - B) := by
                        simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                          smul_eq_mul]
                        ring
                      rw [heq]
                      exact hΔ.le
                    · have hpR : p ∈ R :=
                        Finset.mem_erase.mpr ⟨hpD, Finset.mem_erase.mpr ⟨hpB, hp'⟩⟩
                      obtain ⟨_, _, h3⟩ := hR_props p hpR
                      have htle : t ≤ tD p := le_trans ht2le (hp2min p hpR)
                      have hexp : det2 (C + t • (D - B) - D) (p - D) =
                          det2 (C - D) (p - D) + t * det2 (D - B) (p - B) := by
                        simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                          smul_eq_mul]
                        ring
                      change 0 ≤ det2 (C + t • (D - B) - D) (p - D)
                      rw [hexp]
                      have hneg : 0 < -det2 (D - B) (p - B) := by linarith
                      have hmul : t * (-det2 (D - B) (p - B)) ≤
                          tD p * (-det2 (D - B) (p - B)) :=
                        mul_le_mul_of_nonneg_right htle hneg.le
                      have htd : tD p * (-det2 (D - B) (p - B)) = det2 (C - D) (p - D) :=
                        div_mul_cancel₀ _ hneg.ne'
                      linarith
                · intro x hx y hy s u hs hu hsu
                  change 0 ≤ det2 (C + t • (D - B) - D) (x - D) at hx
                  change 0 ≤ det2 (C + t • (D - B) - D) (y - D) at hy
                  change 0 ≤ det2 (C + t • (D - B) - D) ((s • x + u • y) - D)
                  rw [det2_convex_comb_right _ _ _ _ _ _ hsu]
                  nlinarith
              exact fun q hq => hsub hq
          have hP_eq : ∀ t : ℝ, t1 ≤ t → t ≤ t2 →
              convexHull ℝ (insert (C + t • (D - B)) (S' : Set (E 2))) =
                Q ∪ convexHull ℝ ({B, C + t • (D - B), D} : Set (E 2)) := by
            intro t ht1le ht2le
            have hΔt : det2 (D - B) (C + t • (D - B) - B) = det2 (D - B) (C - B) := by
              simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            obtain ⟨hQ2, hQ3⟩ := hQ_sides t ht1le ht2le
            have hUconv : Convex ℝ (Q ∪ convexHull ℝ ({B, C + t • (D - B), D} : Set (E 2))) :=
              convex_union_poly_triangle Q hQconv B (C + t • (D - B)) D
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr hBS'))
                (subset_convexHull ℝ _ (Finset.mem_coe.mpr hDS'))
                (by rw [hΔt]; exact hΔ) hQ1 hQ2 hQ3
            apply Set.Subset.antisymm
            · refine convexHull_min ?_ hUconv
              rintro x (rfl | hx)
              · exact Or.inr (subset_convexHull ℝ _ (by simp))
              · exact Or.inl (subset_convexHull ℝ _ hx)
            · refine Set.union_subset ?_ ?_
              · exact convexHull_mono (Set.subset_insert _ _)
              · refine convexHull_mono ?_
                rintro x (rfl | rfl | rfl)
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hBS')
                · exact Set.mem_insert _ _
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hDS')
          have hP0_eq : convexHull ℝ (S : Set (E 2)) =
              Q ∪ convexHull ℝ ({B, C, D} : Set (E 2)) := by
            have h0 := hP_eq 0 ht1.le ht2.le
            simp only [zero_smul, add_zero] at h0
            have hS_ins : insert C (S' : Set (E 2)) = (S : Set (E 2)) := by
              ext x
              simp only [Set.mem_insert_iff, Finset.mem_coe, S', Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨_, hx⟩)
                · exact hCS
                · exact hx
              · intro hx
                by_cases hxc : x = C
                · exact Or.inl hxc
                · exact Or.inr ⟨hxc, hx⟩
            rwa [hS_ins] at h0
          have hP0_comp : IsCompact (convexHull ℝ (S : Set (E 2))) :=
            S.finite_toSet.isCompact_convexHull ℝ
          have hshear_max := ratio_le_max_shear B C D hΔ (convexHull ℝ (S : Set (E 2)))
            hP0_comp ht1 ht2
          let C1 : E 2 := C + t1 • (D - B)
          let C2 : E 2 := C + t2 • (D - B)
          have hP1_img : shearFun B C D t1 '' convexHull ℝ (S : Set (E 2)) =
              convexHull ℝ (insert C1 (S' : Set (E 2))) := by
            rw [hP0_eq, shearFun_image_union Q B C D hΔ hQ1 t1,
              ← hP_eq t1 le_rfl (le_trans ht1.le ht2.le)]
          have hP2_img : shearFun B C D t2 '' convexHull ℝ (S : Set (E 2)) =
              convexHull ℝ (insert C2 (S' : Set (E 2))) := by
            rw [hP0_eq, shearFun_image_union Q B C D hΔ hQ1 t2,
              ← hP_eq t2 (le_trans ht1.le ht2.le) le_rfl]
          rw [hP1_img, hP2_img] at hshear_max
          have hP1_le : ratio (convexHull ℝ (insert C1 (S' : Set (E 2)))) ≤
              ratio (stdSimplex 2) := by
            let S1 : Finset (E 2) := insert C1 (S'.erase B)
            have hp1_in_eB : p1 ∈ S'.erase B := Finset.mem_of_mem_erase hp1R
            have hdet1_0 : det2 (p1 - B) (C1 - B) = 0 := by
              have h3 := (hR_props p1 hp1R).2.2
              have hexp : det2 (p1 - B) (C1 - B) =
                  det2 (p1 - B) (C - B) - t1 * det2 (D - B) (p1 - B) := by
                simp only [C1, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hexp]
              have htb : t1 * det2 (D - B) (p1 - B) = det2 (p1 - B) (C - B) :=
                div_mul_cancel₀ _ h3.ne
              linarith
            have hB_in : B ∈ convexHull ℝ (S1 : Set (E 2)) := by
              have h3 := (hR_props p1 hp1R).2.2
              let w1 : ℝ := -det2 (D - B) (p1 - B)
              let w2 : ℝ := det2 (D - B) (C - B)
              have hw1 : 0 < w1 := by linarith
              have hwsum : 0 < w1 + w2 := by linarith
              have hBcomb : (w1 / (w1 + w2)) • C1 + (w2 / (w1 + w2)) • p1 = B := by
                have hc := det2_cramer (D - B) (p1 - B) (C1 - B)
                have hswap : det2 (C1 - B) (p1 - B) = 0 := by
                  have : det2 (C1 - B) (p1 - B) = -det2 (p1 - B) (C1 - B) := by
                    simp only [det2]; ring
                  rw [this, hdet1_0, neg_zero]
                have hΔ1 : det2 (D - B) (C1 - B) = w2 := by
                  simp only [C1, w2, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                    smul_eq_mul]
                  ring
                rw [hswap, zero_smul, zero_add, hΔ1] at hc
                ext i
                have hci := congrArg (fun z : E 2 => z i) hc
                simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hci
                change (w1 / (w1 + w2)) * C1 i + (w2 / (w1 + w2)) * p1 i = B i
                field_simp [hwsum.ne']
                have : det2 (D - B) (p1 - B) = -w1 := by dsimp only [w1]; ring
                rw [this] at hci
                linarith
              have hC1mem : C1 ∈ convexHull ℝ (S1 : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
              have hp1mem : p1 ∈ convexHull ℝ (S1 : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp1_in_eB))
              rw [← hBcomb]
              exact convex_convexHull ℝ _ hC1mem hp1mem
                (div_nonneg hw1.le hwsum.le) (div_nonneg hΔ.le hwsum.le)
                (by field_simp [hwsum.ne'])
            have hP1eq : convexHull ℝ (insert C1 (S' : Set (E 2))) =
                convexHull ℝ (S1 : Set (E 2)) := by
              apply Set.Subset.antisymm
              · refine convexHull_min ?_ (convex_convexHull ℝ _)
                rintro x (rfl | hx)
                · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                · by_cases hxB : x = B
                  · rwa [hxB]
                  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
                      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxB, Finset.mem_coe.mp hx⟩)))
              · refine convexHull_mono ?_
                intro x hx
                simp only [S1, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                  Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hx ⊢
                rcases hx with rfl | ⟨hx', _⟩
                · exact Or.inl rfl
                · exact Or.inr hx'
            have hS1_lt : S1.card < n := by
              have h1 : S1.card ≤ (S'.erase B).card + 1 := Finset.card_insert_le _ _
              have h2 : (S'.erase B).card = S'.card - 1 := Finset.card_erase_of_mem hBS'
              omega
            have hP1_int : (interior (convexHull ℝ (S1 : Set (E 2)))).Nonempty := by
              rw [← hP1eq]
              have hΔ1 : det2 (D - B) (C1 - B) ≠ 0 := by
                have heq : det2 (D - B) (C1 - B) = det2 (D - B) (C - B) := by
                  simp only [C1, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                    smul_eq_mul]
                  ring
                rw [heq]
                exact hΔ.ne'
              have hsubT : convexHull ℝ ({B, D, C1} : Set (E 2)) ⊆
                  convexHull ℝ (insert C1 (S' : Set (E 2))) := by
                refine convexHull_mono ?_
                rintro x (rfl | rfl | rfl)
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hBS')
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hDS')
                · exact Set.mem_insert _ _
              exact (interior_convexHull_triple_nonempty B D C1 hΔ1).mono (interior_mono hsubT)
            rw [hP1eq]
            exact ih S1.card hS1_lt S1 rfl hP1_int
          have hP2_le : ratio (convexHull ℝ (insert C2 (S' : Set (E 2)))) ≤
              ratio (stdSimplex 2) := by
            let S2 : Finset (E 2) := insert C2 (S'.erase D)
            have hp2_in_eD : p2 ∈ S'.erase D := by
              have hp2D : p2 ≠ D := Finset.ne_of_mem_erase hp2R
              have hp2S' : p2 ∈ S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2R)
              exact Finset.mem_erase.mpr ⟨hp2D, hp2S'⟩
            have hdet2_0 : det2 (C2 - D) (p2 - D) = 0 := by
              have h3 := (hR_props p2 hp2R).2.2
              have hneg : 0 < -det2 (D - B) (p2 - B) := by linarith
              have hexp : det2 (C2 - D) (p2 - D) =
                  det2 (C - D) (p2 - D) + t2 * det2 (D - B) (p2 - B) := by
                simp only [C2, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hexp]
              have htd : t2 * (-det2 (D - B) (p2 - B)) = det2 (C - D) (p2 - D) :=
                div_mul_cancel₀ _ hneg.ne'
              linarith
            have hD_in : D ∈ convexHull ℝ (S2 : Set (E 2)) := by
              have h3 := (hR_props p2 hp2R).2.2
              let w1 : ℝ := -det2 (D - B) (p2 - B)
              let w2 : ℝ := det2 (D - B) (C - B)
              have hw1 : 0 < w1 := by linarith
              have hwsum : 0 < w1 + w2 := by linarith
              have hDcomb : (w1 / (w1 + w2)) • C2 + (w2 / (w1 + w2)) • p2 = D := by
                have hc := det2_cramer (D - B) (p2 - D) (C2 - D)
                have hΔ2 : det2 (D - B) (C2 - D) = w2 := by
                  simp only [C2, w2, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                    smul_eq_mul]
                  ring
                have hp2eq : det2 (D - B) (p2 - D) = -w1 := by
                  simp only [w1, det2, PiLp.sub_apply]
                  ring
                rw [hdet2_0, zero_smul, zero_add, hΔ2, hp2eq] at hc
                ext i
                have hci := congrArg (fun z : E 2 => z i) hc
                simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hci
                change (w1 / (w1 + w2)) * C2 i + (w2 / (w1 + w2)) * p2 i = D i
                field_simp [hwsum.ne']
                linarith
              have hC2mem : C2 ∈ convexHull ℝ (S2 : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
              have hp2mem : p2 ∈ convexHull ℝ (S2 : Set (E 2)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp2_in_eD))
              rw [← hDcomb]
              exact convex_convexHull ℝ _ hC2mem hp2mem
                (div_nonneg hw1.le hwsum.le) (div_nonneg hΔ.le hwsum.le)
                (by field_simp [hwsum.ne'])
            have hP2eq : convexHull ℝ (insert C2 (S' : Set (E 2))) =
                convexHull ℝ (S2 : Set (E 2)) := by
              apply Set.Subset.antisymm
              · refine convexHull_min ?_ (convex_convexHull ℝ _)
                rintro x (rfl | hx)
                · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                · by_cases hxD : x = D
                  · rwa [hxD]
                  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
                      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxD, Finset.mem_coe.mp hx⟩)))
              · refine convexHull_mono ?_
                intro x hx
                simp only [S2, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                  Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hx ⊢
                rcases hx with rfl | ⟨hx', _⟩
                · exact Or.inl rfl
                · exact Or.inr hx'
            have hS2_lt : S2.card < n := by
              have h1 : S2.card ≤ (S'.erase D).card + 1 := Finset.card_insert_le _ _
              have h2 : (S'.erase D).card = S'.card - 1 := Finset.card_erase_of_mem hDS'
              omega
            have hP2_int : (interior (convexHull ℝ (S2 : Set (E 2)))).Nonempty := by
              rw [← hP2eq]
              have hΔ2 : det2 (D - B) (C2 - B) ≠ 0 := by
                have heq : det2 (D - B) (C2 - B) = det2 (D - B) (C - B) := by
                  simp only [C2, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
                    smul_eq_mul]
                  ring
                rw [heq]
                exact hΔ.ne'
              have hsubT : convexHull ℝ ({B, D, C2} : Set (E 2)) ⊆
                  convexHull ℝ (insert C2 (S' : Set (E 2))) := by
                refine convexHull_mono ?_
                rintro x (rfl | rfl | rfl)
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hBS')
                · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hDS')
                · exact Set.mem_insert _ _
              exact (interior_convexHull_triple_nonempty B D C2 hΔ2).mono (interior_mono hsubT)
            rw [hP2eq]
            exact ih S2.card hS2_lt S2 rfl hP2_int
          exact le_trans hshear_max (max_le hP1_le hP2_le)

private lemma ratio_nonneg {d : ℕ} (K : Set (E d)) : 0 ≤ ratio K := by
  unfold ratio
  exact div_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg))
    (pow_nonneg ENNReal.toReal_nonneg _)

private lemma simplexMaximises_two : SimplexMaximises 2 := by
  intro K ⟨hcomp, hconv, x0, hx0⟩
  let tr : E 2 ≃ₜ E 2 := Homeomorph.addRight (-x0)
  let K0 : Set (E 2) := (fun x => x + (-x0)) '' K
  have hratio_K0 : ratio K0 = ratio K :=
    ratio_image_affine (LinearEquiv.refl ℝ (E 2)) (-x0) K
  rw [← hratio_K0]
  have hK0_comp : IsCompact K0 := hcomp.image tr.continuous
  have hK0_conv : Convex ℝ K0 := by
    simpa [K0, add_comm] using hconv.translate (-x0)
  have h0_int : (0 : E 2) ∈ interior K0 := by
    have h1 : tr '' interior K = interior (tr '' K) := tr.image_interior K
    change (0 : E 2) ∈ interior (tr '' K)
    rw [← h1]
    exact ⟨x0, hx0, by simp [tr]⟩
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E 2) h0_int
  let r : ℝ := ε / 2
  have hrpos : 0 < r := by positivity
  have hcb_sub : Metric.closedBall (0 : E 2) r ⊆ K0 := fun x hx =>
    interior_subset (hball (by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      dsimp only [r] at hx
      linarith))
  let e0 : E 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let F0 : Finset (E 2) := {r • e0, (-r) • e0, r • e1, (-r) • e1}
  have hnorm_e0 : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, EuclideanSpace.single]
  have hnorm_e1 : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, EuclideanSpace.single]
  have hF0_sub : (F0 : Set (E 2)) ⊆ K0 := by
    intro p hp
    apply hcb_sub
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [F0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [norm_smul, hnorm_e0, hnorm_e1, abs_of_pos hrpos]
  have hre0 : r • e0 ∈ convexHull ℝ (F0 : Set (E 2)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hne0 : (-r) • e0 ∈ convexHull ℝ (F0 : Set (E 2)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hre1 : r • e1 ∈ convexHull ℝ (F0 : Set (E 2)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hne1 : (-r) • e1 ∈ convexHull ℝ (F0 : Set (E 2)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  have hcb_half_sub : Metric.closedBall (0 : E 2) (r / 2) ⊆ convexHull ℝ (F0 : Set (E 2)) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq
    have hq0 : |q 0| ≤ r / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 0) hq
    have hq1 : |q 1| ≤ r / 2 :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 1) hq
    rw [abs_le] at hq0 hq1
    let tx : ℝ := (2 * q 0 + r) / (2 * r)
    let ty : ℝ := (2 * q 1 + r) / (2 * r)
    let px : E 2 := tx • (r • e0) + (1 - tx) • ((-r) • e0)
    let py : E 2 := ty • (r • e1) + (1 - ty) • ((-r) • e1)
    have hpx : px ∈ convexHull ℝ (F0 : Set (E 2)) := by
      refine convex_convexHull ℝ _ hre0 hne0 (div_nonneg (by linarith) (by linarith)) ?_ (by ring)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hpy : py ∈ convexHull ℝ (F0 : Set (E 2)) := by
      refine convex_convexHull ℝ _ hre1 hne1 (div_nonneg (by linarith) (by linarith)) ?_ (by ring)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
    have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
    have he10 : e1 0 = 0 := by simp [e1, EuclideanSpace.single]
    have he11 : e1 1 = 1 := by simp [e1, EuclideanSpace.single]
    have hcomb : (1 / 2 : ℝ) • px + (1 / 2 : ℝ) • py = q := by
      ext i
      fin_cases i
      · change (1 / 2 : ℝ) * (tx * (r * e0 0) + (1 - tx) * ((-r) * e0 0)) +
            (1 / 2 : ℝ) * (ty * (r * e1 0) + (1 - ty) * ((-r) * e1 0)) = q 0
        rw [he00, he10]
        dsimp only [tx]
        field_simp [hrpos.ne']
        ring
      · change (1 / 2 : ℝ) * (tx * (r * e0 1) + (1 - tx) * ((-r) * e0 1)) +
            (1 / 2 : ℝ) * (ty * (r * e1 1) + (1 - ty) * ((-r) * e1 1)) = q 1
        rw [he01, he11]
        dsimp only [ty]
        field_simp [hrpos.ne']
        ring
    rw [← hcomb]
    exact convex_convexHull ℝ _ hpx hpy (by norm_num) (by norm_num) (by norm_num)
  have hbound : ∀ c : ℝ, 0 < c → c < 1 → c ^ 8 * ratio K0 ≤ ratio (stdSimplex 2) := by
    intro c hc0 hc1
    let δ : ℝ := (1 - c) * r / 2
    have hδpos : 0 < δ := by positivity
    have hcov : K0 ⊆ ⋃ y : K0, Metric.ball (y : E 2) δ := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδpos⟩
    obtain ⟨t, ht⟩ := hK0_comp.elim_finite_subcover (fun y : K0 => Metric.ball (y : E 2) δ)
      (fun _ => Metric.isOpen_ball) hcov
    let F1 : Finset (E 2) := t.image Subtype.val
    let F : Finset (E 2) := F0 ∪ F1
    let P : Set (E 2) := convexHull ℝ (F : Set (E 2))
    have hF_sub : (F : Set (E 2)) ⊆ K0 := by
      intro p hp
      rw [Finset.coe_union] at hp
      rcases hp with hp0 | hp1
      · exact hF0_sub hp0
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hp1) with ⟨⟨y, hy⟩, _, rfl⟩
        exact hy
    have hP_sub : P ⊆ K0 := convexHull_min hF_sub hK0_conv
    have hcbP : Metric.closedBall (0 : E 2) (r / 2) ⊆ P :=
      Set.Subset.trans hcb_half_sub
        (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    have hP_int : (interior P).Nonempty := by
      refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E 2) (r / 2), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (by positivity)⟩⟩
      exact Set.Subset.trans Metric.ball_subset_closedBall hcbP
    have hP_ratio : ratio P ≤ ratio (stdSimplex 2) := ratio_convexHull_finset_le F.card F rfl hP_int
    have hcK_sub : (fun x : E 2 => c • x) '' K0 ⊆ P := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := ht hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨⟨y, hyK⟩, hyt, hxy⟩ := hx'
      rw [Metric.mem_ball, dist_eq_norm] at hxy
      have hyP : y ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨y, hyK⟩, hyt, rfl⟩)))
      let z : E 2 := (c / (1 - c)) • (x - y)
      have hzP : z ∈ P := by
        apply hcbP
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1c : 0 < 1 - c := by linarith
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc0.le h1c.le)]
        have hlt1 : c / (1 - c) * ‖x - y‖ < c / (1 - c) * δ :=
          mul_lt_mul_of_pos_left hxy (div_pos hc0 h1c)
        have hlt2 : c / (1 - c) * δ = c * (r / 2) := by
          dsimp only [δ]
          field_simp [h1c.ne']
        nlinarith
      have hcomb : c • y + (1 - c) • z = c • x := by
        have h1c : 1 - c ≠ 0 := by linarith
        ext i
        change c * y i + (1 - c) * ((c / (1 - c)) * (x i - y i)) = c * x i
        field_simp [h1c]
        ring
      dsimp only
      rw [← hcomb]
      exact convex_convexHull ℝ _ hyP hzP hc0.le (by linarith) (by ring)
    let Tc : E 2 ≃ₗ[ℝ] E 2 := diagEquiv c c hc0.ne' hc0.ne'
    have hTc_fun : (fun x : E 2 => Tc x + 0) = fun x : E 2 => c • x := by
      funext x
      ext i
      fin_cases i
      · change c * x 0 + 0 = c * x 0
        ring
      · change c * x 1 + 0 = c * x 1
        ring
    have hvol_cK : volume ((fun x : E 2 => c • x) '' K0) = ENNReal.ofReal (c ^ 2) * volume K0 := by
      have h1 := volume_image_affine Tc 0 K0
      rw [hTc_fun, haarScale_diagEquiv, abs_of_pos hc0, ← sq] at h1
      exact h1
    have hratio_cK : ratio ((fun x : E 2 => c • x) '' K0) = ratio K0 := by
      have h1 := ratio_image_affine Tc 0 K0
      rwa [hTc_fun] at h1
    have hvolK0_lt_top : volume K0 < ⊤ := hK0_comp.measure_lt_top
    have hvolK0_pos : 0 < (volume K0).toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_interior ⟨0, h0_int⟩)
        (measure_mono interior_subset)).ne' hvolK0_lt_top.ne
    have hP_comp : IsCompact P := F.finite_toSet.isCompact_convexHull ℝ
    have hvolP_pos : 0 < (volume P).toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_interior hP_int)
        (measure_mono interior_subset)).ne' hP_comp.measure_lt_top.ne
    have hvolP_le : (volume P).toReal ≤ (volume K0).toReal :=
      ENNReal.toReal_mono hvolK0_lt_top.ne (measure_mono hP_sub)
    let g_int : (Fin 3 → E 2) → ℝ := fun x => (volume (convexHull ℝ (Set.range x))).toReal
    have hg_cont : Continuous g_int := by
      have hfn : g_int = fun x => (volume (stdSimplex 2)).toReal * |det2 (x 1 - x 0) (x 2 - x 0)| :=
        funext volume_convexHull_fin3
      rw [hfn]
      exact continuous_const.mul continuous_abs_det2_triple
    have hg_intP : Integrable g_int (volume.restrict (Set.univ.pi (fun _ : Fin 3 => P))) :=
      continuous_integrableOn_pi_compact hP_comp hg_cont
    have hpi_sub : Set.univ.pi (fun _ : Fin 3 => (fun x : E 2 => c • x) '' K0) ⊆
        Set.univ.pi (fun _ : Fin 3 => P) := fun _ hx i hi => hcK_sub (hx i hi)
    have hnum_le : ∫ x in Set.univ.pi (fun _ : Fin 3 => (fun x : E 2 => c • x) '' K0), g_int x ≤
        ∫ x in Set.univ.pi (fun _ : Fin 3 => P), g_int x :=
      integral_mono_measure (Measure.restrict_mono hpi_sub le_rfl)
        (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hg_intP
    have hnum_cK : ∫ x in Set.univ.pi (fun _ : Fin 3 => (fun x : E 2 => c • x) '' K0), g_int x =
        c ^ 8 * ∫ x in Set.univ.pi (fun _ : Fin 3 => K0), g_int x := by
      have hvcK_toReal : (volume ((fun x : E 2 => c • x) '' K0)).toReal =
          c ^ 2 * (volume K0).toReal := by
        rw [hvol_cK, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hvcK_pos : 0 < (volume ((fun x : E 2 => c • x) '' K0)).toReal ^ 4 := by
        rw [hvcK_toReal]
        positivity
      unfold ratio at hratio_cK
      change (∫ x in Set.univ.pi (fun _ : Fin 3 => (fun x : E 2 => c • x) '' K0), g_int x) /
          (volume ((fun x : E 2 => c • x) '' K0)).toReal ^ 4 =
        (∫ x in Set.univ.pi (fun _ : Fin 3 => K0), g_int x) / (volume K0).toReal ^ 4 at hratio_cK
      rw [div_eq_iff hvcK_pos.ne'] at hratio_cK
      rw [hratio_cK, hvcK_toReal]
      have hvk_ne : (volume K0).toReal ≠ 0 := hvolK0_pos.ne'
      field_simp [hvk_ne]
    have hnumP_nonneg : 0 ≤ ∫ x in Set.univ.pi (fun _ : Fin 3 => P), g_int x :=
      integral_nonneg (fun _ => ENNReal.toReal_nonneg)
    have hpow_le : (volume P).toReal ^ 4 ≤ (volume K0).toReal ^ 4 :=
      pow_le_pow_left₀ hvolP_pos.le hvolP_le 4
    have hstep1 : c ^ 8 * ratio K0 ≤ ratio P := by
      unfold ratio
      change c ^ 8 * ((∫ x in Set.univ.pi (fun _ : Fin 3 => K0), g_int x) /
          (volume K0).toReal ^ 4) ≤
        (∫ x in Set.univ.pi (fun _ : Fin 3 => P), g_int x) / (volume P).toReal ^ 4
      calc c ^ 8 * ((∫ x in Set.univ.pi (fun _ : Fin 3 => K0), g_int x) / (volume K0).toReal ^ 4)
          = (c ^ 8 * ∫ x in Set.univ.pi (fun _ : Fin 3 => K0), g_int x) /
              (volume K0).toReal ^ 4 := by ring
        _ = (∫ x in Set.univ.pi (fun _ : Fin 3 => (fun x : E 2 => c • x) '' K0), g_int x) /
              (volume K0).toReal ^ 4 := by rw [← hnum_cK]
        _ ≤ (∫ x in Set.univ.pi (fun _ : Fin 3 => P), g_int x) / (volume K0).toReal ^ 4 :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ (∫ x in Set.univ.pi (fun _ : Fin 3 => P), g_int x) / (volume P).toReal ^ 4 :=
            div_le_div_of_nonneg_left hnumP_nonneg (by positivity) hpow_le
    exact le_trans hstep1 hP_ratio
  by_contra hlt
  push Not at hlt
  have hS0 : 0 ≤ ratio (stdSimplex 2) := ratio_nonneg (stdSimplex 2)
  have hKpos : 0 < ratio K0 := lt_of_le_of_lt hS0 hlt
  let η : ℝ := (ratio K0 - ratio (stdSimplex 2)) / (16 * ratio K0)
  have hηpos : 0 < η := div_pos (by linarith) (by linarith)
  have hηle : η ≤ 1 / 16 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let c : ℝ := 1 - η
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hbern2 : 1 - 2 * η ≤ c ^ 2 := by dsimp only [c]; nlinarith
  have hbern4 : 1 - 4 * η ≤ c ^ 4 := by
    have h1 : (1 - 2 * η) ^ 2 ≤ (c ^ 2) ^ 2 := by nlinarith
    have h2 : 1 - 4 * η ≤ (1 - 2 * η) ^ 2 := by nlinarith
    linarith
  have hbern8 : 1 - 8 * η ≤ c ^ 8 := by
    have h1 : (1 - 4 * η) ^ 2 ≤ (c ^ 4) ^ 2 := by nlinarith
    have h2 : 1 - 8 * η ≤ (1 - 4 * η) ^ 2 := by nlinarith
    linarith
  have hmul : (1 - 8 * η) * ratio K0 ≤ c ^ 8 * ratio K0 :=
    mul_le_mul_of_nonneg_right hbern8 hKpos.le
  have hval : (1 - 8 * η) * ratio K0 = (ratio K0 + ratio (stdSimplex 2)) / 2 := by
    dsimp only [η]
    field_simp [hKpos.ne']
    ring
  have hle := hbound c hc0 hc1
  linarith

end SylvesterLowDimProof

theorem BR.solution : Boundless.Problems.Curated.SylvesterRandomSimplexVolume.LowDim := by
  intro d hd1 hd2
  rcases Nat.lt_or_eq_of_le hd2 with hlt | rfl
  · have hd : d = 1 := by omega
    subst hd
    exact SylvesterLowDimProof.simplexMaximises_one
  · exact SylvesterLowDimProof.simplexMaximises_two
