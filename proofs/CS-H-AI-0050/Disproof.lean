import Boundless.Problems.ReserveLean.W49AiGlaGlobal

namespace CSHAI0050Disproof

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Reserve.EmergingAI.GLAGlobal

/-! ### Part 1: Moments and full support of the standard Gaussian measure -/

private def gMom : Nat → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | 6 => 15
  | _ => 0

private lemma integrable_pow_gaussian (k : Nat) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  cases k with
  | zero =>
    simp
  | succ k =>
    have hmem := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) ((k + 1 : Nat) : NNReal)
    have hnorm : Integrable (fun x : ℝ => ‖(id x : ℝ)‖ ^ ((k + 1 : Nat) : ℝ)) (gaussianReal 0 1) :=
      hmem.integrable_norm_rpow (by positivity) ENNReal.coe_ne_top
    refine hnorm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, id_eq, Real.norm_eq_abs, Real.rpow_natCast]

private lemma integral_odd_gaussian (k : Nat) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
  have h1 : ∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 1 =
      ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    exact integral_map (by fun_prop) (by fun_prop)
  have h2 : ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂gaussianReal 0 1 =
      -(∫ x : ℝ, x ^ (2 * k + 1) ∂gaussianReal 0 1) := by
    rw [← integral_neg]
    congr 1
    ext x
    rw [Odd.neg_pow ⟨k, rfl⟩]
  linarith

private lemma tendsto_pow_mul_gaussianPDFReal (m : Nat) :
    Tendsto (fun x : ℝ => -(x ^ (m + 1) * gaussianPDFReal 0 1 x)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => -(x ^ (m + 1) * gaussianPDFReal 0 1 x)) atBot (𝓝 0) := by
  have hpdf : ∀ x : ℝ, -(x ^ (m + 1) * gaussianPDFReal 0 1 x) =
      -((Real.sqrt (2 * Real.pi))⁻¹ * (x ^ (m + 1) * Real.exp (-(x ^ 2 / 2)))) := by
    intro x
    simp [gaussianPDFReal_def]
    ring
  have hpos : Tendsto (fun x : ℝ => x ^ (m + 1) * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (m + 1) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)
    have h2 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have hcomp := h1.comp h2
    refine squeeze_zero_norm' ?_ (by simpa using hcomp.const_mul ((2 : ℝ) ^ (m + 1)))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hexp : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 _) hexp)]
    have hpow : x ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * (x ^ 2 / 2) ^ (m + 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hx0 ?_ (m + 1)
      nlinarith
    have := mul_le_mul_of_nonneg_right hpow hexp
    simpa [Function.comp, mul_assoc] using this
  have hneg : Tendsto (fun x : ℝ => x ^ (m + 1) * Real.exp (-(x ^ 2 / 2))) atBot (𝓝 0) := by
    have hcomp := hpos.comp tendsto_neg_atBot_atTop
    have hmul := hcomp.const_mul ((-1 : ℝ) ^ (m + 1))
    simp only [mul_zero] at hmul
    refine hmul.congr fun x => ?_
    simp only [Function.comp, neg_sq]
    rw [← mul_assoc, ← mul_pow]
    ring_nf
  constructor
  · simpa [hpdf] using (hpos.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
  · simpa [hpdf] using (hneg.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg

private lemma integral_gaussian_step (m : Nat) :
    ∫ x : ℝ, x ^ (m + 2) ∂gaussianReal 0 1 =
      ((m + 1 : Nat) : ℝ) * ∫ x : ℝ, x ^ m ∂gaussianReal 0 1 := by
  have h1 : ∀ k : Nat, ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 =
      ∫ x : ℝ, x ^ k * gaussianPDFReal 0 1 x := by
    intro k
    rw [integral_gaussianReal_eq_integral_smul (hv := one_ne_zero)]
    congr 1; ext x; simp [smul_eq_mul, mul_comm]
  rw [h1 (m + 2), h1 m]
  have hint_m2 : Integrable (fun x : ℝ => x ^ (m + 2) * gaussianPDFReal 0 1 x) := by
    have hi := integrable_pow_gaussian (m + 2)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => gaussianPDF_lt_top)] at hi
    exact hi.congr (ae_of_all _ fun x => by simp [toReal_gaussianPDF])
  have hint_m : Integrable (fun x : ℝ => x ^ m * gaussianPDFReal 0 1 x) := by
    have hi := integrable_pow_gaussian m
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun x => gaussianPDF_lt_top)] at hi
    exact hi.congr (ae_of_all _ fun x => by simp [toReal_gaussianPDF])
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(t ^ (m + 1) * gaussianPDFReal 0 1 t))
        ((x ^ (m + 2) - ((m + 1 : Nat) : ℝ) * x ^ m) * gaussianPDFReal 0 1 x) x := by
    intro x
    have hpdf : (fun t : ℝ => gaussianPDFReal 0 1 t) =
        fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
      ext t
      rw [gaussianPDFReal_def]
      simp [neg_div]
    have hd_pdf : HasDerivAt (fun t : ℝ => gaussianPDFReal 0 1 t)
        (-x * gaussianPDFReal 0 1 x) x := by
      rw [hpdf]
      have hd1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
        convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1
        ring
      have hval : gaussianPDFReal 0 1 x =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := congrFun hpdf x
      rw [hval]
      convert (hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
      ring
    have hd_pow : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : Nat) : ℝ) * x ^ m) x := by
      simpa using hasDerivAt_pow (m + 1) x
    convert (hd_pow.mul hd_pdf).neg using 1
    ring
  have hzero : ∫ x : ℝ, (x ^ (m + 2) - ((m + 1 : Nat) : ℝ) * x ^ m) * gaussianPDFReal 0 1 x = 0 := by
    have hsub_int : Integrable (fun x : ℝ =>
        (x ^ (m + 2) - ((m + 1 : Nat) : ℝ) * x ^ m) * gaussianPDFReal 0 1 x) :=
      (hint_m2.sub (hint_m.const_mul _)).congr (ae_of_all _ fun x => by
        dsimp only [Pi.sub_apply]; ring)
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv hsub_int
      (tendsto_pow_mul_gaussianPDFReal m).2
      (tendsto_pow_mul_gaussianPDFReal m).1
    simpa using hftc
  have hsub : ∫ x : ℝ, (x ^ (m + 2) - ((m + 1 : Nat) : ℝ) * x ^ m) * gaussianPDFReal 0 1 x =
      (∫ x : ℝ, x ^ (m + 2) * gaussianPDFReal 0 1 x) -
      ((m + 1 : Nat) : ℝ) * (∫ x : ℝ, x ^ m * gaussianPDFReal 0 1 x) := by
    have heq : (fun x : ℝ => (x ^ (m + 2) - ((m + 1 : Nat) : ℝ) * x ^ m) * gaussianPDFReal 0 1 x) =
        (fun x : ℝ => x ^ (m + 2) * gaussianPDFReal 0 1 x -
          ((m + 1 : Nat) : ℝ) * (x ^ m * gaussianPDFReal 0 1 x)) := by
      ext x; ring
    rw [heq, integral_sub hint_m2 (hint_m.const_mul _), integral_const_mul]
  linarith

private lemma integral_pow_gaussian (k : Nat) (hk : k ≤ 6) :
    ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 = gMom k := by
  have h0 : ∫ x : ℝ, (x : ℝ) ^ 0 ∂gaussianReal 0 1 = 1 := by simp
  have h2 : ∫ x : ℝ, (x : ℝ) ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [integral_gaussian_step 0, h0]; norm_num
  have h4 : ∫ x : ℝ, (x : ℝ) ^ 4 ∂gaussianReal 0 1 = 3 := by
    rw [integral_gaussian_step 2, h2]; norm_num
  have h6 : ∫ x : ℝ, (x : ℝ) ^ 6 ∂gaussianReal 0 1 = 15 := by
    rw [integral_gaussian_step 4, h4]; norm_num
  match k with
  | 0 => exact h0
  | 1 => simp [gMom]
  | 2 => exact h2
  | 3 => simpa [gMom] using integral_odd_gaussian 1
  | 4 => exact h4
  | 5 => simpa [gMom] using integral_odd_gaussian 2
  | 6 => exact h6
  | k + 7 => omega

private instance instIsOpenPosGaussian01 : Measure.IsOpenPosMeasure (gaussianReal (0 : ℝ) 1) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hU.measurableSet]
  have hvol : 0 < volume U := hU.measure_pos volume hne
  have hpos : 0 < ∫⁻ x in U, gaussianPDF 0 1 x ∂volume := by
    rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1)]
    have hsup : Function.support (gaussianPDF 0 1) = Set.univ := support_gaussianPDF one_ne_zero
    rw [hsup, Measure.restrict_apply_univ]
    exact hvol
  exact hpos.ne'

private instance instIsProbStandardGaussian (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (standardGaussian ι) := by
  unfold standardGaussian
  infer_instance

private instance instIsOpenPosStandardGaussian (ι : Type) [Fintype ι] :
    Measure.IsOpenPosMeasure (standardGaussian ι) := by
  unfold standardGaussian
  infer_instance

/-! ### Part 2: Polynomial integration helpers on 6-var `w` and 4-var `x` -/

private abbrev WIdx := Fin 3 × Fin 2
private abbrev XIdx := Fin 2 × Fin 2

private lemma integrable_pi_pow {ι : Type} [Fintype ι] (e : ι → Nat) :
    Integrable (fun s : ι → ℝ => ∏ i : ι, (s i) ^ (e i)) (standardGaussian ι) := by
  unfold standardGaussian
  exact Integrable.fintype_prod (fun i => integrable_pow_gaussian (e i))

private lemma integral_pi_pow {ι : Type} [Fintype ι] (e : ι → Nat) (he : ∀ i, e i ≤ 6) :
    ∫ s : ι → ℝ, (∏ i : ι, (s i) ^ (e i)) ∂standardGaussian ι = ∏ i : ι, gMom (e i) := by
  unfold standardGaussian
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => x ^ (e i))]
  refine Finset.prod_congr rfl fun i _ => integral_pow_gaussian (e i) (he i)

private def xExp (e0 e1 e2 e3 : Nat) : XIdx → Nat
  | (0, 0) => e0
  | (0, 1) => e1
  | (1, 0) => e2
  | (1, 1) => e3

private lemma prod_xExp (e0 e1 e2 e3 : Nat) (x : XIdx → ℝ) :
    (∏ i : XIdx, (x i) ^ (xExp e0 e1 e2 e3 i)) =
      (x (0, 0)) ^ e0 * (x (0, 1)) ^ e1 * (x (1, 0)) ^ e2 * (x (1, 1)) ^ e3 := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, xExp, mul_assoc]

private lemma prod_xExp_gMom (e0 e1 e2 e3 : Nat) :
    (∏ i : XIdx, gMom (xExp e0 e1 e2 e3 i)) =
      gMom e0 * gMom e1 * gMom e2 * gMom e3 := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, xExp, mul_assoc]

private def evalX (ts : List (ℝ × Nat × Nat × Nat × Nat)) (x : XIdx → ℝ) : ℝ :=
  (ts.map fun t => t.1 * ((x (0, 0)) ^ t.2.1 * (x (0, 1)) ^ t.2.2.1 *
      (x (1, 0)) ^ t.2.2.2.1 * (x (1, 1)) ^ t.2.2.2.2)).sum

private def intX (ts : List (ℝ × Nat × Nat × Nat × Nat)) : ℝ :=
  (ts.map fun t => t.1 * (gMom t.2.1 * gMom t.2.2.1 * gMom t.2.2.2.1 * gMom t.2.2.2.2)).sum

private lemma integrable_xTerm (c : ℝ) (e0 e1 e2 e3 : Nat) :
    Integrable (fun x : XIdx → ℝ => c * ((x (0, 0)) ^ e0 * (x (0, 1)) ^ e1 *
        (x (1, 0)) ^ e2 * (x (1, 1)) ^ e3)) (standardGaussian XIdx) := by
  have h := (integrable_pi_pow (xExp e0 e1 e2 e3)).const_mul c
  exact h.congr (ae_of_all _ fun x => congrArg (c * ·) (prod_xExp e0 e1 e2 e3 x))

private lemma integrable_evalX (ts : List (ℝ × Nat × Nat × Nat × Nat)) :
    Integrable (evalX ts) (standardGaussian XIdx) := by
  induction ts with
  | nil =>
    have h0 : evalX [] = fun _ => (0 : ℝ) := by ext x; simp [evalX]
    rw [h0]
    exact integrable_zero _ _ _
  | cons hd tl ih =>
    have heq : evalX (hd :: tl) = fun x =>
        hd.1 * ((x (0, 0)) ^ hd.2.1 * (x (0, 1)) ^ hd.2.2.1 *
          (x (1, 0)) ^ hd.2.2.2.1 * (x (1, 1)) ^ hd.2.2.2.2) + evalX tl x := by
      ext x; simp [evalX]
    rw [heq]
    exact (integrable_xTerm hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2).add ih

private lemma integral_evalX (ts : List (ℝ × Nat × Nat × Nat × Nat))
    (hb : ∀ t ∈ ts, t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6 ∧ t.2.2.2.1 ≤ 6 ∧ t.2.2.2.2 ≤ 6) :
    ∫ x : XIdx → ℝ, evalX ts x ∂standardGaussian XIdx = intX ts := by
  induction ts with
  | nil => simp [evalX, intX]
  | cons hd tl ih =>
    have hhd_b := hb hd (by simp)
    have heq : ∀ x, evalX (hd :: tl) x =
        hd.1 * ((x (0, 0)) ^ hd.2.1 * (x (0, 1)) ^ hd.2.2.1 *
          (x (1, 0)) ^ hd.2.2.2.1 * (x (1, 1)) ^ hd.2.2.2.2) + evalX tl x :=
      fun x => by simp [evalX]
    simp_rw [heq]
    rw [integral_add (integrable_xTerm hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2)
      (integrable_evalX tl), ih (fun t ht => hb t (by simp [ht]))]
    simp only [intX, List.map_cons, List.sum_cons]
    congr 1
    rw [integral_const_mul]
    congr 1
    have hpi := integral_pi_pow (xExp hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2) (by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [xExp] <;> omega)
    simpa only [prod_xExp, prod_xExp_gMom] using hpi

private def wExp (a b c d e f : Nat) : WIdx → Nat
  | (0, 0) => a
  | (0, 1) => b
  | (1, 0) => c
  | (1, 1) => d
  | (2, 0) => e
  | (2, 1) => f

private lemma prod_wExp (a b c d e f : Nat) (w : WIdx → ℝ) :
    (∏ i : WIdx, (w i) ^ (wExp a b c d e f i)) =
      (w (0, 0)) ^ a * (w (0, 1)) ^ b * (w (1, 0)) ^ c *
      (w (1, 1)) ^ d * (w (2, 0)) ^ e * (w (2, 1)) ^ f := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_three, Fin.prod_univ_two, wExp, mul_assoc]

private lemma prod_wExp_gMom (a b c d e f : Nat) :
    (∏ i : WIdx, gMom (wExp a b c d e f i)) =
      gMom a * gMom b * gMom c * gMom d * gMom e * gMom f := by
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_three, Fin.prod_univ_two, wExp, mul_assoc]

private def evalW (ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat)) (w : WIdx → ℝ) : ℝ :=
  (ts.map fun t => t.1 * ((w (0, 0)) ^ t.2.1 * (w (0, 1)) ^ t.2.2.1 *
      (w (1, 0)) ^ t.2.2.2.1 * (w (1, 1)) ^ t.2.2.2.2.1 *
      (w (2, 0)) ^ t.2.2.2.2.2.1 * (w (2, 1)) ^ t.2.2.2.2.2.2)).sum

private def intW (ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat)) : ℝ :=
  (ts.map fun t => t.1 * (gMom t.2.1 * gMom t.2.2.1 * gMom t.2.2.2.1 *
      gMom t.2.2.2.2.1 * gMom t.2.2.2.2.2.1 * gMom t.2.2.2.2.2.2)).sum

private lemma integrable_wTerm (c : ℝ) (a b c1 d e f : Nat) :
    Integrable (fun w : WIdx → ℝ => c * ((w (0, 0)) ^ a * (w (0, 1)) ^ b *
        (w (1, 0)) ^ c1 * (w (1, 1)) ^ d * (w (2, 0)) ^ e * (w (2, 1)) ^ f))
      (standardGaussian WIdx) := by
  have h := (integrable_pi_pow (wExp a b c1 d e f)).const_mul c
  exact h.congr (ae_of_all _ fun w => congrArg (c * ·) (prod_wExp a b c1 d e f w))

private lemma integrable_evalW (ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat)) :
    Integrable (evalW ts) (standardGaussian WIdx) := by
  induction ts with
  | nil =>
    have h0 : evalW [] = fun _ => (0 : ℝ) := by ext w; simp [evalW]
    rw [h0]
    exact integrable_zero _ _ _
  | cons hd tl ih =>
    have heq : evalW (hd :: tl) = fun w =>
        hd.1 * ((w (0, 0)) ^ hd.2.1 * (w (0, 1)) ^ hd.2.2.1 *
          (w (1, 0)) ^ hd.2.2.2.1 * (w (1, 1)) ^ hd.2.2.2.2.1 *
          (w (2, 0)) ^ hd.2.2.2.2.2.1 * (w (2, 1)) ^ hd.2.2.2.2.2.2) + evalW tl w := by
      ext w; simp [evalW]
    rw [heq]
    exact (integrable_wTerm hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 hd.2.2.2.2.2.2).add ih

private lemma integral_evalW (ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat))
    (hb : ∀ t ∈ ts, t.2.1 ≤ 6 ∧ t.2.2.1 ≤ 6 ∧ t.2.2.2.1 ≤ 6 ∧
      t.2.2.2.2.1 ≤ 6 ∧ t.2.2.2.2.2.1 ≤ 6 ∧ t.2.2.2.2.2.2 ≤ 6) :
    ∫ w : WIdx → ℝ, evalW ts w ∂standardGaussian WIdx = intW ts := by
  induction ts with
  | nil => simp [evalW, intW]
  | cons hd tl ih =>
    have hhd_b := hb hd (by simp)
    have heq : ∀ w, evalW (hd :: tl) w =
        hd.1 * ((w (0, 0)) ^ hd.2.1 * (w (0, 1)) ^ hd.2.2.1 *
          (w (1, 0)) ^ hd.2.2.2.1 * (w (1, 1)) ^ hd.2.2.2.2.1 *
          (w (2, 0)) ^ hd.2.2.2.2.2.1 * (w (2, 1)) ^ hd.2.2.2.2.2.2) + evalW tl w :=
      fun w => by simp [evalW]
    simp_rw [heq]
    rw [integral_add (integrable_wTerm hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 hd.2.2.2.2.2.2) (integrable_evalW tl), ih (fun t ht => hb t (by simp [ht]))]
    simp only [intW, List.map_cons, List.sum_cons]
    congr 1
    rw [integral_const_mul]
    congr 1
    have hpi := integral_pi_pow
      (wExp hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2) (by
        rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [wExp] <;> omega)
    simpa only [prod_wExp, prod_wExp_gMom] using hpi

/-! ### Part 3: Inner `w` Gaussian moments for `(d = 2, n = 1, γ = 1/2)` -/

private def y0Val (w : WIdx → ℝ) (x : XIdx → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * w (0, 0) + w (1, 0)) * x (0, 0) +
  ((1 / 2 : ℝ) * w (0, 1) + w (1, 1)) * x (0, 1)

private def y1Val (w : WIdx → ℝ) (x : XIdx → ℝ) : ℝ :=
  ((1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)) * x (1, 0) +
  ((1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)) * x (1, 1)

private lemma standardGaussian_map_neg {ι : Type} [Fintype ι] :
    (standardGaussian ι).map (fun w : ι → ℝ => -w) = standardGaussian ι := by
  unfold standardGaussian
  have h : (fun w : ι → ℝ => -w) = fun w i => -(w i) := rfl
  rw [h, Measure.pi_map_pi (fun _ => by fun_prop)]
  congr 1
  funext i
  simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))

private lemma integral_odd_w {f : (WIdx → ℝ) → ℝ} (hf : Measurable f)
    (hodd : ∀ w, f (-w) = -f w) :
    ∫ w : WIdx → ℝ, f w ∂standardGaussian WIdx = 0 := by
  have h1 : ∫ w : WIdx → ℝ, f w ∂standardGaussian WIdx =
      ∫ w : WIdx → ℝ, f (-w) ∂standardGaussian WIdx := by
    conv_lhs => rw [← standardGaussian_map_neg]
    exact integral_map (by fun_prop) hf.aestronglyMeasurable
  have h2 : ∫ w : WIdx → ℝ, f (-w) ∂standardGaussian WIdx =
      -(∫ w : WIdx → ℝ, f w ∂standardGaussian WIdx) := by
    rw [← integral_neg]
    congr 1; ext w; exact hodd w
  linarith

private lemma integral_y0_sq (x : XIdx → ℝ) :
    ∫ w : WIdx → ℝ, (y0Val w x) ^ 2 ∂standardGaussian WIdx =
      (5 / 4 : ℝ) * ((x (0, 0)) ^ 2 + (x (0, 1)) ^ 2) := by
  let a := (1 / 2 : ℝ) * x (0, 0)
  let b := (1 / 2 : ℝ) * x (0, 1)
  let c := x (0, 0)
  let d := x (0, 1)
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (a^2, 2,0,0,0,0,0), (b^2, 0,2,0,0,0,0), (c^2, 0,0,2,0,0,0), (d^2, 0,0,0,2,0,0),
    (2*a*b, 1,1,0,0,0,0), (2*a*c, 1,0,1,0,0,0), (2*a*d, 1,0,0,1,0,0),
    (2*b*c, 0,1,1,0,0,0), (2*b*d, 0,1,0,1,0,0), (2*c*d, 0,0,1,1,0,0)
  ]
  have heq : (fun w : WIdx → ℝ => (y0Val w x) ^ 2) = evalW ts := by
    ext w; simp [y0Val, evalW, ts, a, b, c, d]; ring
  rw [heq, integral_evalW ts (by simp [ts])]
  simp [intW, ts, gMom, a, b, c, d]; ring

private lemma integral_y0_pow4 (x : XIdx → ℝ) :
    ∫ w : WIdx → ℝ, (y0Val w x) ^ 4 ∂standardGaussian WIdx =
      (75 / 16 : ℝ) * ((x (0, 0)) ^ 2 + (x (0, 1)) ^ 2) ^ 2 := by
  let a := (1 / 2 : ℝ) * x (0, 0)
  let b := (1 / 2 : ℝ) * x (0, 1)
  let c := x (0, 0)
  let d := x (0, 1)
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (a^4, 4,0,0,0,0,0), (b^4, 0,4,0,0,0,0), (c^4, 0,0,4,0,0,0), (d^4, 0,0,0,4,0,0),
    (6*a^2*b^2, 2,2,0,0,0,0), (6*a^2*c^2, 2,0,2,0,0,0), (6*a^2*d^2, 2,0,0,2,0,0),
    (6*b^2*c^2, 0,2,2,0,0,0), (6*b^2*d^2, 0,2,0,2,0,0), (6*c^2*d^2, 0,0,2,2,0,0),
    (4*a^3*b, 3,1,0,0,0,0), (4*a^3*c, 3,0,1,0,0,0), (4*a^3*d, 3,0,0,1,0,0),
    (4*b^3*a, 1,3,0,0,0,0), (4*b^3*c, 0,3,1,0,0,0), (4*b^3*d, 0,3,0,1,0,0),
    (4*c^3*a, 1,0,3,0,0,0), (4*c^3*b, 0,1,3,0,0,0), (4*c^3*d, 0,0,3,1,0,0),
    (4*d^3*a, 1,0,0,3,0,0), (4*d^3*b, 0,1,0,3,0,0), (4*d^3*c, 0,0,1,3,0,0),
    (12*a^2*b*c, 2,1,1,0,0,0), (12*a^2*b*d, 2,1,0,1,0,0), (12*a^2*c*d, 2,0,1,1,0,0),
    (12*b^2*a*c, 1,2,1,0,0,0), (12*b^2*a*d, 1,2,0,1,0,0), (12*b^2*c*d, 0,2,1,1,0,0),
    (12*c^2*a*b, 1,1,2,0,0,0), (12*c^2*a*d, 1,0,2,1,0,0), (12*c^2*b*d, 0,1,2,1,0,0),
    (12*d^2*a*b, 1,1,0,2,0,0), (12*d^2*a*c, 1,0,1,2,0,0), (12*d^2*b*c, 0,1,1,2,0,0),
    (24*a*b*c*d, 1,1,1,1,0,0)
  ]
  have heq : (fun w : WIdx → ℝ => (y0Val w x) ^ 4) = evalW ts := by
    ext w; simp [y0Val, evalW, ts, a, b, c, d]; ring
  rw [heq, integral_evalW ts (by simp [ts])]
  simp [intW, ts, gMom, a, b, c, d]; ring

private lemma integral_y0_y1 (x : XIdx → ℝ) :
    ∫ w : WIdx → ℝ, y0Val w x * y1Val w x ∂standardGaussian WIdx =
      (5 / 8 : ℝ) * (x (0, 0) * x (1, 0) + x (0, 1) * x (1, 1)) := by
  let a0 := (1 / 2 : ℝ) * x (0, 0); let b0 := (1 / 2 : ℝ) * x (0, 1)
  let c0 := x (0, 0); let d0 := x (0, 1)
  let a1 := (1 / 4 : ℝ) * x (1, 0); let b1 := (1 / 4 : ℝ) * x (1, 1)
  let c1 := (1 / 2 : ℝ) * x (1, 0); let d1 := (1 / 2 : ℝ) * x (1, 1)
  let e1 := x (1, 0); let f1 := x (1, 1)
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (a0*a1, 2,0,0,0,0,0), (b0*b1, 0,2,0,0,0,0), (c0*c1, 0,0,2,0,0,0), (d0*d1, 0,0,0,2,0,0),
    (a0*b1 + b0*a1, 1,1,0,0,0,0), (a0*c1 + c0*a1, 1,0,1,0,0,0), (a0*d1 + d0*a1, 1,0,0,1,0,0),
    (a0*e1, 1,0,0,0,1,0), (a0*f1, 1,0,0,0,0,1),
    (b0*c1 + c0*b1, 0,1,1,0,0,0), (b0*d1 + d0*b1, 0,1,0,1,0,0),
    (b0*e1, 0,1,0,0,1,0), (b0*f1, 0,1,0,0,0,1),
    (c0*d1 + d0*c1, 0,0,1,1,0,0), (c0*e1, 0,0,1,0,1,0), (c0*f1, 0,0,1,0,0,1),
    (d0*e1, 0,0,0,1,1,0), (d0*f1, 0,0,0,1,0,1)
  ]
  have heq : (fun w : WIdx → ℝ => y0Val w x * y1Val w x) = evalW ts := by
    ext w; simp [y0Val, y1Val, evalW, ts, a0, b0, c0, d0, a1, b1, c1, d1, e1, f1]; ring
  rw [heq, integral_evalW ts (by simp [ts])]
  simp [intW, ts, gMom, a0, b0, c0, d0, a1, b1, c1, d1, e1, f1]; ring

private lemma integral_y1_sq (x : XIdx → ℝ) :
    ∫ w : WIdx → ℝ, (y1Val w x) ^ 2 ∂standardGaussian WIdx =
      (21 / 16 : ℝ) * ((x (1, 0)) ^ 2 + (x (1, 1)) ^ 2) := by
  let a1 := (1 / 4 : ℝ) * x (1, 0); let b1 := (1 / 4 : ℝ) * x (1, 1)
  let c1 := (1 / 2 : ℝ) * x (1, 0); let d1 := (1 / 2 : ℝ) * x (1, 1)
  let e1 := x (1, 0); let f1 := x (1, 1)
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (a1^2, 2,0,0,0,0,0), (b1^2, 0,2,0,0,0,0), (c1^2, 0,0,2,0,0,0),
    (d1^2, 0,0,0,2,0,0), (e1^2, 0,0,0,0,2,0), (f1^2, 0,0,0,0,0,2),
    (2*a1*b1, 1,1,0,0,0,0), (2*a1*c1, 1,0,1,0,0,0), (2*a1*d1, 1,0,0,1,0,0),
    (2*a1*e1, 1,0,0,0,1,0), (2*a1*f1, 1,0,0,0,0,1),
    (2*b1*c1, 0,1,1,0,0,0), (2*b1*d1, 0,1,0,1,0,0), (2*b1*e1, 0,1,0,0,1,0), (2*b1*f1, 0,1,0,0,0,1),
    (2*c1*d1, 0,0,1,1,0,0), (2*c1*e1, 0,0,1,0,1,0), (2*c1*f1, 0,0,1,0,0,1),
    (2*d1*e1, 0,0,0,1,1,0), (2*d1*f1, 0,0,0,1,0,1), (2*e1*f1, 0,0,0,0,1,1)
  ]
  have heq : (fun w : WIdx → ℝ => (y1Val w x) ^ 2) = evalW ts := by
    ext w; simp [y1Val, evalW, ts, a1, b1, c1, d1, e1, f1]; ring
  rw [heq, integral_evalW ts (by simp [ts])]
  simp [intW, ts, gMom, a1, b1, c1, d1, e1, f1]; ring

private lemma integrable_y0_pow (x : XIdx → ℝ) (k : Nat) (hk : k ≤ 4) :
    Integrable (fun w : WIdx → ℝ => (y0Val w x) ^ k) (standardGaussian WIdx) := by
  have h4 : Integrable (fun w : WIdx → ℝ => (y0Val w x) ^ 4) (standardGaussian WIdx) := by
    let a := (1 / 2 : ℝ) * x (0, 0); let b := (1 / 2 : ℝ) * x (0, 1)
    let c := x (0, 0); let d := x (0, 1)
    let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
      (a^4, 4,0,0,0,0,0), (b^4, 0,4,0,0,0,0), (c^4, 0,0,4,0,0,0), (d^4, 0,0,0,4,0,0),
      (6*a^2*b^2, 2,2,0,0,0,0), (6*a^2*c^2, 2,0,2,0,0,0), (6*a^2*d^2, 2,0,0,2,0,0),
      (6*b^2*c^2, 0,2,2,0,0,0), (6*b^2*d^2, 0,2,0,2,0,0), (6*c^2*d^2, 0,0,2,2,0,0),
      (4*a^3*b, 3,1,0,0,0,0), (4*a^3*c, 3,0,1,0,0,0), (4*a^3*d, 3,0,0,1,0,0),
      (4*b^3*a, 1,3,0,0,0,0), (4*b^3*c, 0,3,1,0,0,0), (4*b^3*d, 0,3,0,1,0,0),
      (4*c^3*a, 1,0,3,0,0,0), (4*c^3*b, 0,1,3,0,0,0), (4*c^3*d, 0,0,3,1,0,0),
      (4*d^3*a, 1,0,0,3,0,0), (4*d^3*b, 0,1,0,3,0,0), (4*d^3*c, 0,0,1,3,0,0),
      (12*a^2*b*c, 2,1,1,0,0,0), (12*a^2*b*d, 2,1,0,1,0,0), (12*a^2*c*d, 2,0,1,1,0,0),
      (12*b^2*a*c, 1,2,1,0,0,0), (12*b^2*a*d, 1,2,0,1,0,0), (12*b^2*c*d, 0,2,1,1,0,0),
      (12*c^2*a*b, 1,1,2,0,0,0), (12*c^2*a*d, 1,0,2,1,0,0), (12*c^2*b*d, 0,1,2,1,0,0),
      (12*d^2*a*b, 1,1,0,2,0,0), (12*d^2*a*c, 1,0,1,2,0,0), (12*d^2*b*c, 0,1,1,2,0,0),
      (24*a*b*c*d, 1,1,1,1,0,0)
    ]
    exact (integrable_evalW ts).congr (ae_of_all _ fun w => by
      simp [y0Val, evalW, ts, a, b, c, d]; ring)
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by unfold y0Val; fun_prop)
    (ae_of_all _ fun w => ?_)
  dsimp only [Pi.add_apply]
  have hnonneg : 0 ≤ (y0Val w x) ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_pow]
  by_cases hab : |y0Val w x| ≤ 1
  · have hp : |y0Val w x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hab
    linarith
  · push Not at hab
    have hp : |y0Val w x| ^ k ≤ |y0Val w x| ^ 4 := pow_le_pow_right₀ hab.le hk
    have hsq4 : |y0Val w x| ^ 4 = (y0Val w x) ^ 4 := by
      rw [show (4 : Nat) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    linarith

private lemma integrable_y1_sq_w (x : XIdx → ℝ) :
    Integrable (fun w : WIdx → ℝ => (y1Val w x) ^ 2) (standardGaussian WIdx) := by
  let a1 := (1 / 4 : ℝ) * x (1, 0); let b1 := (1 / 4 : ℝ) * x (1, 1)
  let c1 := (1 / 2 : ℝ) * x (1, 0); let d1 := (1 / 2 : ℝ) * x (1, 1)
  let e1 := x (1, 0); let f1 := x (1, 1)
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (a1^2, 2,0,0,0,0,0), (b1^2, 0,2,0,0,0,0), (c1^2, 0,0,2,0,0,0),
    (d1^2, 0,0,0,2,0,0), (e1^2, 0,0,0,0,2,0), (f1^2, 0,0,0,0,0,2),
    (2*a1*b1, 1,1,0,0,0,0), (2*a1*c1, 1,0,1,0,0,0), (2*a1*d1, 1,0,0,1,0,0),
    (2*a1*e1, 1,0,0,0,1,0), (2*a1*f1, 1,0,0,0,0,1),
    (2*b1*c1, 0,1,1,0,0,0), (2*b1*d1, 0,1,0,1,0,0), (2*b1*e1, 0,1,0,0,1,0), (2*b1*f1, 0,1,0,0,0,1),
    (2*c1*d1, 0,0,1,1,0,0), (2*c1*e1, 0,0,1,0,1,0), (2*c1*f1, 0,0,1,0,0,1),
    (2*d1*e1, 0,0,0,1,1,0), (2*d1*f1, 0,0,0,1,0,1), (2*e1*f1, 0,0,0,0,1,1)
  ]
  exact (integrable_evalW ts).congr (ae_of_all _ fun w => by
    simp [y1Val, evalW, ts, a1, b1, c1, d1, e1, f1]; ring)

private lemma integrable_y0_pow_mul_y1 (x : XIdx → ℝ) (k : Nat) (hk : k ≤ 2) :
    Integrable (fun w : WIdx → ℝ => (y0Val w x) ^ k * y1Val w x) (standardGaussian WIdx) := by
  have hy0 := integrable_y0_pow x (2 * k) (by omega)
  have hy1 := integrable_y1_sq_w x
  refine (hy0.add hy1).mono' (by unfold y0Val y1Val; fun_prop) (ae_of_all _ fun w => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |(y0Val w x) ^ k| * |y1Val w x| ≤ ((y0Val w x) ^ k) ^ 2 + (y1Val w x) ^ 2 := by
    nlinarith [sq_nonneg (|(y0Val w x) ^ k| - |y1Val w x|), sq_abs ((y0Val w x) ^ k), sq_abs (y1Val w x)]
  have h2 : ((y0Val w x) ^ k) ^ 2 = (y0Val w x) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  linarith

private lemma inner_w_integral (A0 A1 A2 : ℝ) (x : XIdx → ℝ) :
    ∫ w : WIdx → ℝ, (A0 + A1 * y0Val w x + A2 * (y0Val w x) ^ 2 - y1Val w x) ^ 2
      ∂standardGaussian WIdx =
    A0 ^ 2 + (5 / 2 : ℝ) * ((x (0, 0)) ^ 2 + (x (0, 1)) ^ 2) * A0 * A2 +
      (75 / 16 : ℝ) * ((x (0, 0)) ^ 2 + (x (0, 1)) ^ 2) ^ 2 * A2 ^ 2 +
      (5 / 4 : ℝ) * ((x (0, 0)) ^ 2 + (x (0, 1)) ^ 2) * A1 ^ 2 -
      (5 / 4 : ℝ) * (x (0, 0) * x (1, 0) + x (0, 1) * x (1, 1)) * A1 +
      (21 / 16 : ℝ) * ((x (1, 0)) ^ 2 + (x (1, 1)) ^ 2) := by
  have hexp : ∀ w : WIdx → ℝ,
      (A0 + A1 * y0Val w x + A2 * (y0Val w x) ^ 2 - y1Val w x) ^ 2 =
      (((((((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
        (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
        (2 * A1 * A2) * (y0Val w x) ^ 3) +
        (A2 ^ 2) * (y0Val w x) ^ 4) +
        (-2 * A0) * y1Val w x) +
        (-2 * A1) * (y0Val w x * y1Val w x)) +
        (-2 * A2) * ((y0Val w x) ^ 2 * y1Val w x)) +
        (y1Val w x) ^ 2 := fun w => by ring
  simp_rw [hexp]
  have i0 : Integrable (fun _ : WIdx → ℝ => A0 ^ 2) (standardGaussian WIdx) := integrable_const _
  have i1 : Integrable (fun w => (2 * A0 * A1) * y0Val w x) (standardGaussian WIdx) :=
    ((integrable_y0_pow x 1 (by omega)).congr (ae_of_all _ fun w => by simp)).const_mul _
  have i2 : Integrable (fun w => (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) (standardGaussian WIdx) :=
    (integrable_y0_pow x 2 (by omega)).const_mul _
  have i3 : Integrable (fun w => (2 * A1 * A2) * (y0Val w x) ^ 3) (standardGaussian WIdx) :=
    (integrable_y0_pow x 3 (by omega)).const_mul _
  have i4 : Integrable (fun w => (A2 ^ 2) * (y0Val w x) ^ 4) (standardGaussian WIdx) :=
    (integrable_y0_pow x 4 (by omega)).const_mul _
  have i5 : Integrable (fun w => (-2 * A0) * y1Val w x) (standardGaussian WIdx) :=
    ((integrable_y0_pow_mul_y1 x 0 (by omega)).congr (ae_of_all _ fun w => by simp)).const_mul _
  have i6 : Integrable (fun w => (-2 * A1) * (y0Val w x * y1Val w x)) (standardGaussian WIdx) :=
    ((integrable_y0_pow_mul_y1 x 1 (by omega)).congr (ae_of_all _ fun w => by simp)).const_mul _
  have i7 : Integrable (fun w => (-2 * A2) * ((y0Val w x) ^ 2 * y1Val w x)) (standardGaussian WIdx) :=
    (integrable_y0_pow_mul_y1 x 2 (by omega)).const_mul _
  have i8 : Integrable (fun w => (y1Val w x) ^ 2) (standardGaussian WIdx) := integrable_y1_sq_w x
  have s1 : Integrable (fun w => A0 ^ 2 + (2 * A0 * A1) * y0Val w x) (standardGaussian WIdx) := i0.add i1
  have s2 : Integrable (fun w => (A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) (standardGaussian WIdx) := s1.add i2
  have s3 : Integrable (fun w => ((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
      (2 * A1 * A2) * (y0Val w x) ^ 3) (standardGaussian WIdx) := s2.add i3
  have s4 : Integrable (fun w => (((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
      (2 * A1 * A2) * (y0Val w x) ^ 3) +
      (A2 ^ 2) * (y0Val w x) ^ 4) (standardGaussian WIdx) := s3.add i4
  have s5 : Integrable (fun w => ((((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
      (2 * A1 * A2) * (y0Val w x) ^ 3) +
      (A2 ^ 2) * (y0Val w x) ^ 4) +
      (-2 * A0) * y1Val w x) (standardGaussian WIdx) := s4.add i5
  have s6 : Integrable (fun w => (((((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
      (2 * A1 * A2) * (y0Val w x) ^ 3) +
      (A2 ^ 2) * (y0Val w x) ^ 4) +
      (-2 * A0) * y1Val w x) +
      (-2 * A1) * (y0Val w x * y1Val w x)) (standardGaussian WIdx) := s5.add i6
  have s7 : Integrable (fun w => ((((((A0 ^ 2 + (2 * A0 * A1) * y0Val w x) +
      (A1 ^ 2 + 2 * A0 * A2) * (y0Val w x) ^ 2) +
      (2 * A1 * A2) * (y0Val w x) ^ 3) +
      (A2 ^ 2) * (y0Val w x) ^ 4) +
      (-2 * A0) * y1Val w x) +
      (-2 * A1) * (y0Val w x * y1Val w x)) +
      (-2 * A2) * ((y0Val w x) ^ 2 * y1Val w x)) (standardGaussian WIdx) := s6.add i7
  rw [integral_add s7 i8, integral_add s6 i7, integral_add s5 i6, integral_add s4 i5,
      integral_add s3 i4, integral_add s2 i3, integral_add s1 i2, integral_add i0 i1]
  simp_rw [integral_const_mul]
  have hy0_1 : ∫ w : WIdx → ℝ, y0Val w x ∂standardGaussian WIdx = 0 :=
    integral_odd_w (by unfold y0Val; fun_prop) (fun w => by simp [y0Val]; ring)
  have hy0_3 : ∫ w : WIdx → ℝ, (y0Val w x) ^ 3 ∂standardGaussian WIdx = 0 :=
    integral_odd_w (by unfold y0Val; fun_prop) (fun w => by simp [y0Val]; ring)
  have hy1_1 : ∫ w : WIdx → ℝ, y1Val w x ∂standardGaussian WIdx = 0 :=
    integral_odd_w (by unfold y1Val; fun_prop) (fun w => by simp [y1Val]; ring)
  have hy02_y1 : ∫ w : WIdx → ℝ, (y0Val w x) ^ 2 * y1Val w x ∂standardGaussian WIdx = 0 :=
    integral_odd_w (by unfold y0Val y1Val; fun_prop) (fun w => by simp [y0Val, y1Val]; ring)
  rw [hy0_1, hy0_3, hy1_1, hy02_y1, integral_y0_sq, integral_y0_pow4, integral_y0_y1, integral_y1_sq]
  simp
  ring

/-! ### Part 4: Exact closed-form polynomial `lossPoly` and proof `populationLoss = (1/2) * lossPoly` -/

private def vx0 (θ : Parameters 2) : ℝ := θ (.inl 0)
private def vx1 (θ : Parameters 2) : ℝ := θ (.inl 1)
private def vy  (θ : Parameters 2) : ℝ := θ (.inl 2)
private def M00 (θ : Parameters 2) : ℝ := θ (.inr (0, 0))
private def M01 (θ : Parameters 2) : ℝ := θ (.inr (0, 1))
private def M10 (θ : Parameters 2) : ℝ := θ (.inr (1, 0))
private def M11 (θ : Parameters 2) : ℝ := θ (.inr (1, 1))
private def my0 (θ : Parameters 2) : ℝ := θ (.inr (2, 0))
private def my1 (θ : Parameters 2) : ℝ := θ (.inr (2, 1))

private def lossOdd (θ : Parameters 2) : ℝ :=
  (79 / 64 : ℝ) + (5 / 2 : ℝ) * (
    (vy θ * M00 θ + vx0 θ * my0 θ - 1 / 8) ^ 2 +
    (vy θ * M01 θ + vx0 θ * my1 θ) ^ 2 +
    (vy θ * M10 θ + vx1 θ * my0 θ) ^ 2 +
    (vy θ * M11 θ + vx1 θ * my1 θ - 1 / 8) ^ 2)

private def lossEven (θ : Parameters 2) : ℝ :=
  let a := vx0 θ; let b := vx1 θ; let p0 := vy θ * my0 θ; let p1 := vy θ * my1 θ
  let m00 := M00 θ; let m01 := M01 θ; let m10 := M10 θ; let m11 := M11 θ
  (75 / 4) * p1 ^ 2 + (75 / 4) * p0 ^ 2 +
  (25 / 2) * b * m11 * p1 + (15 / 2) * b * m10 * p0 +
  (5 / 2) * b * m01 * p0 + (5 / 2) * b * m00 * p1 +
  12 * b ^ 2 * m11 ^ 2 + 4 * b ^ 2 * m10 ^ 2 + 4 * b ^ 2 * m01 * m10 +
  2 * b ^ 2 * m01 ^ 2 + 4 * b ^ 2 * m00 * m11 + 2 * b ^ 2 * m00 ^ 2 +
  (5 / 2) * a * m11 * p0 + (5 / 2) * a * m10 * p1 +
  (15 / 2) * a * m01 * p1 + (25 / 2) * a * m00 * p0 +
  8 * a * b * m10 * m11 + 12 * a * b * m01 * m11 +
  12 * a * b * m00 * m10 + 8 * a * b * m00 * m01 +
  2 * a ^ 2 * m11 ^ 2 + 2 * a ^ 2 * m10 ^ 2 + 4 * a ^ 2 * m01 * m10 +
  4 * a ^ 2 * m01 ^ 2 + 4 * a ^ 2 * m00 * m11 + 12 * a ^ 2 * m00 ^ 2

private def lossPoly (θ : Parameters 2) : ℝ := lossOdd θ + lossEven θ

private def outerEvenTerms (vx0 vx1 M00 M01 M10 M11 p0 p1 : ℝ) :
    List (ℝ × Nat × Nat × Nat × Nat) :=
[
  ((1 : ℝ) * vx1 ^ 2 * M11 ^ 2, 0, 0, 0, 6),
  ((2 : ℝ) * vx1 ^ 2 * M10 * M11 + (2 : ℝ) * vx1 ^ 2 * M01 * M11 + (2 : ℝ) * vx0 * vx1 * M11 ^ 2, 0, 0, 1, 5),
  ((1 : ℝ) * vx1 ^ 2 * M10 ^ 2 + (2 : ℝ) * vx1 ^ 2 * M01 * M10 + (1 : ℝ) * vx1 ^ 2 * M01 ^ 2 + (2 : ℝ) * vx1 ^ 2 * M00 * M11 + (4 : ℝ) * vx0 * vx1 * M10 * M11 + (4 : ℝ) * vx0 * vx1 * M01 * M11 + (1 : ℝ) * vx0 ^ 2 * M11 ^ 2, 0, 0, 2, 4),
  ((2 : ℝ) * vx1 ^ 2 * M00 * M10 + (2 : ℝ) * vx1 ^ 2 * M00 * M01 + (2 : ℝ) * vx0 * vx1 * M10 ^ 2 + (4 : ℝ) * vx0 * vx1 * M01 * M10 + (2 : ℝ) * vx0 * vx1 * M01 ^ 2 + (4 : ℝ) * vx0 * vx1 * M00 * M11 + (2 : ℝ) * vx0 ^ 2 * M10 * M11 + (2 : ℝ) * vx0 ^ 2 * M01 * M11, 0, 0, 3, 3),
  ((1 : ℝ) * vx1 ^ 2 * M00 ^ 2 + (4 : ℝ) * vx0 * vx1 * M00 * M10 + (4 : ℝ) * vx0 * vx1 * M00 * M01 + (1 : ℝ) * vx0 ^ 2 * M10 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M01 * M10 + (1 : ℝ) * vx0 ^ 2 * M01 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M11, 0, 0, 4, 2),
  ((2 : ℝ) * vx0 * vx1 * M00 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M10 + (2 : ℝ) * vx0 ^ 2 * M00 * M01, 0, 0, 5, 1),
  ((1 : ℝ) * vx0 ^ 2 * M00 ^ 2, 0, 0, 6, 0),
  ((5 / 2 : ℝ) * vx1 * M11 * p1 + (2 : ℝ) * vx1 ^ 2 * M11 ^ 2, 0, 2, 0, 4),
  ((5 / 2 : ℝ) * vx1 * M11 * p0 + (5 / 2 : ℝ) * vx1 * M10 * p1 + (5 / 2 : ℝ) * vx1 * M01 * p1 + (4 : ℝ) * vx1 ^ 2 * M10 * M11 + (2 : ℝ) * vx1 ^ 2 * M01 * M11 + (5 / 2 : ℝ) * vx0 * M11 * p1 + (2 : ℝ) * vx0 * vx1 * M11 ^ 2, 0, 2, 1, 3),
  ((5 / 2 : ℝ) * vx1 * M10 * p0 + (5 / 2 : ℝ) * vx1 * M01 * p0 + (5 / 2 : ℝ) * vx1 * M00 * p1 + (2 : ℝ) * vx1 ^ 2 * M10 ^ 2 + (2 : ℝ) * vx1 ^ 2 * M01 * M10 + (2 : ℝ) * vx1 ^ 2 * M00 * M11 + (5 / 2 : ℝ) * vx0 * M11 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p1 + (5 / 2 : ℝ) * vx0 * M01 * p1 + (4 : ℝ) * vx0 * vx1 * M10 * M11 + (2 : ℝ) * vx0 * vx1 * M01 * M11, 0, 2, 2, 2),
  ((5 / 2 : ℝ) * vx1 * M00 * p0 + (2 : ℝ) * vx1 ^ 2 * M00 * M10 + (5 / 2 : ℝ) * vx0 * M10 * p0 + (5 / 2 : ℝ) * vx0 * M01 * p0 + (5 / 2 : ℝ) * vx0 * M00 * p1 + (2 : ℝ) * vx0 * vx1 * M10 ^ 2 + (2 : ℝ) * vx0 * vx1 * M01 * M10 + (2 : ℝ) * vx0 * vx1 * M00 * M11, 0, 2, 3, 1),
  ((5 / 2 : ℝ) * vx0 * M00 * p0 + (2 : ℝ) * vx0 * vx1 * M00 * M10, 0, 2, 4, 0),
  ((75 / 16 : ℝ) * p1 ^ 2 + (5 / 2 : ℝ) * vx1 * M11 * p1 + (1 : ℝ) * vx1 ^ 2 * M11 ^ 2, 0, 4, 0, 2),
  ((75 / 8 : ℝ) * p0 * p1 + (5 / 2 : ℝ) * vx1 * M11 * p0 + (5 / 2 : ℝ) * vx1 * M10 * p1 + (2 : ℝ) * vx1 ^ 2 * M10 * M11, 0, 4, 1, 1),
  ((75 / 16 : ℝ) * p0 ^ 2 + (5 / 2 : ℝ) * vx1 * M10 * p0 + (1 : ℝ) * vx1 ^ 2 * M10 ^ 2, 0, 4, 2, 0),
  ((2 : ℝ) * vx1 ^ 2 * M01 * M11 + (2 : ℝ) * vx0 * vx1 * M11 ^ 2, 1, 1, 0, 4),
  ((2 : ℝ) * vx1 ^ 2 * M01 * M10 + (2 : ℝ) * vx1 ^ 2 * M01 ^ 2 + (2 : ℝ) * vx1 ^ 2 * M00 * M11 + (4 : ℝ) * vx0 * vx1 * M10 * M11 + (4 : ℝ) * vx0 * vx1 * M01 * M11 + (2 : ℝ) * vx0 ^ 2 * M11 ^ 2, 1, 1, 1, 3),
  ((2 : ℝ) * vx1 ^ 2 * M00 * M10 + (4 : ℝ) * vx1 ^ 2 * M00 * M01 + (2 : ℝ) * vx0 * vx1 * M10 ^ 2 + (4 : ℝ) * vx0 * vx1 * M01 * M10 + (2 : ℝ) * vx0 * vx1 * M01 ^ 2 + (4 : ℝ) * vx0 * vx1 * M00 * M11 + (4 : ℝ) * vx0 ^ 2 * M10 * M11 + (2 : ℝ) * vx0 ^ 2 * M01 * M11, 1, 1, 2, 2),
  ((2 : ℝ) * vx1 ^ 2 * M00 ^ 2 + (4 : ℝ) * vx0 * vx1 * M00 * M10 + (4 : ℝ) * vx0 * vx1 * M00 * M01 + (2 : ℝ) * vx0 ^ 2 * M10 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M01 * M10 + (2 : ℝ) * vx0 ^ 2 * M00 * M11, 1, 1, 3, 1),
  ((2 : ℝ) * vx0 * vx1 * M00 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M10, 1, 1, 4, 0),
  ((5 / 2 : ℝ) * vx1 * M01 * p1 + (2 : ℝ) * vx1 ^ 2 * M01 * M11 + (5 / 2 : ℝ) * vx0 * M11 * p1 + (2 : ℝ) * vx0 * vx1 * M11 ^ 2, 1, 3, 0, 2),
  ((5 / 2 : ℝ) * vx1 * M01 * p0 + (5 / 2 : ℝ) * vx1 * M00 * p1 + (2 : ℝ) * vx1 ^ 2 * M01 * M10 + (2 : ℝ) * vx1 ^ 2 * M00 * M11 + (5 / 2 : ℝ) * vx0 * M11 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p1 + (4 : ℝ) * vx0 * vx1 * M10 * M11, 1, 3, 1, 1),
  ((5 / 2 : ℝ) * vx1 * M00 * p0 + (2 : ℝ) * vx1 ^ 2 * M00 * M10 + (5 / 2 : ℝ) * vx0 * M10 * p0 + (2 : ℝ) * vx0 * vx1 * M10 ^ 2, 1, 3, 2, 0),
  ((5 / 2 : ℝ) * vx1 * M11 * p1 + (2 : ℝ) * vx0 * vx1 * M01 * M11, 2, 0, 0, 4),
  ((5 / 2 : ℝ) * vx1 * M11 * p0 + (5 / 2 : ℝ) * vx1 * M10 * p1 + (5 / 2 : ℝ) * vx1 * M01 * p1 + (5 / 2 : ℝ) * vx0 * M11 * p1 + (2 : ℝ) * vx0 * vx1 * M01 * M10 + (2 : ℝ) * vx0 * vx1 * M01 ^ 2 + (2 : ℝ) * vx0 * vx1 * M00 * M11 + (2 : ℝ) * vx0 ^ 2 * M01 * M11, 2, 0, 1, 3),
  ((5 / 2 : ℝ) * vx1 * M10 * p0 + (5 / 2 : ℝ) * vx1 * M01 * p0 + (5 / 2 : ℝ) * vx1 * M00 * p1 + (5 / 2 : ℝ) * vx0 * M11 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p1 + (5 / 2 : ℝ) * vx0 * M01 * p1 + (2 : ℝ) * vx0 * vx1 * M00 * M10 + (4 : ℝ) * vx0 * vx1 * M00 * M01 + (2 : ℝ) * vx0 ^ 2 * M01 * M10 + (2 : ℝ) * vx0 ^ 2 * M01 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M11, 2, 0, 2, 2),
  ((5 / 2 : ℝ) * vx1 * M00 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p0 + (5 / 2 : ℝ) * vx0 * M01 * p0 + (5 / 2 : ℝ) * vx0 * M00 * p1 + (2 : ℝ) * vx0 * vx1 * M00 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M10 + (4 : ℝ) * vx0 ^ 2 * M00 * M01, 2, 0, 3, 1),
  ((5 / 2 : ℝ) * vx0 * M00 * p0 + (2 : ℝ) * vx0 ^ 2 * M00 ^ 2, 2, 0, 4, 0),
  ((75 / 8 : ℝ) * p1 ^ 2 + (5 / 2 : ℝ) * vx1 * M11 * p1 + (1 : ℝ) * vx1 ^ 2 * M01 ^ 2 + (5 / 2 : ℝ) * vx0 * M01 * p1 + (4 : ℝ) * vx0 * vx1 * M01 * M11 + (1 : ℝ) * vx0 ^ 2 * M11 ^ 2, 2, 2, 0, 2),
  ((75 / 4 : ℝ) * p0 * p1 + (5 / 2 : ℝ) * vx1 * M11 * p0 + (5 / 2 : ℝ) * vx1 * M10 * p1 + (2 : ℝ) * vx1 ^ 2 * M00 * M01 + (5 / 2 : ℝ) * vx0 * M01 * p0 + (5 / 2 : ℝ) * vx0 * M00 * p1 + (4 : ℝ) * vx0 * vx1 * M01 * M10 + (4 : ℝ) * vx0 * vx1 * M00 * M11 + (2 : ℝ) * vx0 ^ 2 * M10 * M11, 2, 2, 1, 1),
  ((75 / 8 : ℝ) * p0 ^ 2 + (5 / 2 : ℝ) * vx1 * M10 * p0 + (1 : ℝ) * vx1 ^ 2 * M00 ^ 2 + (5 / 2 : ℝ) * vx0 * M00 * p0 + (4 : ℝ) * vx0 * vx1 * M00 * M10 + (1 : ℝ) * vx0 ^ 2 * M10 ^ 2, 2, 2, 2, 0),
  ((5 / 2 : ℝ) * vx1 * M01 * p1 + (5 / 2 : ℝ) * vx0 * M11 * p1 + (2 : ℝ) * vx0 * vx1 * M01 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M01 * M11, 3, 1, 0, 2),
  ((5 / 2 : ℝ) * vx1 * M01 * p0 + (5 / 2 : ℝ) * vx1 * M00 * p1 + (5 / 2 : ℝ) * vx0 * M11 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p1 + (4 : ℝ) * vx0 * vx1 * M00 * M01 + (2 : ℝ) * vx0 ^ 2 * M01 * M10 + (2 : ℝ) * vx0 ^ 2 * M00 * M11, 3, 1, 1, 1),
  ((5 / 2 : ℝ) * vx1 * M00 * p0 + (5 / 2 : ℝ) * vx0 * M10 * p0 + (2 : ℝ) * vx0 * vx1 * M00 ^ 2 + (2 : ℝ) * vx0 ^ 2 * M00 * M10, 3, 1, 2, 0),
  ((75 / 16 : ℝ) * p1 ^ 2 + (5 / 2 : ℝ) * vx0 * M01 * p1 + (1 : ℝ) * vx0 ^ 2 * M01 ^ 2, 4, 0, 0, 2),
  ((75 / 8 : ℝ) * p0 * p1 + (5 / 2 : ℝ) * vx0 * M01 * p0 + (5 / 2 : ℝ) * vx0 * M00 * p1 + (2 : ℝ) * vx0 ^ 2 * M00 * M01, 4, 0, 1, 1),
  ((75 / 16 : ℝ) * p0 ^ 2 + (5 / 2 : ℝ) * vx0 * M00 * p0 + (1 : ℝ) * vx0 ^ 2 * M00 ^ 2, 4, 0, 2, 0)
]

private def outerOddTerms (K00 K01 K10 K11 : ℝ) :
    List (ℝ × Nat × Nat × Nat × Nat) :=
[
  ((21 / 16 : ℝ), 0, 0, 0, 2),
  ((21 / 16 : ℝ), 0, 0, 2, 0),
  ((-5 / 4 : ℝ) * K11, 0, 2, 0, 2),
  ((-5 / 4 : ℝ) * K10, 0, 2, 1, 1),
  ((5 / 4 : ℝ) * K11 ^ 2, 0, 4, 0, 2),
  ((5 / 2 : ℝ) * K10 * K11, 0, 4, 1, 1),
  ((5 / 4 : ℝ) * K10 ^ 2, 0, 4, 2, 0),
  ((-5 / 4 : ℝ) * K01, 1, 1, 0, 2),
  ((-5 / 4 : ℝ) * K11 + (-5 / 4 : ℝ) * K00, 1, 1, 1, 1),
  ((-5 / 4 : ℝ) * K10, 1, 1, 2, 0),
  ((5 / 2 : ℝ) * K01 * K11, 1, 3, 0, 2),
  ((5 / 2 : ℝ) * K01 * K10 + (5 / 2 : ℝ) * K00 * K11, 1, 3, 1, 1),
  ((5 / 2 : ℝ) * K00 * K10, 1, 3, 2, 0),
  ((-5 / 4 : ℝ) * K01, 2, 0, 1, 1),
  ((-5 / 4 : ℝ) * K00, 2, 0, 2, 0),
  ((5 / 4 : ℝ) * K11 ^ 2 + (5 / 4 : ℝ) * K01 ^ 2, 2, 2, 0, 2),
  ((5 / 2 : ℝ) * K10 * K11 + (5 / 2 : ℝ) * K00 * K01, 2, 2, 1, 1),
  ((5 / 4 : ℝ) * K10 ^ 2 + (5 / 4 : ℝ) * K00 ^ 2, 2, 2, 2, 0),
  ((5 / 2 : ℝ) * K01 * K11, 3, 1, 0, 2),
  ((5 / 2 : ℝ) * K01 * K10 + (5 / 2 : ℝ) * K00 * K11, 3, 1, 1, 1),
  ((5 / 2 : ℝ) * K00 * K10, 3, 1, 2, 0),
  ((5 / 4 : ℝ) * K01 ^ 2, 4, 0, 0, 2),
  ((5 / 2 : ℝ) * K00 * K01, 4, 0, 1, 1),
  ((5 / 4 : ℝ) * K00 ^ 2, 4, 0, 2, 0)
]

private def eLeft : { i : SeedIndex 2 1 // i.isLeft } ≃ WIdx where
  toFun := fun ⟨i, hi⟩ => match i, hi with | .inl w, _ => w
  invFun := fun w => ⟨.inl w, rfl⟩
  left_inv := by rintro ⟨w | x, h⟩; rfl; simp at h
  right_inv := fun _ => rfl

private def eRight : { i : SeedIndex 2 1 // ¬ i.isLeft } ≃ XIdx where
  toFun := fun ⟨i, hi⟩ => match i, hi with | .inr x, _ => x
  invFun := fun x => ⟨.inr x, by simp⟩
  left_inv := by rintro ⟨w | x, h⟩; simp at h; rfl
  right_inv := fun _ => rfl

private def seedSplitEquiv : Seed 2 1 ≃ᵐ ((WIdx → ℝ) × (XIdx → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SeedIndex 2 1 => ℝ) (fun i => i.isLeft)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : WIdx => ℝ) eLeft).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : XIdx => ℝ) eRight))

private lemma seedSplitEquiv_measurePreserving :
    MeasurePreserving seedSplitEquiv
      (standardGaussian (SeedIndex 2 1))
      ((standardGaussian WIdx).prod (standardGaussian XIdx)) := by
  unfold standardGaussian seedSplitEquiv
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : SeedIndex 2 1 => gaussianReal (0 : ℝ) 1) (fun i : SeedIndex 2 1 => i.isLeft)
  have hL := measurePreserving_piCongrLeft (fun _ : WIdx => gaussianReal (0 : ℝ) 1) eLeft
  have hR := measurePreserving_piCongrLeft (fun _ : XIdx => gaussianReal (0 : ℝ) 1) eRight
  exact (hL.prod hR).comp h1

private lemma seedSplitEquiv_apply (s : Seed 2 1) :
    Sum.elim (seedSplitEquiv s).1 (seedSplitEquiv s).2 = s := by
  ext (w | x)
  · change s ((eLeft.symm w).1) = s (.inl w); rfl
  · change s ((eRight.symm x).1) = s (.inr x); rfl

private lemma label_zero_eq (w : WIdx → ℝ) (x : XIdx → ℝ) :
    label (d := 2) (n := 1) (1 / 2) (Sum.elim w x) 0 = y0Val w x := by
  unfold label latentWeight covariate y0Val
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Sum.elim_inl, Sum.elim_inr, Nat.zero_add, Nat.sub_self,
    show (0 : Nat) < 1 by decide, show ¬ ((1 : Nat) < 1) by decide, ↓reduceIte,
    pow_zero, pow_one, one_mul, add_zero]
  have h00 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  have hw1 : (⟨0 + 1, by omega⟩ : Fin 3) = 1 := rfl
  simp only [h00, hw1]

private lemma label_one_eq (w : WIdx → ℝ) (x : XIdx → ℝ) :
    label (d := 2) (n := 1) (1 / 2) (Sum.elim w x) ⟨1, by omega⟩ = y1Val w x := by
  unfold label latentWeight covariate y1Val
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Sum.elim_inl, Sum.elim_inr, Nat.zero_add, Nat.sub_zero, Nat.sub_self,
    show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceIte,
    pow_zero, one_mul, add_zero]
  have h00 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have hw1 : (⟨0 + 1, by omega⟩ : Fin 3) = 1 := rfl
  have hw2 : (⟨1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  simp only [h00, h1, hw1, hw2]
  ring

private lemma pred_sub_label_eq (θ : Parameters 2) (w : WIdx → ℝ) (x : XIdx → ℝ) :
    prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim w x) -
      label (d := 2) (n := 1) (1 / 2) (Sum.elim w x) ⟨1, by omega⟩ =
      ((vx0 θ * x (0, 0) + vx1 θ * x (0, 1)) *
          (x (0, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
           x (0, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1))) +
       (vx0 θ * x (1, 0) + vx1 θ * x (1, 1)) *
          (x (1, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
           x (1, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1)))) +
      (x (0, 0) * ((vy θ * M00 θ + vx0 θ * my0 θ) * x (1, 0) +
                   (vy θ * M01 θ + vx0 θ * my1 θ) * x (1, 1)) +
       x (0, 1) * ((vy θ * M10 θ + vx1 θ * my0 θ) * x (1, 0) +
                   (vy θ * M11 θ + vx1 θ * my1 θ) * x (1, 1))) * y0Val w x +
      (vy θ * (my0 θ * x (1, 0) + my1 θ * x (1, 1))) * (y0Val w x) ^ 2 - y1Val w x := by
  rw [label_one_eq]
  unfold prediction token covariate
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Sum.elim_inr, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
    show ¬ ((2 : Nat) < 2) by decide, show (0 : Nat) < 1 by decide,
    show ¬ ((1 : Nat) < 1) by decide, ↓reduceDIte, ↓reduceIte,
    label_zero_eq, vx0, vx1, vy, M00, M01, M10, M11, my0, my1,
    one_pow, one_mul, zero_mul, add_zero]
  have hf1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
  have hg1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  have hg2 : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  simp only [hf1, hg1, hg2, h1, h0]
  ring

private lemma max_pow_le {a b c : ℝ} {k : Nat}
    (h1 : a ^ k ≤ c) (h2 : b ^ k ≤ c) : (max a b) ^ k ≤ c := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma abs_add_mul_le {a1 b1 a2 b2 A B : ℝ}
    (ha1 : |a1| ≤ A) (ha2 : |a2| ≤ A) (hb1 : |b1| ≤ B) (hb2 : |b2| ≤ B) :
    |a1 * b1 + a2 * b2| ≤ 2 * (A * B) := by
  have hA : 0 ≤ A := (abs_nonneg a1).trans ha1
  calc |a1 * b1 + a2 * b2| ≤ |a1 * b1| + |a2 * b2| := abs_add_le _ _
    _ = |a1| * |b1| + |a2| * |b2| := by rw [abs_mul, abs_mul]
    _ ≤ A * B + A * B := by gcongr
    _ = 2 * (A * B) := by ring

private lemma sq_add4_le (a b c d : ℝ) :
    (a + b + c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c - d) ^ 2 =
      (a - b) ^ 2 + (a - c) ^ 2 + (a + d) ^ 2 + (b - c) ^ 2 + (b + d) ^ 2 + (c + d) ^ 2 := by ring
  linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a + d),
    sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]

private def wDom (w : WIdx → ℝ) : ℝ :=
  1 + (w (0, 0)) ^ 4 + (w (0, 1)) ^ 4 + (w (1, 0)) ^ 4 +
    (w (1, 1)) ^ 4 + (w (2, 0)) ^ 4 + (w (2, 1)) ^ 4

private def xDom (x : XIdx → ℝ) : ℝ :=
  1 + (x (0, 0)) ^ 6 + (x (0, 1)) ^ 6 + (x (1, 0)) ^ 6 + (x (1, 1)) ^ 6

private def paramBound (θ : Parameters 2) : ℝ :=
  1 + |vx0 θ| + |vx1 θ| + |vy θ| + |M00 θ| + |M01 θ| + |M10 θ| + |M11 θ| + |my0 θ| + |my1 θ|

private lemma continuous_pred_sq_prod (θ : Parameters 2) :
    Continuous (fun p : (WIdx → ℝ) × (XIdx → ℝ) =>
      (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim p.1 p.2) -
        label (d := 2) (n := 1) (1 / 2) (Sum.elim p.1 p.2) ⟨1, by omega⟩) ^ 2) := by
  have heq : (fun p : (WIdx → ℝ) × (XIdx → ℝ) =>
      (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim p.1 p.2) -
        label (d := 2) (n := 1) (1 / 2) (Sum.elim p.1 p.2) ⟨1, by omega⟩) ^ 2) =
    fun p => (((vx0 θ * p.2 (0, 0) + vx1 θ * p.2 (0, 1)) *
        (p.2 (0, 0) * (M00 θ * p.2 (1, 0) + M01 θ * p.2 (1, 1)) +
         p.2 (0, 1) * (M10 θ * p.2 (1, 0) + M11 θ * p.2 (1, 1))) +
     (vx0 θ * p.2 (1, 0) + vx1 θ * p.2 (1, 1)) *
        (p.2 (1, 0) * (M00 θ * p.2 (1, 0) + M01 θ * p.2 (1, 1)) +
         p.2 (1, 1) * (M10 θ * p.2 (1, 0) + M11 θ * p.2 (1, 1)))) +
    (p.2 (0, 0) * ((vy θ * M00 θ + vx0 θ * my0 θ) * p.2 (1, 0) +
                 (vy θ * M01 θ + vx0 θ * my1 θ) * p.2 (1, 1)) +
     p.2 (0, 1) * ((vy θ * M10 θ + vx1 θ * my0 θ) * p.2 (1, 0) +
                 (vy θ * M11 θ + vx1 θ * my1 θ) * p.2 (1, 1))) * y0Val p.1 p.2 +
    (vy θ * (my0 θ * p.2 (1, 0) + my1 θ * p.2 (1, 1))) * (y0Val p.1 p.2) ^ 2 - y1Val p.1 p.2) ^ 2 := by
    ext ⟨w, x⟩; rw [pred_sub_label_eq]
  rw [heq]; unfold y0Val y1Val; fun_prop

private lemma integrable_wDom : Integrable wDom (standardGaussian WIdx) := by
  let ts : List (ℝ × Nat × Nat × Nat × Nat × Nat × Nat) := [
    (1, 0,0,0,0,0,0), (1, 4,0,0,0,0,0), (1, 0,4,0,0,0,0),
    (1, 0,0,4,0,0,0), (1, 0,0,0,4,0,0), (1, 0,0,0,0,4,0), (1, 0,0,0,0,0,4)
  ]
  exact (integrable_evalW ts).congr (ae_of_all _ fun w => by simp [evalW, ts, wDom]; ring)

private lemma integrable_xDom : Integrable xDom (standardGaussian XIdx) := by
  let ts : List (ℝ × Nat × Nat × Nat × Nat) := [
    (1, 0,0,0,0), (1, 6,0,0,0), (1, 0,6,0,0), (1, 0,0,6,0), (1, 0,0,0,6)
  ]
  exact (integrable_evalX ts).congr (ae_of_all _ fun x => by simp [evalX, ts, xDom]; ring)

private lemma pred_sq_pointwise_le (θ : Parameters 2) (w : WIdx → ℝ) (x : XIdx → ℝ) :
    (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim w x) -
      label (d := 2) (n := 1) (1 / 2) (Sum.elim w x) ⟨1, by omega⟩) ^ 2 ≤
      100000 * (paramBound θ) ^ 4 * (wDom w * xDom x) := by
  rw [pred_sub_label_eq]
  set M := paramBound θ
  have hM1 : 1 ≤ M := by
    dsimp only [M, paramBound]
    linarith [abs_nonneg (vx0 θ), abs_nonneg (vx1 θ), abs_nonneg (vy θ),
      abs_nonneg (M00 θ), abs_nonneg (M01 θ), abs_nonneg (M10 θ), abs_nonneg (M11 θ),
      abs_nonneg (my0 θ), abs_nonneg (my1 θ)]
  have hWb1 : 1 ≤ wDom w := by
    dsimp only [wDom]
    linarith [show 0 ≤ (w (0, 0)) ^ 4 by positivity, show 0 ≤ (w (0, 1)) ^ 4 by positivity,
      show 0 ≤ (w (1, 0)) ^ 4 by positivity, show 0 ≤ (w (1, 1)) ^ 4 by positivity,
      show 0 ≤ (w (2, 0)) ^ 4 by positivity, show 0 ≤ (w (2, 1)) ^ 4 by positivity]
  have hXb1 : 1 ≤ xDom x := by
    dsimp only [xDom]
    linarith [show 0 ≤ (x (0, 0)) ^ 6 by positivity, show 0 ≤ (x (0, 1)) ^ 6 by positivity,
      show 0 ≤ (x (1, 0)) ^ 6 by positivity, show 0 ≤ (x (1, 1)) ^ 6 by positivity]
  have hsq4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t => by
    rw [show (4 : Nat) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hsq6 : ∀ t : ℝ, |t| ^ 6 = t ^ 6 := fun t => by
    rw [show (6 : Nat) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
  let wx := max (max |w (0, 0)| |w (0, 1)|) (max (max |w (1, 0)| |w (1, 1)|) (max |w (2, 0)| |w (2, 1)|))
  let xx := max (max |x (0, 0)| |x (0, 1)|) (max |x (1, 0)| |x (1, 1)|)
  have hwx4 : wx ^ 4 ≤ wDom w := by
    refine max_pow_le (max_pow_le ?_ ?_) (max_pow_le (max_pow_le ?_ ?_) (max_pow_le ?_ ?_)) <;>
      (rw [hsq4]; dsimp only [wDom]; linarith [show 0 ≤ (w (0, 0)) ^ 4 by positivity,
        show 0 ≤ (w (0, 1)) ^ 4 by positivity, show 0 ≤ (w (1, 0)) ^ 4 by positivity,
        show 0 ≤ (w (1, 1)) ^ 4 by positivity, show 0 ≤ (w (2, 0)) ^ 4 by positivity,
        show 0 ≤ (w (2, 1)) ^ 4 by positivity])
  have hxx6 : xx ^ 6 ≤ xDom x := by
    refine max_pow_le (max_pow_le ?_ ?_) (max_pow_le ?_ ?_) <;>
      (rw [hsq6]; dsimp only [xDom]; linarith [show 0 ≤ (x (0, 0)) ^ 6 by positivity,
        show 0 ≤ (x (0, 1)) ^ 6 by positivity, show 0 ≤ (x (1, 0)) ^ 6 by positivity,
        show 0 ≤ (x (1, 1)) ^ 6 by positivity])
  have hwx0 : 0 ≤ wx := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hxx0 : 0 ≤ xx := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hwx2 : wx ^ 2 ≤ wDom w := by
    by_cases h1 : wx ≤ 1
    · exact (pow_le_one₀ hwx0 h1).trans hWb1
    · push Not at h1; exact (pow_le_pow_right₀ h1.le (by norm_num : 2 ≤ 4)).trans hwx4
  have hxx2 : xx ^ 2 ≤ xDom x := by
    by_cases h1 : xx ≤ 1
    · exact (pow_le_one₀ hxx0 h1).trans hXb1
    · push Not at h1; exact (pow_le_pow_right₀ h1.le (by norm_num : 2 ≤ 6)).trans hxx6
  have hw00 : |w (0, 0)| ≤ wx := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw01 : |w (0, 1)| ≤ wx := le_trans (le_max_right _ _) (le_max_left _ _)
  have hw10 : |w (1, 0)| ≤ wx := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hw11 : |w (1, 1)| ≤ wx := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hw20 : |w (2, 0)| ≤ wx := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hw21 : |w (2, 1)| ≤ wx := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hx00 : |x (0, 0)| ≤ xx := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx01 : |x (0, 1)| ≤ xx := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx10 : |x (1, 0)| ≤ xx := le_trans (le_max_left _ _) (le_max_right _ _)
  have hx11 : |x (1, 1)| ≤ xx := le_trans (le_max_right _ _) (le_max_right _ _)
  have hth : |vx0 θ| ≤ M ∧ |vx1 θ| ≤ M ∧ |vy θ| ≤ M ∧ |M00 θ| ≤ M ∧ |M01 θ| ≤ M ∧
      |M10 θ| ≤ M ∧ |M11 θ| ≤ M ∧ |my0 θ| ≤ M ∧ |my1 θ| ≤ M := by
    dsimp only [M, paramBound]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg (vx0 θ), abs_nonneg (vx1 θ), abs_nonneg (vy θ),
        abs_nonneg (M00 θ), abs_nonneg (M01 θ), abs_nonneg (M10 θ), abs_nonneg (M11 θ),
        abs_nonneg (my0 θ), abs_nonneg (my1 θ)]
  rcases hth with ⟨hvx0, hvx1, hvy, hM00, hM01, hM10, hM11, hmy0, hmy1⟩
  have hy0b : |y0Val w x| ≤ 3 * wx * xx := by
    unfold y0Val
    have t0 : |(1 / 2 : ℝ) * w (0, 0) + w (1, 0)| ≤ (3 / 2 : ℝ) * wx := by
      calc |(1 / 2 : ℝ) * w (0, 0) + w (1, 0)|
          ≤ |(1 / 2 : ℝ) * w (0, 0)| + |w (1, 0)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |w (0, 0)| + |w (1, 0)| := by rw [abs_mul]; norm_num
        _ ≤ (3 / 2 : ℝ) * wx := by linarith
    have t1 : |(1 / 2 : ℝ) * w (0, 1) + w (1, 1)| ≤ (3 / 2 : ℝ) * wx := by
      calc |(1 / 2 : ℝ) * w (0, 1) + w (1, 1)|
          ≤ |(1 / 2 : ℝ) * w (0, 1)| + |w (1, 1)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |w (0, 1)| + |w (1, 1)| := by rw [abs_mul]; norm_num
        _ ≤ (3 / 2 : ℝ) * wx := by linarith
    calc |((1 / 2 : ℝ) * w (0, 0) + w (1, 0)) * x (0, 0) +
          ((1 / 2 : ℝ) * w (0, 1) + w (1, 1)) * x (0, 1)|
        ≤ |((1 / 2 : ℝ) * w (0, 0) + w (1, 0)) * x (0, 0)| +
          |((1 / 2 : ℝ) * w (0, 1) + w (1, 1)) * x (0, 1)| := abs_add_le _ _
      _ = |(1 / 2 : ℝ) * w (0, 0) + w (1, 0)| * |x (0, 0)| +
          |(1 / 2 : ℝ) * w (0, 1) + w (1, 1)| * |x (0, 1)| := by rw [abs_mul, abs_mul]
      _ ≤ ((3 / 2 : ℝ) * wx) * xx + ((3 / 2 : ℝ) * wx) * xx := by gcongr
      _ = 3 * wx * xx := by ring
  have hy1b : |y1Val w x| ≤ 4 * wx * xx := by
    unfold y1Val
    have t0 : |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)| ≤ 2 * wx := by
      have h12 : |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0)| ≤ (3 / 4 : ℝ) * wx := by
        calc |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0)|
            ≤ |(1 / 4 : ℝ) * w (0, 0)| + |(1 / 2 : ℝ) * w (1, 0)| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |w (0, 0)| + (1 / 2 : ℝ) * |w (1, 0)| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ (3 / 4 : ℝ) * wx := by linarith
      calc |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)|
          ≤ |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0)| + |w (2, 0)| := abs_add_le _ _
        _ ≤ 2 * wx := by linarith
    have t1 : |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)| ≤ 2 * wx := by
      have h12 : |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1)| ≤ (3 / 4 : ℝ) * wx := by
        calc |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1)|
            ≤ |(1 / 4 : ℝ) * w (0, 1)| + |(1 / 2 : ℝ) * w (1, 1)| := abs_add_le _ _
          _ = (1 / 4 : ℝ) * |w (0, 1)| + (1 / 2 : ℝ) * |w (1, 1)| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ (3 / 4 : ℝ) * wx := by linarith
      calc |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)|
          ≤ |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1)| + |w (2, 1)| := abs_add_le _ _
        _ ≤ 2 * wx := by linarith
    calc |((1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)) * x (1, 0) +
          ((1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)) * x (1, 1)|
        ≤ |((1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)) * x (1, 0)| +
          |((1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)) * x (1, 1)| := abs_add_le _ _
      _ = |(1 / 4 : ℝ) * w (0, 0) + (1 / 2 : ℝ) * w (1, 0) + w (2, 0)| * |x (1, 0)| +
          |(1 / 4 : ℝ) * w (0, 1) + (1 / 2 : ℝ) * w (1, 1) + w (2, 1)| * |x (1, 1)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (2 * wx) * xx + (2 * wx) * xx := by gcongr
      _ = 4 * wx * xx := by ring
  set A0 := (vx0 θ * x (0, 0) + vx1 θ * x (0, 1)) *
      (x (0, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
       x (0, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1))) +
    (vx0 θ * x (1, 0) + vx1 θ * x (1, 1)) *
      (x (1, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
       x (1, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1)))
  set A1 := x (0, 0) * ((vy θ * M00 θ + vx0 θ * my0 θ) * x (1, 0) +
      (vy θ * M01 θ + vx0 θ * my1 θ) * x (1, 1)) +
    x (0, 1) * ((vy θ * M10 θ + vx1 θ * my0 θ) * x (1, 0) +
      (vy θ * M11 θ + vx1 θ * my1 θ) * x (1, 1))
  set A2 := vy θ * (my0 θ * x (1, 0) + my1 θ * x (1, 1))
  have hA0 : |A0| ≤ 16 * M ^ 2 * xx ^ 3 := by
    have h1 : |vx0 θ * x (0, 0) + vx1 θ * x (0, 1)| ≤ 2 * (M * xx) :=
      abs_add_mul_le hvx0 hvx1 hx00 hx01
    have h2 : |vx0 θ * x (1, 0) + vx1 θ * x (1, 1)| ≤ 2 * (M * xx) :=
      abs_add_mul_le hvx0 hvx1 hx10 hx11
    have h3 : |M00 θ * x (1, 0) + M01 θ * x (1, 1)| ≤ 2 * (M * xx) :=
      abs_add_mul_le hM00 hM01 hx10 hx11
    have h4 : |M10 θ * x (1, 0) + M11 θ * x (1, 1)| ≤ 2 * (M * xx) :=
      abs_add_mul_le hM10 hM11 hx10 hx11
    have h5 : |x (0, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
        x (0, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1))| ≤ 2 * (xx * (2 * (M * xx))) :=
      abs_add_mul_le hx00 hx01 h3 h4
    have h6 : |x (1, 0) * (M00 θ * x (1, 0) + M01 θ * x (1, 1)) +
        x (1, 1) * (M10 θ * x (1, 0) + M11 θ * x (1, 1))| ≤ 2 * (xx * (2 * (M * xx))) :=
      abs_add_mul_le hx10 hx11 h3 h4
    have h7 := abs_add_mul_le h1 h2 h5 h6
    calc |A0| ≤ 2 * (2 * (M * xx) * (2 * (xx * (2 * (M * xx))))) := h7
      _ = 16 * M ^ 2 * xx ^ 3 := by ring
  have hA1 : |A1| ≤ 8 * M ^ 2 * xx ^ 2 := by
    have hk00 : |vy θ * M00 θ + vx0 θ * my0 θ| ≤ 2 * (M * M) := abs_add_mul_le hvy hvx0 hM00 hmy0
    have hk01 : |vy θ * M01 θ + vx0 θ * my1 θ| ≤ 2 * (M * M) := abs_add_mul_le hvy hvx0 hM01 hmy1
    have hk10 : |vy θ * M10 θ + vx1 θ * my0 θ| ≤ 2 * (M * M) := abs_add_mul_le hvy hvx1 hM10 hmy0
    have hk11 : |vy θ * M11 θ + vx1 θ * my1 θ| ≤ 2 * (M * M) := abs_add_mul_le hvy hvx1 hM11 hmy1
    have r0 : |(vy θ * M00 θ + vx0 θ * my0 θ) * x (1, 0) +
        (vy θ * M01 θ + vx0 θ * my1 θ) * x (1, 1)| ≤ 2 * (2 * (M * M) * xx) :=
      abs_add_mul_le hk00 hk01 hx10 hx11
    have r1 : |(vy θ * M10 θ + vx1 θ * my0 θ) * x (1, 0) +
        (vy θ * M11 θ + vx1 θ * my1 θ) * x (1, 1)| ≤ 2 * (2 * (M * M) * xx) :=
      abs_add_mul_le hk10 hk11 hx10 hx11
    have h8 := abs_add_mul_le hx00 hx01 r0 r1
    calc |A1| ≤ 2 * (xx * (2 * (2 * (M * M) * xx))) := h8
      _ = 8 * M ^ 2 * xx ^ 2 := by ring
  have hA2 : |A2| ≤ 2 * M ^ 2 * xx := by
    dsimp only [A2]
    rw [abs_mul]
    have hmy : |my0 θ * x (1, 0) + my1 θ * x (1, 1)| ≤ 2 * (M * xx) :=
      abs_add_mul_le hmy0 hmy1 hx10 hx11
    calc |vy θ| * |my0 θ * x (1, 0) + my1 θ * x (1, 1)| ≤ M * (2 * (M * xx)) := by gcongr
      _ = 2 * M ^ 2 * xx := by ring
  have hsq4_sum := sq_add4_le A0 (A1 * y0Val w x) (A2 * (y0Val w x) ^ 2) (y1Val w x)
  have hM4_nn : 0 ≤ M ^ 4 := by positivity
  have hM4_ge1 : 1 ≤ M ^ 4 := one_le_pow₀ hM1
  have hWbXb : xDom x ≤ wDom w * xDom x := by
    calc xDom x = 1 * xDom x := (one_mul _).symm
      _ ≤ wDom w * xDom x := mul_le_mul_of_nonneg_right hWb1 (by linarith)
  have hA0s : A0 ^ 2 ≤ 256 * M ^ 4 * (wDom w * xDom x) := by
    calc A0 ^ 2 = |A0| ^ 2 := (sq_abs A0).symm
      _ ≤ (16 * M ^ 2 * xx ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA0 2
      _ = 256 * M ^ 4 * xx ^ 6 := by ring
      _ ≤ 256 * M ^ 4 * xDom x := by gcongr
      _ ≤ 256 * M ^ 4 * (wDom w * xDom x) := by gcongr
  have hA1s : (A1 * y0Val w x) ^ 2 ≤ 576 * M ^ 4 * (wDom w * xDom x) := by
    have h1 : |A1 * y0Val w x| ≤ (8 * M ^ 2 * xx ^ 2) * (3 * wx * xx) := by
      rw [abs_mul]; exact mul_le_mul hA1 hy0b (abs_nonneg _) (by positivity)
    have h4 : wx ^ 2 * xx ^ 6 ≤ wDom w * xDom x := mul_le_mul hwx2 hxx6 (by positivity) (by positivity)
    calc (A1 * y0Val w x) ^ 2 = |A1 * y0Val w x| ^ 2 := (sq_abs _).symm
      _ ≤ ((8 * M ^ 2 * xx ^ 2) * (3 * wx * xx)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 576 * M ^ 4 * (wx ^ 2 * xx ^ 6) := by ring
      _ ≤ 576 * M ^ 4 * (wDom w * xDom x) := by gcongr
  have hA2s : (A2 * (y0Val w x) ^ 2) ^ 2 ≤ 324 * M ^ 4 * (wDom w * xDom x) := by
    have h1 : |A2 * (y0Val w x) ^ 2| ≤ (2 * M ^ 2 * xx) * (3 * wx * xx) ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hA2 (pow_le_pow_left₀ (abs_nonneg _) hy0b 2) (by positivity) (by positivity)
    have h4 : wx ^ 4 * xx ^ 6 ≤ wDom w * xDom x := mul_le_mul hwx4 hxx6 (by positivity) (by positivity)
    calc (A2 * (y0Val w x) ^ 2) ^ 2 = |A2 * (y0Val w x) ^ 2| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 * M ^ 2 * xx) * (3 * wx * xx) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 324 * M ^ 4 * (wx ^ 4 * xx ^ 6) := by ring
      _ ≤ 324 * M ^ 4 * (wDom w * xDom x) := by gcongr
  have hy1s : (y1Val w x) ^ 2 ≤ 16 * M ^ 4 * (wDom w * xDom x) := by
    have h4 : wx ^ 2 * xx ^ 2 ≤ wDom w * xDom x := mul_le_mul hwx2 hxx2 (by positivity) (by positivity)
    calc (y1Val w x) ^ 2 = |y1Val w x| ^ 2 := (sq_abs _).symm
      _ ≤ (4 * wx * xx) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1b 2
      _ = 16 * 1 * (wx ^ 2 * xx ^ 2) := by ring
      _ ≤ 16 * M ^ 4 * (wDom w * xDom x) := by gcongr
  have hWX_nn : 0 ≤ M ^ 4 * (wDom w * xDom x) := by positivity
  linarith

private lemma integrable_pred_sq_prod (θ : Parameters 2) :
    Integrable (fun p : (WIdx → ℝ) × (XIdx → ℝ) =>
      (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim p.1 p.2) -
        label (d := 2) (n := 1) (1 / 2) (Sum.elim p.1 p.2) ⟨1, by omega⟩) ^ 2)
      ((standardGaussian WIdx).prod (standardGaussian XIdx)) := by
  refine ((integrable_wDom.mul_prod integrable_xDom).const_mul (100000 * (paramBound θ) ^ 4)).mono'
    (continuous_pred_sq_prod θ).aestronglyMeasurable (ae_of_all _ fun ⟨w, x⟩ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pred_sq_pointwise_le θ w x

private lemma populationLoss_eq_lossPoly (θ : Parameters 2) :
    populationLoss (d := 2) (n := 1) (1 / 2) 1 θ = lossPoly θ := by
  unfold populationLoss
  have hmp := seedSplitEquiv_measurePreserving
  have hcomp : ∫ s : Seed 2 1,
      (prediction (d := 2) (n := 1) (1 / 2) 1 θ s -
        label (d := 2) (n := 1) (1 / 2) s ⟨1, by omega⟩) ^ 2 ∂standardGaussian (SeedIndex 2 1) =
    ∫ p : (WIdx → ℝ) × (XIdx → ℝ),
      (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim p.1 p.2) -
        label (d := 2) (n := 1) (1 / 2) (Sum.elim p.1 p.2) ⟨1, by omega⟩) ^ 2
      ∂((standardGaussian WIdx).prod (standardGaussian XIdx)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [seedSplitEquiv_apply s]
  rw [hcomp, integral_prod_symm _ (integrable_pred_sq_prod θ)]
  have hinner : ∀ x : XIdx → ℝ,
      ∫ w : WIdx → ℝ,
        (prediction (d := 2) (n := 1) (1 / 2) 1 θ (Sum.elim w x) -
          label (d := 2) (n := 1) (1 / 2) (Sum.elim w x) ⟨1, by omega⟩) ^ 2
        ∂standardGaussian WIdx =
      evalX (outerEvenTerms (vx0 θ) (vx1 θ) (M00 θ) (M01 θ) (M10 θ) (M11 θ)
              (vy θ * my0 θ) (vy θ * my1 θ)) x +
      evalX (outerOddTerms (vy θ * M00 θ + vx0 θ * my0 θ) (vy θ * M01 θ + vx0 θ * my1 θ)
              (vy θ * M10 θ + vx1 θ * my0 θ) (vy θ * M11 θ + vx1 θ * my1 θ)) x := by
    intro x
    simp_rw [pred_sub_label_eq]
    rw [inner_w_integral]
    simp [evalX, outerEvenTerms, outerOddTerms]
    ring
  simp_rw [hinner]
  rw [integral_add (integrable_evalX _) (integrable_evalX _)]
  rw [integral_evalX _ (by simp [outerEvenTerms])]
  rw [integral_evalX _ (by simp [outerOddTerms])]
  simp [intX, outerEvenTerms, outerOddTerms, gMom, lossPoly, lossOdd, lossEven]
  ring

/-! ### Part 5: Exact SOS lower bound, global disconnection barrier, and strict suboptimality -/

private lemma cauchy_schwarz_4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have h : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) -
      (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
      (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
      (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by ring
  linarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
    sq_nonneg (a0 * b3 - a3 * b0), sq_nonneg (a1 * b2 - a2 * b1),
    sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]

private lemma lossEven_sos_bound (θ : Parameters 2) :
    (11 / 20 : ℝ) * ((vx0 θ) ^ 2 + (vx1 θ) ^ 2) *
      ((M00 θ) ^ 2 + (M01 θ) ^ 2 + (M10 θ) ^ 2 + (M11 θ) ^ 2) +
    (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2) ≤ lossEven θ := by
  set a := vx0 θ; set b := vx1 θ; set p0 := vy θ * my0 θ; set p1 := vy θ * my1 θ
  set m00 := M00 θ; set m01 := M01 θ; set m10 := M10 θ; set m11 := M11 θ
  set s := a ^ 2 + b ^ 2
  by_cases hs : s = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hev : lossEven θ = (75 / 4 : ℝ) * (p0 ^ 2 + p1 ^ 2) := by
      unfold lossEven
      rw [show vx0 θ = 0 from ha, show vx1 θ = 0 from hb]
      dsimp only [p0, p1]
      ring
    rw [hev, hs]
    have hmul : (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2) = p0 ^ 2 + p1 ^ 2 := by
      dsimp only [p0, p1]; ring
    nlinarith [sq_nonneg p0, sq_nonneg p1]
  · have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
    let A := a ^ 2 * m00 + a * b * (m01 + m10) + b ^ 2 * m11
    let D := b ^ 2 * m00 - a * b * (m01 + m10) + a ^ 2 * m11
    let B := a ^ 2 * m01 - a * b * (m00 - m11) - b ^ 2 * m10
    let C := a ^ 2 * m10 - a * b * (m00 - m11) - b ^ 2 * m01
    let P := a * p0 + b * p1
    let Q := -b * p0 + a * p1
    have hmul : s * (lossEven θ -
        ((11 / 20 : ℝ) * s * (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) +
         (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2))) =
        (229 / 20 : ℝ) * (A + (40 / 229) * D + (125 / 229) * P) ^ 2 +
        (5041 / 4580 : ℝ) * (D + (725 / 5041) * P) ^ 2 +
        (76939 / 20164 : ℝ) * P ^ 2 +
        (69 / 20 : ℝ) * (B + (40 / 69) * C + (25 / 23) * Q) ^ 2 +
        (401 / 1380 : ℝ) * (C - (1275 / 401) * Q) ^ 2 +
        (379 / 1604 : ℝ) * Q ^ 2 := by
      unfold lossEven
      dsimp only [s, A, D, B, C, P, Q, a, b, p0, p1, m00, m01, m10, m11]
      ring
    have hnonneg : 0 ≤ s * (lossEven θ -
        ((11 / 20 : ℝ) * s * (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) +
         (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2))) := by
      rw [hmul]; positivity
    have hsub : 0 ≤ lossEven θ -
        ((11 / 20 : ℝ) * s * (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) +
         (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2)) :=
      nonneg_of_mul_nonneg_right hnonneg hs_pos
    linarith

private def vyMxSq (θ : Parameters 2) : ℝ :=
  (vy θ) ^ 2 * ((M00 θ) ^ 2 + (M01 θ) ^ 2 + (M10 θ) ^ 2 + (M11 θ) ^ 2)

private lemma lossOdd_rank1_lower (θ : Parameters 2) :
    let r := Real.sqrt (((vx0 θ) ^ 2 + (vx1 θ) ^ 2) * ((my0 θ) ^ 2 + (my1 θ) ^ 2))
    let d := Real.sqrt (vyMxSq θ)
    let u := Real.sqrt ((r - 1 / 8) ^ 2 + 1 / 64)
    d ≤ u → (79 / 64 : ℝ) + (5 / 2 : ℝ) * (u - d) ^ 2 ≤ lossOdd θ := by
  intro r d u hdu
  set r00 := vx0 θ * my0 θ - 1 / 8
  set r01 := vx0 θ * my1 θ
  set r10 := vx1 θ * my0 θ
  set r11 := vx1 θ * my1 θ - 1 / 8
  set e00 := vy θ * M00 θ
  set e01 := vy θ * M01 θ
  set e10 := vy θ * M10 θ
  set e11 := vy θ * M11 θ
  have hr2 : r ^ 2 = ((vx0 θ) ^ 2 + (vx1 θ) ^ 2) * ((my0 θ) ^ 2 + (my1 θ) ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hd2 : d ^ 2 = e00 ^ 2 + e01 ^ 2 + e10 ^ 2 + e11 ^ 2 := by
    dsimp only [d, vyMxSq, e00, e01, e10, e11]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hu2 : u ^ 2 = (r - 1 / 8) ^ 2 + 1 / 64 := Real.sq_sqrt (by positivity)
  have hcs_vxmy : vx0 θ * my0 θ + vx1 θ * my1 θ ≤ r := by
    have hsq : (vx0 θ * my0 θ + vx1 θ * my1 θ) ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      nlinarith [sq_nonneg (vx0 θ * my1 θ - vx1 θ * my0 θ)]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (vx0 θ * my0 θ + vx1 θ * my1 θ - r)]
  have hR_ge : u ^ 2 ≤ r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2 := by
    have hid : r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2 =
        r ^ 2 - (1 / 4 : ℝ) * (vx0 θ * my0 θ + vx1 θ * my1 θ) + 1 / 32 := by
      rw [hr2]; dsimp only [r00, r01, r10, r11]; ring
    rw [hid, hu2]; linarith
  set Rnorm := Real.sqrt (r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2)
  have hRnorm2 : Rnorm ^ 2 = r00 ^ 2 + r01 ^ 2 + r10 ^ 2 + r11 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hRnorm_ge : u ≤ Rnorm := by
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hRn0 : 0 ≤ Rnorm := Real.sqrt_nonneg _
    nlinarith
  have hcs4 : -(Rnorm * d) ≤ r00 * e00 + r01 * e01 + r10 * e10 + r11 * e11 := by
    have hsq : (r00 * e00 + r01 * e01 + r10 * e10 + r11 * e11) ^ 2 ≤ (Rnorm * d) ^ 2 := by
      rw [mul_pow, hRnorm2, hd2]
      exact cauchy_schwarz_4 r00 r01 r10 r11 e00 e01 e10 e11
    have hRd0 : 0 ≤ Rnorm * d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hK : (Rnorm - d) ^ 2 ≤ (e00 + r00) ^ 2 + (e01 + r01) ^ 2 + (e10 + r10) ^ 2 + (e11 + r11) ^ 2 := by
    have hexp : (e00 + r00) ^ 2 + (e01 + r01) ^ 2 + (e10 + r10) ^ 2 + (e11 + r11) ^ 2 =
        Rnorm ^ 2 + 2 * (r00 * e00 + r01 * e01 + r10 * e10 + r11 * e11) + d ^ 2 := by
      rw [hRnorm2, hd2]; ring
    rw [hexp]; nlinarith
  have hmono : (u - d) ^ 2 ≤ (Rnorm - d) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  unfold lossOdd
  have heqK : (vy θ * M00 θ + vx0 θ * my0 θ - 1 / 8) ^ 2 +
      (vy θ * M01 θ + vx0 θ * my1 θ) ^ 2 +
      (vy θ * M10 θ + vx1 θ * my0 θ) ^ 2 +
      (vy θ * M11 θ + vx1 θ * my1 θ - 1 / 8) ^ 2 =
      (e00 + r00) ^ 2 + (e01 + r01) ^ 2 + (e10 + r10) ^ 2 + (e11 + r11) ^ 2 := by
    dsimp only [e00, e01, e10, e11, r00, r01, r10, r11]; ring
  rw [heqK]
  linarith

private lemma amgm_two {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (_hZ : 0 ≤ Z)
    (hZ2 : Z ^ 2 ≤ 4 * X * Y) : Z ≤ X + Y := by
  have hsq : Z ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  nlinarith

private lemma barrier_algebra (r u : ℝ)
    (hu2 : u ^ 2 = (r - 1 / 8) ^ 2 + 1 / 64)
    (hu_le : u ≤ 1 / 8 + 4 * (r - 1 / 8) ^ 2) :
    5 / 128 + 1 / 200000 ≤
      (5 / 2 : ℝ) * (u - 1 / 200) ^ 2 + (251 / 50 : ℝ) * (1 / 200 : ℝ) * r := by
  have h1 : (5 / 2 : ℝ) * (u - 1 / 200) ^ 2 =
      (5 / 2 : ℝ) * (r - 1 / 8) ^ 2 + 5 / 128 - (1 / 40 : ℝ) * u + (1 / 16000 : ℝ) := by
    nlinarith [hu2]
  have h2 : (12 / 5 : ℝ) * (r - 1 / 8) ^ 2 + (251 / 10000 : ℝ) * (r - 1 / 8) + 3 / 40000 ≤
      (5 / 2 : ℝ) * (r - 1 / 8) ^ 2 - (1 / 40 : ℝ) * u + (1 / 16000 : ℝ) +
        (251 / 50 : ℝ) * (1 / 200 : ℝ) * r := by
    linarith [hu_le]
  have h3 : (1 / 200000 : ℝ) ≤
      (12 / 5 : ℝ) * (r - 1 / 8) ^ 2 + (251 / 10000 : ℝ) * (r - 1 / 8) + 3 / 40000 := by
    nlinarith [sq_nonneg ((r - 1 / 8) + 251 / 48000)]
  linarith

private lemma barrier_ge (θ : Parameters 2) (hbd : vyMxSq θ = (1 / 200 : ℝ) ^ 2) :
    (163 / 128 : ℝ) + 1 / 200000 ≤ lossPoly θ := by
  set r := Real.sqrt (((vx0 θ) ^ 2 + (vx1 θ) ^ 2) * ((my0 θ) ^ 2 + (my1 θ) ^ 2))
  set d := Real.sqrt (vyMxSq θ)
  set u := Real.sqrt ((r - 1 / 8) ^ 2 + 1 / 64)
  have hd_eq : d = 1 / 200 := by
    dsimp only [d]; rw [hbd, Real.sqrt_sq (by norm_num)]
  have hu2 : u ^ 2 = (r - 1 / 8) ^ 2 + 1 / 64 := Real.sq_sqrt (by positivity)
  have hu_ge : (1 / 8 : ℝ) ≤ u := by
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have hu_le : u ≤ 1 / 8 + 4 * (r - 1 / 8) ^ 2 := by
    have hsq : u ^ 2 ≤ (1 / 8 + 4 * (r - 1 / 8) ^ 2) ^ 2 := by
      rw [hu2]; nlinarith [sq_nonneg ((r - 1 / 8) ^ 2)]
    have hpos : 0 ≤ 1 / 8 + 4 * (r - 1 / 8) ^ 2 := by positivity
    nlinarith
  have hodd : (79 / 64 : ℝ) + (5 / 2 : ℝ) * (u - 1 / 200) ^ 2 ≤ lossOdd θ := by
    have h := lossOdd_rank1_lower θ (show d ≤ u by linarith)
    change (79 / 64 : ℝ) + (5 / 2 : ℝ) * (u - d) ^ 2 ≤ lossOdd θ at h
    rwa [hd_eq] at h
  have hev_sos := lossEven_sos_bound θ
  have hr2 : r ^ 2 = ((vx0 θ) ^ 2 + (vx1 θ) ^ 2) * ((my0 θ) ^ 2 + (my1 θ) ^ 2) :=
    Real.sq_sqrt (by positivity)
  set X := (11 / 20 : ℝ) * ((vx0 θ) ^ 2 + (vx1 θ) ^ 2) *
      ((M00 θ) ^ 2 + (M01 θ) ^ 2 + (M10 θ) ^ 2 + (M11 θ) ^ 2)
  set Y := (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2)
  have hXY : X * Y = (253 / 40 : ℝ) * vyMxSq θ * r ^ 2 := by
    rw [hr2]; dsimp only [X, Y, vyMxSq]; ring
  have hev_amgm : (251 / 50 : ℝ) * (1 / 200 : ℝ) * r ≤ lossEven θ := by
    have hZ2 : ((251 / 50 : ℝ) * (1 / 200 : ℝ) * r) ^ 2 ≤ 4 * X * Y := by
      rw [mul_assoc (4 : ℝ) X Y, hXY, hbd]
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    have hZ_le : (251 / 50 : ℝ) * (1 / 200 : ℝ) * r ≤ X + Y :=
      amgm_two (by positivity) (by positivity) (by positivity) hZ2
    linarith
  have ht := barrier_algebra r u hu2 hu_le
  unfold lossPoly
  linarith

private lemma strictly_suboptimal_inside (θ : Parameters 2) (hin : vyMxSq θ ≤ (1 / 200 : ℝ) ^ 2) :
    (79 / 64 : ℝ) < lossPoly θ := by
  set r := Real.sqrt (((vx0 θ) ^ 2 + (vx1 θ) ^ 2) * ((my0 θ) ^ 2 + (my1 θ) ^ 2))
  set d := Real.sqrt (vyMxSq θ)
  set u := Real.sqrt ((r - 1 / 8) ^ 2 + 1 / 64)
  have hd_le : d ≤ 1 / 200 := by
    dsimp only [d]
    have h := Real.sqrt_le_sqrt hin
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 200)] at h
  have hu_ge : (1 / 8 : ℝ) ≤ u := by
    have hu2 : u ^ 2 = (r - 1 / 8) ^ 2 + 1 / 64 := Real.sq_sqrt (by positivity)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith
  have hodd : (79 / 64 : ℝ) + (5 / 2 : ℝ) * (u - d) ^ 2 ≤ lossOdd θ :=
    lossOdd_rank1_lower θ (by linarith)
  have hev : 0 ≤ lossEven θ := by
    have := lossEven_sos_bound θ
    have hnn : 0 ≤ (11 / 20 : ℝ) * ((vx0 θ) ^ 2 + (vx1 θ) ^ 2) *
        ((M00 θ) ^ 2 + (M01 θ) ^ 2 + (M10 θ) ^ 2 + (M11 θ) ^ 2) +
      (23 / 2 : ℝ) * (vy θ) ^ 2 * ((my0 θ) ^ 2 + (my1 θ) ^ 2) := by positivity
    linarith
  unfold lossPoly
  nlinarith

private def thetaGlob : Parameters 2
  | .inl 2 => 1
  | .inr (0, 0) => 1 / 8
  | .inr (1, 1) => 1 / 8
  | _ => 0

private lemma lossPoly_thetaGlob : lossPoly thetaGlob = 79 / 64 := by
  simp [lossPoly, lossOdd, lossEven, thetaGlob, vx0, vx1, vy, M00, M01, M10, M11, my0, my1]

private def thetaSp : Parameters 2
  | .inl 0 => 1 / 2
  | .inr (2, 0) => 1 / 4
  | _ => 0

private lemma lossPoly_thetaSp : lossPoly thetaSp = 163 / 128 := by
  simp [lossPoly, lossOdd, lossEven, thetaSp, vx0, vx1, vy, M00, M01, M10, M11, my0, my1]
  norm_num

private lemma vyMxSq_thetaSp : vyMxSq thetaSp = 0 := by
  simp [vyMxSq, thetaSp, vy, M00, M01, M10, M11]

/-! ### Part 6: Gradient flow monotonicity, IVT trap, and positive Gaussian measure -/

private lemma differentiable_lossPoly : Differentiable ℝ lossPoly := by
  unfold lossPoly lossOdd lossEven vx0 vx1 vy M00 M01 M10 M11 my0 my1
  fun_prop

private lemma continuous_vyMxSq : Continuous vyMxSq := by
  unfold vyMxSq vy M00 M01 M10 M11
  fun_prop

private lemma gradient_flow_antitone {θ₀ : Parameters 2} {θ : ℝ → Parameters 2}
    (hflow : IsGradientFlow lossPoly θ₀ θ) :
    ∀ t : ℝ, 0 ≤ t → lossPoly (θ t) ≤ lossPoly θ₀ := by
  rcases hflow with ⟨h0, hcont, hderiv⟩
  have hcomp_cont : ContinuousOn (fun t => lossPoly (θ t)) (Set.Ici 0) :=
    differentiable_lossPoly.continuous.comp_continuousOn hcont
  have hcomp_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun u => lossPoly (θ u)) (-∑ j : ParameterIndex 2, (gradient lossPoly (θ t) j) ^ 2) t := by
    intro t ht
    rw [interior_Ici] at ht
    have hθd : HasDerivAt θ (fun j => -gradient lossPoly (θ t) j) t :=
      hasDerivAt_pi.mpr (hderiv t ht)
    have hLf : HasFDerivAt lossPoly (fderiv ℝ lossPoly (θ t)) (θ t) :=
      (differentiable_lossPoly (θ t)).hasFDerivAt
    have hcomp : HasDerivAt (fun u => lossPoly (θ u))
        (fderiv ℝ lossPoly (θ t) (fun j => -gradient lossPoly (θ t) j)) t :=
      hLf.comp_hasDerivAt t hθd
    have hval : fderiv ℝ lossPoly (θ t) (fun j => -gradient lossPoly (θ t) j) =
        -∑ j : ParameterIndex 2, (gradient lossPoly (θ t) j) ^ 2 := by
      have hdecomp : (fun j : ParameterIndex 2 => -gradient lossPoly (θ t) j) =
          ∑ j : ParameterIndex 2, (-gradient lossPoly (θ t) j) • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change gradient lossPoly (θ t) j * gradient lossPoly (θ t) j =
        (gradient lossPoly (θ t) j) ^ 2
      ring
    rwa [hval] at hcomp
  have hanti : AntitoneOn (fun t => lossPoly (θ t)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcomp_cont
      (fun t ht => (hcomp_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hcomp_deriv t ht).deriv]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ => sq_nonneg _)
  intro t ht
  have hle : lossPoly (θ t) ≤ lossPoly (θ 0) :=
    hanti (Set.mem_Ici.mpr le_rfl) ht ht
  rwa [h0] at hle

private def trapSet : Set (Parameters 2) :=
  { θ : Parameters 2 | lossPoly θ < 163 / 128 + 1 / 200000 ∧ vyMxSq θ < (1 / 200 : ℝ) ^ 2 }

private lemma trapSet_isOpen : IsOpen trapSet :=
  (isOpen_lt differentiable_lossPoly.continuous continuous_const).inter
    (isOpen_lt continuous_vyMxSq continuous_const)

private lemma trapSet_nonempty : trapSet.Nonempty := by
  refine ⟨thetaSp, ?_, ?_⟩
  · rw [lossPoly_thetaSp]; norm_num
  · rw [vyMxSq_thetaSp]; norm_num

private lemma trapSet_blocks_global_min {θ₀ : Parameters 2} (hθ₀ : θ₀ ∈ trapSet)
    {θ : ℝ → Parameters 2} {θstar : Parameters 2}
    (hflow : IsGradientFlow lossPoly θ₀ θ)
    (hmin : IsGlobalMinimum lossPoly θstar)
    (htend : Tendsto θ atTop (𝓝 θstar)) : False := by
  have hstay : ∀ t : ℝ, 0 ≤ t → vyMxSq (θ t) < (1 / 200 : ℝ) ^ 2 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hcont_g : ContinuousOn (fun u => vyMxSq (θ u)) (Set.Icc 0 t) :=
      continuous_vyMxSq.comp_continuousOn (hflow.2.1.mono Set.Icc_subset_Ici_self)
    have hmem : (1 / 200 : ℝ) ^ 2 ∈ Set.Icc (vyMxSq (θ 0)) (vyMxSq (θ t)) := by
      rw [hflow.1]
      exact ⟨hθ₀.2.le, hge⟩
    obtain ⟨t₁, ht₁, hhit⟩ := intermediate_value_Icc ht hcont_g hmem
    have hbar := barrier_ge (θ t₁) hhit
    have hdec := gradient_flow_antitone hflow t₁ ht₁.1
    linarith [hθ₀.1]
  have hlim_le : vyMxSq θstar ≤ (1 / 200 : ℝ) ^ 2 := by
    have hgtend : Tendsto (fun t => vyMxSq (θ t)) atTop (𝓝 (vyMxSq θstar)) :=
      (continuous_vyMxSq.tendsto θstar).comp htend
    exact le_of_tendsto hgtend (Filter.eventually_atTop.mpr ⟨0, fun t ht => (hstay t ht).le⟩)
  have hsub := strictly_suboptimal_inside θstar hlim_le
  have hle := hmin thetaGlob
  rw [lossPoly_thetaGlob] at hle
  linarith

end

end CSHAI0050Disproof

theorem BR.solution : ¬ (Reserve.EmergingAI.GLAGlobal.Goal) := by
  intro hGoal
  have hae := hGoal 2 1 (by decide) (by decide) (1 / 2) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hloss_eq : Reserve.EmergingAI.GLAGlobal.populationLoss (d := 2) (n := 1) (1 / 2) 1 =
      CSHAI0050Disproof.lossPoly := by
    funext θ
    exact CSHAI0050Disproof.populationLoss_eq_lossPoly θ
  rw [hloss_eq] at hae
  have hmeas_pos : 0 < Reserve.EmergingAI.GLAGlobal.standardGaussian
      (Reserve.EmergingAI.GLAGlobal.ParameterIndex 2) CSHAI0050Disproof.trapSet :=
    CSHAI0050Disproof.trapSet_isOpen.measure_pos _ CSHAI0050Disproof.trapSet_nonempty
  have hnull : Reserve.EmergingAI.GLAGlobal.standardGaussian
      (Reserve.EmergingAI.GLAGlobal.ParameterIndex 2) CSHAI0050Disproof.trapSet = 0 := by
    refine MeasureTheory.measure_mono_null ?_ hae
    intro g hg hprop
    rcases hprop with ⟨θ, θstar, hflow, hmin, htend⟩
    have h1g : (fun j => (1 : ℝ) * g j) = g := by ext j; simp
    rw [h1g] at hflow
    exact CSHAI0050Disproof.trapSet_blocks_global_min hg hflow hmin htend
  exact hmeas_pos.ne' hnull
