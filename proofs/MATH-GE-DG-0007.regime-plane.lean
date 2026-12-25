import Boundless.Problems.Curated.KneserPoulsen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Measure Filter Topology
open scoped Pointwise

namespace KPPlaneProof

noncomputable section

def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

def sigma (u : ℝ) : ℝ := (1 - clamp01 u) ^ 2 * (1 + 2 * clamp01 u)

def rho (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 6 * u * (1 - u)

lemma clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := le_max_left 0 _

lemma clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 := max_le zero_le_one (min_le_left 1 u)

lemma clamp01_mono : Monotone clamp01 :=
  fun _ _ hab => max_le_max_left 0 (min_le_min_left 1 hab)

lemma clamp01_eq_zero {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  simp [clamp01, min_eq_right (hu.trans zero_le_one), hu]

lemma clamp01_eq_one {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  simp [clamp01, min_eq_left hu]

lemma clamp01_eq_self {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp01 u = u := by
  simp [clamp01, min_eq_right h1, h0]

lemma sigma_nonneg (u : ℝ) : 0 ≤ sigma u := by
  have h0 : 0 ≤ clamp01 u := clamp01_nonneg u
  have h1 : clamp01 u ≤ 1 := clamp01_le_one u
  unfold sigma
  have ha : 0 ≤ 1 - clamp01 u := sub_nonneg.mpr h1
  have hb : 0 ≤ 1 + 2 * clamp01 u := by linarith
  positivity

lemma sigma_le_one (u : ℝ) : sigma u ≤ 1 := by
  have h0 : 0 ≤ clamp01 u := clamp01_nonneg u
  have h1 : clamp01 u ≤ 1 := clamp01_le_one u
  unfold sigma
  have hpoly : (1 - clamp01 u) ^ 2 * (1 + 2 * clamp01 u) =
      1 - (clamp01 u) ^ 2 * (3 - 2 * clamp01 u) := by ring
  rw [hpoly]
  have h3 : 0 ≤ (clamp01 u) ^ 2 * (3 - 2 * clamp01 u) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma sigma_antitone : Antitone sigma := by
  intro a b hab
  unfold sigma
  have ha0 : 0 ≤ clamp01 a := clamp01_nonneg a
  have ha1 : clamp01 a ≤ 1 := clamp01_le_one a
  have hb0 : 0 ≤ clamp01 b := clamp01_nonneg b
  have hb1 : clamp01 b ≤ 1 := clamp01_le_one b
  have hle : clamp01 a ≤ clamp01 b := clamp01_mono hab
  have hdiff : (1 - clamp01 a) ^ 2 * (1 + 2 * clamp01 a) -
      (1 - clamp01 b) ^ 2 * (1 + 2 * clamp01 b) =
      (clamp01 b - clamp01 a) * (3 * (clamp01 a + clamp01 b) -
        2 * ((clamp01 a) ^ 2 + clamp01 a * clamp01 b + (clamp01 b) ^ 2)) := by ring
  have hq : 0 ≤ 3 * (clamp01 a + clamp01 b) -
      2 * ((clamp01 a) ^ 2 + clamp01 a * clamp01 b + (clamp01 b) ^ 2) := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hle) hq]

lemma sigma_eq_one {u : ℝ} (hu : u ≤ 0) : sigma u = 1 := by
  simp [sigma, clamp01_eq_zero hu]

lemma sigma_eq_zero {u : ℝ} (hu : 1 ≤ u) : sigma u = 0 := by
  simp [sigma, clamp01_eq_one hu]

lemma sigma_eq_poly {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    sigma u = (1 - u) ^ 2 * (1 + 2 * u) := by
  simp [sigma, clamp01_eq_self h0 h1]

lemma continuous_sigma : Continuous sigma := by
  unfold sigma clamp01
  fun_prop

lemma rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  unfold rho
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2
    nlinarith

lemma rho_le_two (u : ℝ) : rho u ≤ 2 := by
  unfold rho
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    nlinarith [sq_nonneg (u - 1 / 2)]

lemma rho_eq_zero_of_le {u : ℝ} (hu : u ≤ 0) : rho u = 0 := by
  simp [rho, hu]

lemma rho_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ u) : rho u = 0 := by
  unfold rho
  split_ifs with h1
  · linarith
  · rfl

lemma continuous_rho : Continuous rho := by
  have hr : rho = fun u => 6 * clamp01 u * (1 - clamp01 u) := by
    ext u
    rcases le_total u 0 with hu0 | hu0
    · simp [rho_eq_zero_of_le hu0, clamp01_eq_zero hu0]
    · rcases le_total 1 u with hu1 | hu1
      · simp [rho_eq_zero_of_ge hu1, clamp01_eq_one hu1]
      · unfold rho
        split_ifs with ha hb
        · have : u = 0 := le_antisymm ha hu0
          subst this; simp [clamp01_eq_zero le_rfl]
        · have : u = 1 := le_antisymm hu1 hb
          subst this; simp [clamp01_eq_one le_rfl]
        · simp [clamp01_eq_self hu0 hu1]
  rw [hr]
  unfold clamp01
  fun_prop

lemma hasDerivAt_sigma (u : ℝ) : HasDerivAt sigma (-rho u) u := by
  have hp : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (1 - y) ^ 2 * (1 + 2 * y))
      (-(6 * x * (1 - x))) x := by
    intro x
    have ha : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact h1.pow 2
    have hb : HasDerivAt (fun y : ℝ => 1 + 2 * y) (2 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
    convert ha.mul hb using 1
    ring
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hev : sigma =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [eventually_lt_nhds hu0] with y hy
      exact sigma_eq_one hy.le
    rw [rho_eq_zero_of_le hu0.le, neg_zero]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt sigma 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 _ (1 : ℝ)).congr
        (fun y hy => sigma_eq_one hy) (sigma_eq_one le_rfl)
    have hright : HasDerivWithinAt sigma 0 (Set.Ici 0) 0 := by
      have h2 : HasDerivWithinAt (fun y : ℝ => (1 - y) ^ 2 * (1 + 2 * y))
          (-(6 * (0 : ℝ) * (1 - 0))) (Set.Ici 0) 0 := (hp 0).hasDerivWithinAt
      have hr : -(6 * (0 : ℝ) * (1 - 0)) = 0 := by ring
      rw [hr] at h2
      refine h2.congr_of_eventuallyEq ?_ (by simp [sigma_eq_one le_rfl])
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (zero_lt_one' ℝ)),
        self_mem_nhdsWithin] with y hy1 hy0
      exact sigma_eq_poly hy0 hy1.le
    rw [rho_eq_zero_of_le le_rfl, neg_zero]
    exact (hleft.union hright).hasDerivAt (by simp [Set.Iic_union_Ici])
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : sigma =ᶠ[𝓝 u] fun y => (1 - y) ^ 2 * (1 + 2 * y) := by
        filter_upwards [eventually_gt_nhds hu0, eventually_lt_nhds hu1] with y hy0 hy1
        exact sigma_eq_poly hy0.le hy1.le
      have hr : rho u = 6 * u * (1 - u) := by
        unfold rho
        split_ifs with ha hb
        · linarith
        · linarith
        · rfl
      rw [hr]
      exact (hp u).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt sigma 0 (Set.Iic 1) 1 := by
        have h2 : HasDerivWithinAt (fun y : ℝ => (1 - y) ^ 2 * (1 + 2 * y))
            (-(6 * (1 : ℝ) * (1 - 1))) (Set.Iic 1) 1 := (hp 1).hasDerivWithinAt
        have hr : -(6 * (1 : ℝ) * (1 - 1)) = 0 := by ring
        rw [hr] at h2
        refine h2.congr_of_eventuallyEq ?_ (by simp [sigma_eq_zero le_rfl])
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (zero_lt_one' ℝ)),
          self_mem_nhdsWithin] with y hy0 hy1
        exact sigma_eq_poly hy0.le hy1
      have hright : HasDerivWithinAt sigma 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const 1 _ (0 : ℝ)).congr
          (fun y hy => sigma_eq_zero hy) (sigma_eq_zero le_rfl)
      rw [rho_eq_zero_of_ge le_rfl, neg_zero]
      exact (hleft.union hright).hasDerivAt (by simp [Set.Iic_union_Ici])
    · have hev : sigma =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hu1] with y hy
        exact sigma_eq_zero hy.le
      rw [rho_eq_zero_of_ge hu1.le, neg_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

abbrev R4 := Fin 4 → ℝ

def normSq4 (x : R4) : ℝ := ∑ k : Fin 4, (x k) ^ 2

def dot4 (x y : R4) : ℝ := ∑ k : Fin 4, x k * y k

lemma normSq4_nonneg (x : R4) : 0 ≤ normSq4 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def path4 (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : R4
  | 0 => (p 0 + q 0) / 2 + Real.cos (Real.pi * t) * (p 0 - q 0) / 2
  | 1 => (p 1 + q 1) / 2 + Real.cos (Real.pi * t) * (p 1 - q 1) / 2
  | 2 => Real.sin (Real.pi * t) * (p 0 - q 0) / 2
  | 3 => Real.sin (Real.pi * t) * (p 1 - q 1) / 2

def path4Deriv (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : R4
  | 0 => -Real.pi * Real.sin (Real.pi * t) * (p 0 - q 0) / 2
  | 1 => -Real.pi * Real.sin (Real.pi * t) * (p 1 - q 1) / 2
  | 2 => Real.pi * Real.cos (Real.pi * t) * (p 0 - q 0) / 2
  | 3 => Real.pi * Real.cos (Real.pi * t) * (p 1 - q 1) / 2

lemma continuous_path4 (p q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    Continuous (fun t => path4 p q t k) := by
  fin_cases k <;> simp only [path4] <;> fun_prop

lemma continuous_path4Deriv (p q : EuclideanSpace ℝ (Fin 2)) (k : Fin 4) :
    Continuous (fun t => path4Deriv p q t k) := by
  fin_cases k <;> simp only [path4Deriv] <;> fun_prop

lemma hasDerivAt_path4 (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun τ => path4 p q τ k) (path4Deriv p q t k) t := by
  have hpi : HasDerivAt (fun τ => Real.pi * τ) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos : HasDerivAt (fun τ => Real.cos (Real.pi * τ)) (-Real.sin (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hpi
  have hsin : HasDerivAt (fun τ => Real.sin (Real.pi * τ)) (Real.cos (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t hpi
  fin_cases k
  · convert ((hcos.mul_const (p 0 - q 0)).div_const 2).const_add ((p 0 + q 0) / 2) using 1
    · funext τ; simp [path4]
    · simp only [path4Deriv]; ring
  · convert ((hcos.mul_const (p 1 - q 1)).div_const 2).const_add ((p 1 + q 1) / 2) using 1
    · funext τ; simp [path4]
    · simp only [path4Deriv]; ring
  · convert (hsin.mul_const (p 0 - q 0)).div_const 2 using 1
    · funext τ; simp [path4]
    · simp only [path4Deriv]; ring
  · convert (hsin.mul_const (p 1 - q 1)).div_const 2 using 1
    · funext τ; simp [path4]
    · simp only [path4Deriv]; ring

lemma dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    (dist p q) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dot4_path4_deriv_eq (p1 q1 p2 q2 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dot4 (path4 p1 q1 t - path4 p2 q2 t) (path4Deriv p1 q1 t - path4Deriv p2 q2 t) =
      (Real.pi / 4) * Real.sin (Real.pi * t) * ((dist q1 q2) ^ 2 - (dist p1 p2) ^ 2) := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply, path4, path4Deriv, dist_sq_fin2]
  ring

lemma path4_ne_of_ne {p1 q1 p2 q2 : EuclideanSpace ℝ (Fin 2)}
    (hne : ¬(p1 = p2 ∧ q1 = q2)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    path4 p1 q1 t ≠ path4 p2 q2 t := by
  intro heq
  have hsin : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  simp only [path4] at h0 h1 h2 h3
  have hd0 : p1 0 - q1 0 = p2 0 - q2 0 :=
    mul_left_cancel₀ hsin.ne' (by linarith [h2])
  have hd1 : p1 1 - q1 1 = p2 1 - q2 1 :=
    mul_left_cancel₀ hsin.ne' (by linarith [h3])
  have hs0 : p1 0 + q1 0 = p2 0 + q2 0 := by
    rw [hd0] at h0; linarith
  have hs1 : p1 1 + q1 1 = p2 1 + q2 1 := by
    rw [hd1] at h1; linarith
  apply hne
  constructor <;> ext i <;> fin_cases i <;> simp <;> linarith

lemma hyperplane_measure_zero (u : R4) (hu : u ≠ 0) (c : ℝ) :
    volume {x : R4 | dot4 x u = c} = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, u k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  let e : (Fin 3 → ℝ) × ℝ ≃ᵐ R4 :=
    MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm).comp
      Measure.measurePreserving_swap
  have hcont : Continuous (fun x : R4 => dot4 x u) := by
    unfold dot4
    fun_prop
  have hmset : MeasurableSet {x : R4 | dot4 x u = c} :=
    (isClosed_eq hcont continuous_const).measurableSet
  rw [← he.measure_preimage hmset.nullMeasurableSet]
  rw [Measure.prod_apply (hmset.preimage e.measurable)]
  rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmset.preimage e.measurable))]
  refine ae_of_all _ fun t => ?_
  have he_app : ∀ a : ℝ, e (t, a) = k.insertNth (α := fun _ => ℝ) a t := fun _ => rfl
  have hs : Prod.mk t ⁻¹' (e ⁻¹' {x : R4 | dot4 x u = c}) =
      {(c - ∑ j : Fin 3, t j * u (k.succAbove j)) / u k} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, he_app, dot4]
    have hsum : ∑ j : Fin 4, k.insertNth (α := fun _ => ℝ) a t j * u j =
        a * u k + ∑ j : Fin 3, t j * u (k.succAbove j) := by
      simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        k.sum_univ_succAbove (fun j => k.insertNth (α := fun _ => ℝ) a t j * u j)
    rw [hsum]
    constructor <;> intro h
    · field_simp [hk]; linarith
    · rw [h]; field_simp [hk]; ring
  dsimp only
  rw [hs]
  exact measure_singleton _

lemma sphere4_measure_zero (a : R4) (s : ℝ) :
    volume {x : R4 | normSq4 (x - a) = s} = 0 := by
  let aE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 a
  have hp : MeasurePreserving (WithLp.toLp 2 : R4 → EuclideanSpace ℝ (Fin 4)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have heq : {x : R4 | normSq4 (x - a) = s} =
      (WithLp.toLp 2 : R4 → EuclideanSpace ℝ (Fin 4)) ⁻¹'
        {z : EuclideanSpace ℝ (Fin 4) | (dist z aE) ^ 2 = s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, normSq4, aE, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_four, Pi.sub_apply, Real.dist_eq, sq_abs]
  have hm_null : NullMeasurableSet {z : EuclideanSpace ℝ (Fin 4) | (dist z aE) ^ 2 = s} volume :=
    (isClosed_eq ((continuous_id.dist continuous_const).pow 2)
      continuous_const).measurableSet.nullMeasurableSet
  rw [heq, hp.measure_preimage hm_null]
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have : {z : EuclideanSpace ℝ (Fin 4) | (dist z aE) ^ 2 = s} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg (dist z aE)]
    rw [this, measure_empty]
  · have : {z : EuclideanSpace ℝ (Fin 4) | (dist z aE) ^ 2 = 0} = {aE} := by
      ext z; simp [dist_eq_zero]
    rw [this, measure_singleton]
  · have : {z : EuclideanSpace ℝ (Fin 4) | (dist z aE) ^ 2 = s} =
        Metric.closedBall aE (Real.sqrt s) \ Metric.ball aE (Real.sqrt s) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
      constructor
      · intro h
        have hd : dist z aE = Real.sqrt s := by rw [← Real.sqrt_sq dist_nonneg, h]
        exact ⟨hd.le, hd.ge⟩
      · intro ⟨h1, h2⟩
        have hd : dist z aE = Real.sqrt s := le_antisymm h1 h2
        rw [hd, Real.sq_sqrt hs0.le]
    rw [this, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, addHaar_closedBall_eq_addHaar_ball, tsub_self]

lemma sphere2_measure_zero (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    volume {z : EuclideanSpace ℝ (Fin 2) | (dist z c) ^ 2 = s} = 0 := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have : {z : EuclideanSpace ℝ (Fin 2) | (dist z c) ^ 2 = s} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg (dist z c)]
    rw [this, measure_empty]
  · have : {z : EuclideanSpace ℝ (Fin 2) | (dist z c) ^ 2 = 0} = {c} := by
      ext z; simp [dist_eq_zero]
    rw [this, measure_singleton]
  · have : {z : EuclideanSpace ℝ (Fin 2) | (dist z c) ^ 2 = s} =
        Metric.closedBall c (Real.sqrt s) \ Metric.ball c (Real.sqrt s) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
      constructor
      · intro h
        have hd : dist z c = Real.sqrt s := by rw [← Real.sqrt_sq dist_nonneg, h]
        exact ⟨hd.le, hd.ge⟩
      · intro ⟨h1, h2⟩
        have hd : dist z c = Real.sqrt s := le_antisymm h1 h2
        rw [hd, Real.sq_sqrt hs0.le]
    rw [this, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, addHaar_closedBall_eq_addHaar_ball, tsub_self]

lemma insertNth_eq_update (k : Fin 4) (u v : ℝ) (y : Fin 3 → ℝ) :
    Function.update (k.insertNth (α := fun _ => ℝ) u y) k v =
      k.insertNth (α := fun _ => ℝ) v y := by
  ext j
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
    simp

lemma integral_partial_zero (k : Fin 4) (R : ℝ) (hR : 0 ≤ R) (G G' : R4 → ℝ)
    (_hGc : Continuous G) (hG'c : Continuous G')
    (hGsupp : ∀ x, x ∉ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-R) R) → G x = 0)
    (hG'supp : ∀ x, x ∉ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-R) R) → G' x = 0)
    (hderiv : ∀ x, HasDerivAt (fun u => G (Function.update x k u)) (G' x) (x k)) :
    ∫ x : R4, G' x = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) k).symm
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-R) R)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hint : Integrable G' volume := by
    refine hG'c.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact hcomp fun x hx =>
      by_contra fun hx' => hx (hG'supp x hx')
  rw [← he.integral_comp']
  have hint2 : Integrable (fun p : ℝ × (Fin 3 → ℝ) => G' (e p)) (volume.prod volume) :=
    he.integrable_comp_of_integrable hint
  rw [integral_prod_symm _ hint2]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  have hsupp_prod : ∀ u, u ∉ Set.Ioc (-R - 1) (R + 1) → G' (e (u, y)) = 0 := by
    intro u hu
    apply hG'supp
    intro hx
    have hxk := hx k (Set.mem_univ k)
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Set.mem_Icc] at hxk
    exact hu ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  have hzero_l : G (e (-R - 1, y)) = 0 := by
    apply hGsupp
    intro hx
    have hxk := hx k (Set.mem_univ k)
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Set.mem_Icc] at hxk
    linarith [hxk.1]
  have hzero_r : G (e (R + 1, y)) = 0 := by
    apply hGsupp
    intro hx
    have hxk := hx k (Set.mem_univ k)
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Set.mem_Icc] at hxk
    linarith [hxk.2]
  have hderiv_u : ∀ u, HasDerivAt (fun v => G (e (v, y))) (G' (e (u, y))) u := by
    intro u
    have h1 := hderiv (e (u, y))
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [insertNth_eq_update]
  have hint_iv : IntervalIntegrable (fun u => G' (e (u, y))) volume (-R - 1) (R + 1) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine hG'c.comp (continuous_pi fun j => ?_)
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rcases eq_or_ne j k with rfl | hjk
    · simp_rw [Fin.insertNth_apply_same]
      exact continuous_id
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp_rw [Fin.insertNth_apply_succAbove]
      exact continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_u u) hint_iv
  rw [hzero_r, hzero_l, sub_zero] at hftc
  have heq_int : ∫ u : ℝ, G' (e (u, y)) = ∫ u in (-R - 1)..(R + 1), G' (e (u, y)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_prod
  dsimp only
  rw [heq_int]
  exact hftc

def split22 : (Fin 2 → ℝ) × (Fin 2 → ℝ) ≃ᵐ R4 where
  toFun p k := match k with | 0 => p.1 0 | 1 => p.1 1 | 2 => p.2 0 | 3 => p.2 1
  invFun x := (fun i => match i with | 0 => x 0 | 1 => x 1,
    fun i => match i with | 0 => x 2 | 1 => x 3)
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv x := by ext k; fin_cases k <;> rfl
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun k => ?_
    fin_cases k <;> dsimp <;> measurability
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun i => ?_
      fin_cases i <;> exact measurable_pi_apply _
    · refine measurable_pi_iff.mpr fun i => ?_
      fin_cases i <;> exact measurable_pi_apply _

lemma volume_preserving_split22 : MeasurePreserving split22 (volume.prod volume) volume := by
  refine ⟨split22.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : split22 ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i : Fin 2 => if i = 0 then s 0 else s 1)) ×ˢ
        (Set.univ.pi (fun i : Fin 2 => if i = 0 then s 2 else s 3)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
      · exact h 0
      · exact h 1
      · exact h 2
      · exact h 3
    · rintro ⟨h1, h2⟩ k
      fin_cases k
      · exact h1 0
      · exact h1 1
      · exact h2 0
      · exact h2 1
  rw [split22.map_apply, hpre, Measure.prod_prod, volume_pi,
    Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_four]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10]
  ring

def eE2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ R4 :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans split22

lemma volume_preserving_eE2 : MeasurePreserving eE2 (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  exact volume_preserving_split22.comp (h1.prod h1)

lemma normSq4_eE2_sub_zero (z w p q : EuclideanSpace ℝ (Fin 2)) :
    normSq4 (eE2 (z, w) - path4 p q 0) = (dist z p) ^ 2 + (dist w 0) ^ 2 := by
  simp only [normSq4, Fin.sum_univ_four, Pi.sub_apply, dist_sq_fin2, PiLp.zero_apply, sub_zero]
  have hz0 : eE2 (z, w) 0 = z 0 := rfl
  have hz1 : eE2 (z, w) 1 = z 1 := rfl
  have hw0 : eE2 (z, w) 2 = w 0 := rfl
  have hw1 : eE2 (z, w) 3 = w 1 := rfl
  have hp0 : path4 p q 0 0 = p 0 := by simp [path4]; ring
  have hp1 : path4 p q 0 1 = p 1 := by simp [path4]; ring
  have hp2 : path4 p q 0 2 = 0 := by simp [path4]
  have hp3 : path4 p q 0 3 = 0 := by simp [path4]
  rw [hz0, hz1, hw0, hw1, hp0, hp1, hp2, hp3]
  ring

lemma normSq4_eE2_sub_one (z w p q : EuclideanSpace ℝ (Fin 2)) :
    normSq4 (eE2 (z, w) - path4 p q 1) = (dist z q) ^ 2 + (dist w 0) ^ 2 := by
  simp only [normSq4, Fin.sum_univ_four, Pi.sub_apply, dist_sq_fin2, PiLp.zero_apply, sub_zero]
  have hz0 : eE2 (z, w) 0 = z 0 := rfl
  have hz1 : eE2 (z, w) 1 = z 1 := rfl
  have hw0 : eE2 (z, w) 2 = w 0 := rfl
  have hw1 : eE2 (z, w) 3 = w 1 := rfl
  have hq0 : path4 p q 1 0 = q 0 := by simp [path4]; ring
  have hq1 : path4 p q 1 1 = q 1 := by simp [path4]; ring
  have hq2 : path4 p q 1 2 = 0 := by simp [path4]
  have hq3 : path4 p q 1 3 = 0 := by simp [path4]
  rw [hz0, hz1, hw0, hw1, hq0, hq1, hq2, hq3]
  ring

lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma continuous_finset_inf'_real {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs fun i => f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_singleton_self i)
    · have hc : (fun a => (insert i s).inf' hs fun j => f j a) =
          fun a => min (f i a) (s.inf' hs' fun j => f j a) := by
        ext a; exact Finset.inf'_insert hs' _
      rw [hc]
      exact (hf i (Finset.mem_insert_self i s)).min
        (ih hs' fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    have hsum_int : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_real s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, hfun, integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma continuous_curry_left (g : R4 → ℝ → ℝ)
    (hg : Continuous (fun p0 : R4 × ℝ => g p0.1 p0.2)) (t : ℝ) :
    Continuous (fun x : R4 => g x t) :=
  hg.comp' (Continuous.prodMk_left t)

lemma continuous_curry_right (g : R4 → ℝ → ℝ)
    (hg : Continuous (fun p0 : ℝ × R4 => g p0.2 p0.1)) (t : ℝ) :
    Continuous (fun x : R4 => g x t) :=
  hg.comp' (Continuous.prodMk_right t)

section Config

variable {N : ℕ} (r : Fin N → ℝ) (q p : Fin N → EuclideanSpace ℝ (Fin 2))

def f4 (i : Fin N) (x : R4) (t : ℝ) : ℝ :=
  normSq4 (x - path4 (q i) (p i) t) - (r i) ^ 2

def m4 (x : R4) (t : ℝ) : ℝ :=
  if hN : 0 < N then
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    Finset.univ.inf' Finset.univ_nonempty (fun i => f4 r q p i x t)
  else 0

def mDelta (delta : ℝ) (x : R4) (t : ℝ) : ℝ :=
  -delta * Real.log (∑ i : Fin N, Real.exp (-f4 r q p i x t / delta))

def wt (delta : ℝ) (i : Fin N) (x : R4) (t : ℝ) : ℝ :=
  Real.exp (-f4 r q p i x t / delta) / ∑ j : Fin N, Real.exp (-f4 r q p j x t / delta)

def vel (delta : ℝ) (x : R4) (t : ℝ) (k : Fin 4) : ℝ :=
  ∑ j : Fin N, wt r q p delta j x t * path4Deriv (q j) (p j) t k

def qPair (delta : ℝ) (x : R4) (t : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    wt r q p delta i x t * wt r q p delta j x t *
      dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
        (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)

lemma continuous_f4 (i : Fin N) : Continuous (fun (p0 : R4 × ℝ) => f4 r q p i p0.1 p0.2) := by
  unfold f4 normSq4
  refine Continuous.sub (continuous_sum_real Finset.univ
    (fun k (p0 : R4 × ℝ) => (p0.1 k - path4 (q i) (p i) p0.2 k) ^ 2) fun k _ => ?_)
    continuous_const
  exact (((continuous_apply k).comp continuous_fst).sub
    ((continuous_path4 (q i) (p i) k).comp continuous_snd)).pow 2

lemma continuous_m4 [NeZero N] : Continuous (fun (p0 : R4 × ℝ) => m4 r q p p0.1 p0.2) := by
  have hm : (fun (p0 : R4 × ℝ) => m4 r q p p0.1 p0.2) =
      fun p0 => Finset.univ.inf' Finset.univ_nonempty (fun i => f4 r q p i p0.1 p0.2) := by
    ext p0
    simp [m4, NeZero.pos N]
  rw [hm]
  exact continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
    (fun i (p0 : R4 × ℝ) => f4 r q p i p0.1 p0.2) fun i _ => continuous_f4 r q p i

lemma sum_exp_pos [NeZero N] (delta : ℝ) (x : R4) (t : ℝ) :
    0 < ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma wt_nonneg [NeZero N] (delta : ℝ) (i : Fin N) (x : R4) (t : ℝ) :
    0 ≤ wt r q p delta i x t :=
  div_nonneg (Real.exp_nonneg _) (sum_exp_pos r q p delta x t).le

lemma wt_sum_one [NeZero N] (delta : ℝ) (x : R4) (t : ℝ) :
    ∑ i : Fin N, wt r q p delta i x t = 1 := by
  unfold wt
  rw [← Finset.sum_div, div_self (sum_exp_pos r q p delta x t).ne']

lemma wt_le_one [NeZero N] (delta : ℝ) (i : Fin N) (x : R4) (t : ℝ) :
    wt r q p delta i x t ≤ 1 := by
  calc wt r q p delta i x t
      ≤ ∑ j : Fin N, wt r q p delta j x t :=
        Finset.single_le_sum (f := fun j => wt r q p delta j x t)
          (fun j _ => wt_nonneg r q p delta j x t) (Finset.mem_univ i)
    _ = 1 := wt_sum_one r q p delta x t

lemma continuous_mDelta [NeZero N] {delta : ℝ} :
    Continuous (fun (p0 : R4 × ℝ) => mDelta r q p delta p0.1 p0.2) := by
  unfold mDelta
  refine continuous_const.mul (Continuous.log ?_ fun p0 => (sum_exp_pos r q p delta p0.1 p0.2).ne')
  exact continuous_sum_real Finset.univ
    (fun i (p0 : R4 × ℝ) => Real.exp (-f4 r q p i p0.1 p0.2 / delta)) fun i _ =>
      Real.continuous_exp.comp (((continuous_f4 r q p i).neg).div_const delta)

lemma continuous_wt [NeZero N] {delta : ℝ} (i : Fin N) :
    Continuous (fun (p0 : R4 × ℝ) => wt r q p delta i p0.1 p0.2) := by
  unfold wt
  refine Continuous.div ?_ ?_ fun p0 => (sum_exp_pos r q p delta p0.1 p0.2).ne'
  · exact Real.continuous_exp.comp (((continuous_f4 r q p i).neg).div_const delta)
  · exact continuous_sum_real Finset.univ
      (fun j (p0 : R4 × ℝ) => Real.exp (-f4 r q p j p0.1 p0.2 / delta)) fun j _ =>
        Real.continuous_exp.comp (((continuous_f4 r q p j).neg).div_const delta)

lemma m4_eq_inf' [NeZero N] (x : R4) (t : ℝ) :
    m4 r q p x t = Finset.univ.inf' Finset.univ_nonempty (fun i => f4 r q p i x t) := by
  simp [m4, NeZero.pos N]

lemma mDelta_le_m4 [NeZero N] {delta : ℝ} (hd : 0 < delta) (x : R4) (t : ℝ) :
    mDelta r q p delta x t ≤ m4 r q p x t := by
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => f4 r q p i x t)
  rw [← m4_eq_inf'] at hi0
  have hle : Real.exp (-m4 r q p x t / delta) ≤
      ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) := by
    rw [hi0]
    exact Finset.single_le_sum (f := fun i => Real.exp (-f4 r q p i x t / delta))
      (fun i _ => Real.exp_nonneg _) (Finset.mem_univ i0)
  have hlog : -m4 r q p x t / delta ≤
      Real.log (∑ i : Fin N, Real.exp (-f4 r q p i x t / delta)) := by
    rw [← Real.log_exp (-m4 r q p x t / delta)]
    exact Real.log_le_log (Real.exp_pos _) hle
  unfold mDelta
  have hmul := mul_le_mul_of_nonneg_left hlog hd.le
  have hdm : delta * (-m4 r q p x t / delta) = -m4 r q p x t := by field_simp [hd.ne']
  linarith

lemma m4_sub_le_mDelta [NeZero N] {delta : ℝ} (hd : 0 < delta) (x : R4) (t : ℝ) :
    m4 r q p x t - delta * Real.log (N : ℝ) ≤ mDelta r q p delta x t := by
  have hle : ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) ≤
      (N : ℝ) * Real.exp (-m4 r q p x t / delta) := by
    calc ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta)
        ≤ ∑ _i : Fin N, Real.exp (-m4 r q p x t / delta) := by
          refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
          refine div_le_div_of_nonneg_right ?_ hd.le
          rw [m4_eq_inf']
          exact neg_le_neg (Finset.inf'_le (fun j => f4 r q p j x t) (Finset.mem_univ i))
      _ = (N : ℝ) * Real.exp (-m4 r q p x t / delta) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog : Real.log (∑ i : Fin N, Real.exp (-f4 r q p i x t / delta)) ≤
      Real.log (N : ℝ) - m4 r q p x t / delta := by
    calc Real.log (∑ i : Fin N, Real.exp (-f4 r q p i x t / delta))
        ≤ Real.log ((N : ℝ) * Real.exp (-m4 r q p x t / delta)) :=
          Real.log_le_log (sum_exp_pos r q p delta x t) hle
      _ = Real.log (N : ℝ) + (-m4 r q p x t / delta) := by
          rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ = Real.log (N : ℝ) - m4 r q p x t / delta := by ring
  unfold mDelta
  have hmul := mul_le_mul_of_nonneg_left hlog hd.le
  have hdm : delta * (m4 r q p x t / delta) = m4 r q p x t := mul_div_cancel₀ _ hd.ne'
  linarith

def boundC : ℝ :=
  1 + ∑ i : Fin N, (|q i 0| + |q i 1| + |p i 0| + |p i 1| + (r i) ^ 2 + 1)

lemma boundC_nonneg : 0 ≤ boundC r q p := by
  unfold boundC
  refine add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => ?_)
  positivity

lemma path4_coord_le_boundC (i : Fin N) (t : ℝ) (k : Fin 4) :
    |path4 (q i) (p i) t k| ≤ boundC r q p := by
  have hle : |path4 (q i) (p i) t k| ≤ |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 := by
    have hc : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
    fin_cases k <;> simp only [path4]
    · calc |(q i 0 + p i 0) / 2 + Real.cos (Real.pi * t) * (q i 0 - p i 0) / 2|
          ≤ |(q i 0 + p i 0) / 2| + |Real.cos (Real.pi * t) * (q i 0 - p i 0) / 2| := abs_add_le _ _
        _ ≤ (|q i 0| + |p i 0|) / 2 + 1 * (|q i 0| + |p i 0|) / 2 := by
            gcongr
            · rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
            · rw [abs_div, abs_two, abs_mul]; gcongr; exact abs_sub _ _
        _ ≤ |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 := by
            linarith [abs_nonneg (q i 1), abs_nonneg (p i 1)]
    · calc |(q i 1 + p i 1) / 2 + Real.cos (Real.pi * t) * (q i 1 - p i 1) / 2|
          ≤ |(q i 1 + p i 1) / 2| + |Real.cos (Real.pi * t) * (q i 1 - p i 1) / 2| := abs_add_le _ _
        _ ≤ (|q i 1| + |p i 1|) / 2 + 1 * (|q i 1| + |p i 1|) / 2 := by
            gcongr
            · rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
            · rw [abs_div, abs_two, abs_mul]; gcongr; exact abs_sub _ _
        _ ≤ |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 := by
            linarith [abs_nonneg (q i 0), abs_nonneg (p i 0)]
    · calc |Real.sin (Real.pi * t) * (q i 0 - p i 0) / 2|
          = |Real.sin (Real.pi * t)| * |q i 0 - p i 0| / 2 := by rw [abs_div, abs_two, abs_mul]
        _ ≤ 1 * (|q i 0| + |p i 0|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 := by
            linarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
    · calc |Real.sin (Real.pi * t) * (q i 1 - p i 1) / 2|
          = |Real.sin (Real.pi * t)| * |q i 1 - p i 1| / 2 := by rw [abs_div, abs_two, abs_mul]
        _ ≤ 1 * (|q i 1| + |p i 1|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 := by
            linarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
  have hterm : |q i 0| + |q i 1| + |p i 0| + |p i 1| + (r i) ^ 2 + 1 ≤
      ∑ j : Fin N, (|q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1) :=
    Finset.single_le_sum (f := fun j : Fin N =>
      |q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1)
      (fun j _ => by positivity) (Finset.mem_univ i)
  unfold boundC
  linarith [sq_nonneg (r i)]

lemma r_sq_le_boundC (i : Fin N) : (r i) ^ 2 ≤ boundC r q p := by
  have hterm : |q i 0| + |q i 1| + |p i 0| + |p i 1| + (r i) ^ 2 + 1 ≤
      ∑ j : Fin N, (|q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1) :=
    Finset.single_le_sum (f := fun j : Fin N =>
      |q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1)
      (fun j _ => by positivity) (Finset.mem_univ i)
  unfold boundC
  linarith [abs_nonneg (q i 0), abs_nonneg (q i 1), abs_nonneg (p i 0), abs_nonneg (p i 1)]

def boxR (M : ℝ) : ℝ := 2 * boundC r q p + M + 3

lemma boxR_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ boxR r q p M := by
  unfold boxR
  linarith [boundC_nonneg r q p]

lemma m4_ge_outside_box [NeZero N] {M : ℝ} (hM : 0 ≤ M) (x : R4) (t : ℝ)
    (hx : x ∉ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-(boxR r q p M)) (boxR r q p M))) :
    M ≤ m4 r q p x t := by
  have hk : ∃ k : Fin 4, boxR r q p M < |x k| := by
    by_contra h
    push Not at h
    apply hx
    intro k _
    exact abs_le.mp (h k)
  obtain ⟨k, hk⟩ := hk
  rw [m4_eq_inf']
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
  have hc : |path4 (q i) (p i) t k| ≤ boundC r q p := path4_coord_le_boundC r q p i t k
  have hC : 0 ≤ boundC r q p := boundC_nonneg r q p
  have hdiff : boundC r q p + M + 3 ≤ |x k - path4 (q i) (p i) t k| := by
    have := abs_sub_abs_le_abs_sub (x k) (path4 (q i) (p i) t k)
    unfold boxR at hk
    linarith
  have hsq : (boundC r q p + M + 3) ^ 2 ≤ normSq4 (x - path4 (q i) (p i) t) := by
    calc (boundC r q p + M + 3) ^ 2 ≤ |x k - path4 (q i) (p i) t k| ^ 2 := by nlinarith
      _ = (x k - path4 (q i) (p i) t k) ^ 2 := sq_abs _
      _ ≤ ∑ j : Fin 4, (x j - path4 (q i) (p i) t j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 4 => (x j - path4 (q i) (p i) t j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hr : (r i) ^ 2 ≤ boundC r q p := r_sq_le_boundC r q p i
  unfold f4
  nlinarith

lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hf : f = g) (hf' : f' = g') : HasDerivAt g g' x := by
  subst hf hf'
  exact h

lemma hasDerivAt_f4_t (i : Fin N) (x : R4) (t : ℝ) :
    HasDerivAt (fun τ => f4 r q p i x τ)
      (-2 * dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) t := by
  have hcoord : ∀ k : Fin 4, HasDerivAt (fun τ => (x k - path4 (q i) (p i) τ k) ^ 2)
      (2 * (x k - path4 (q i) (p i) t k) * (-path4Deriv (q i) (p i) t k)) t := by
    intro k
    refine hasDerivAt_eq (((hasDerivAt_path4 (q i) (p i) t k).const_sub (x k)).fun_pow 2)
      rfl ?_
    norm_num
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hcoord k
  have hsub := hsum.sub_const ((r i) ^ 2)
  refine hasDerivAt_eq hsub rfl ?_
  simp only [dot4, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma hasDerivAt_f4_x (i : Fin N) (x : R4) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun u => f4 r q p i (Function.update x k u) t)
      (2 * (x k - path4 (q i) (p i) t k)) (x k) := by
  have hcoord : ∀ j : Fin 4, HasDerivAt
      (fun u => (Function.update x k u j - path4 (q i) (p i) t j) ^ 2)
      (if j = k then 2 * (x k - path4 (q i) (p i) t k) else 0) (x k) := by
    intro j
    rcases eq_or_ne j k with rfl | hjk
    · have hj : (fun u => (Function.update x j u j - path4 (q i) (p i) t j) ^ 2) =
          fun u => (u - path4 (q i) (p i) t j) ^ 2 := by
        funext u; simp
      have hite : (if j = j then 2 * (x j - path4 (q i) (p i) t j) else 0) =
          2 * (x j - path4 (q i) (p i) t j) := by simp
      rw [hj, hite]
      refine hasDerivAt_eq (((hasDerivAt_id (x j)).sub_const (path4 (q i) (p i) t j)).fun_pow 2)
        (funext fun u => rfl) ?_
      norm_num
    · have hj : (fun u => (Function.update x k u j - path4 (q i) (p i) t j) ^ 2) =
          fun _ => (x j - path4 (q i) (p i) t j) ^ 2 := by
        funext u; simp [Function.update_of_ne hjk]
      have hite : (if j = k then 2 * (x k - path4 (q i) (p i) t k) else 0) = 0 := by simp [hjk]
      rw [hj, hite]
      exact hasDerivAt_const (x k) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hcoord j
  have hsub := hsum.sub_const ((r i) ^ 2)
  refine hasDerivAt_eq hsub rfl ?_
  simp

lemma hasDerivAt_mDelta_t [NeZero N] {delta : ℝ} (hd : 0 < delta) (x : R4) (t : ℝ) :
    HasDerivAt (fun τ => mDelta r q p delta x τ)
      (-2 * ∑ i : Fin N, wt r q p delta i x t *
        dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) t := by
  have hexp : ∀ i : Fin N, HasDerivAt (fun τ => Real.exp (-f4 r q p i x τ / delta))
      (Real.exp (-f4 r q p i x t / delta) *
        (-(-2 * dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) / delta)) t := by
    intro i
    exact ((hasDerivAt_f4_t r q p i x t).neg.div_const delta).exp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hexp i
  have hlog := hsum.log (sum_exp_pos r q p delta x t).ne'
  have hmul := hlog.const_mul (-delta)
  refine hasDerivAt_eq hmul rfl ?_
  have hS : ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) ≠ 0 :=
    (sum_exp_pos r q p delta x t).ne'
  rw [Finset.sum_div, Finset.mul_sum]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wt]
  field_simp [hd.ne', hS]

lemma hasDerivAt_mDelta_x [NeZero N] {delta : ℝ} (hd : 0 < delta) (x : R4) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun u => mDelta r q p delta (Function.update x k u) t)
      (2 * ∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) (x k) := by
  have hexp : ∀ i : Fin N, HasDerivAt
      (fun u => Real.exp (-f4 r q p i (Function.update x k u) t / delta))
      (Real.exp (-f4 r q p i x t / delta) *
        (-(2 * (x k - path4 (q i) (p i) t k)) / delta)) (x k) := by
    intro i
    have h1 := ((hasDerivAt_f4_x r q p i x t k).neg.div_const delta).exp
    simpa [Function.update_eq_self] using h1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hexp i
  have hsum_val : (∑ i : Fin N, Real.exp (-f4 r q p i (Function.update x k (x k)) t / delta)) =
      ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) := by
    simp [Function.update_eq_self]
  have hlog := hsum.log (by rw [hsum_val]; exact (sum_exp_pos r q p delta x t).ne')
  have hmul := hlog.const_mul (-delta)
  refine hasDerivAt_eq hmul rfl ?_
  have hS : ∑ i : Fin N, Real.exp (-f4 r q p i x t / delta) ≠ 0 :=
    (sum_exp_pos r q p delta x t).ne'
  rw [hsum_val, Finset.sum_div, Finset.mul_sum]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wt]
  field_simp [hd.ne', hS]

lemma hasDerivAt_wt_x [NeZero N] {delta : ℝ} (hd : 0 < delta) (j : Fin N) (x : R4) (t : ℝ)
    (k : Fin 4) :
    HasDerivAt (fun u => wt r q p delta j (Function.update x k u) t)
      (-(2 / delta) * wt r q p delta j x t *
        ∑ m : Fin N, wt r q p delta m x t * (path4 (q m) (p m) t k - path4 (q j) (p j) t k))
      (x k) := by
  have hnum : HasDerivAt (fun u => Real.exp (-f4 r q p j (Function.update x k u) t / delta))
      (Real.exp (-f4 r q p j x t / delta) *
        (-(2 * (x k - path4 (q j) (p j) t k)) / delta)) (x k) := by
    have h1 := ((hasDerivAt_f4_x r q p j x t k).neg.div_const delta).exp
    simpa [Function.update_eq_self] using h1
  have hexp : ∀ m : Fin N, HasDerivAt
      (fun u => Real.exp (-f4 r q p m (Function.update x k u) t / delta))
      (Real.exp (-f4 r q p m x t / delta) *
        (-(2 * (x k - path4 (q m) (p m) t k)) / delta)) (x k) := by
    intro m
    have h1 := ((hasDerivAt_f4_x r q p m x t k).neg.div_const delta).exp
    simpa [Function.update_eq_self] using h1
  have hden := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hexp m
  have hden_val : (∑ m : Fin N, Real.exp (-f4 r q p m (Function.update x k (x k)) t / delta)) =
      ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) := by
    simp [Function.update_eq_self]
  have hdiv := hnum.div hden (by rw [hden_val]; exact (sum_exp_pos r q p delta x t).ne')
  refine hasDerivAt_eq hdiv (funext fun u => rfl) ?_
  simp only [wt, Function.update_eq_self]
  set S := ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta)
  have hS : S ≠ 0 := (sum_exp_pos r q p delta x t).ne'
  have hw1 : ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) / S = 1 := by
    rw [← Finset.sum_div, div_self hS]
  have hid : (∑ m : Fin N, (Real.exp (-f4 r q p m x t / delta) / S) *
      (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) =
      (∑ m : Fin N, (Real.exp (-f4 r q p m x t / delta) / S) * path4 (q m) (p m) t k) -
        path4 (q j) (p j) t k := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hid2 : (∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) *
      (-(2 * (x k - path4 (q m) (p m) t k)) / delta)) =
      -(2 / delta) * (x k * S - ∑ m : Fin N,
        Real.exp (-f4 r q p m x t / delta) * path4 (q m) (p m) t k) := by
    have hS1 : x k * S = ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) * x k := by
      rw [← Finset.sum_mul, mul_comm]
    rw [hS1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp [hd.ne']
  have hsum_eq : (∑ m : Fin N, (Real.exp (-f4 r q p m x t / delta) / S) *
      path4 (q m) (p m) t k) =
      (∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) * path4 (q m) (p m) t k) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hid, hid2, hsum_eq]
  field_simp [hd.ne', hS]
  ring

lemma qPair_identity [NeZero N] {delta eps s' : ℝ} (x : R4) (t : ℝ) :
    let u := (mDelta r q p delta x t - s') / eps
    let dtSigma := (2 / eps) * rho u *
      ∑ i : Fin N, wt r q p delta i x t *
        dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)
    let dxTerm := ∑ k : Fin 4, (-(2 / eps) * rho u *
      (∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) *
        vel r q p delta x t k +
      sigma u * ∑ j : Fin N, (-(2 / delta) * wt r q p delta j x t *
        ∑ m : Fin N, wt r q p delta m x t *
          (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) *
        path4Deriv (q j) (p j) t k)
    dtSigma + dxTerm =
      (1 / delta) * sigma u * qPair r q p delta x t -
      (1 / eps) * rho u * qPair r q p delta x t := by
  intro u dtSigma dxTerm
  have hw1 : ∑ i : Fin N, wt r q p delta i x t = 1 := wt_sum_one r q p delta x t
  have hpart1 : dtSigma + ∑ k : Fin 4, (-(2 / eps) * rho u *
      (∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) *
        vel r q p delta x t k) = -(1 / eps) * rho u * qPair r q p delta x t := by
    have hA : dtSigma = (2 / eps) * rho u *
        ∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t) := by
      dsimp [dtSigma]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsj : (∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) =
          wt r q p delta i x t * (∑ j : Fin N, wt r q p delta j x t) *
            dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
      rw [hsj, hw1, mul_one]
    have hB : (∑ k : Fin 4, (-(2 / eps) * rho u *
        (∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) *
          vel r q p delta x t k)) = -(2 / eps) * rho u *
        ∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q j) (p j) t) := by
      simp only [vel, dot4]
      have hterm : ∀ k : Fin 4,
          (-(2 / eps) * rho u *
            ∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) *
            (∑ j : Fin N, wt r q p delta j x t * path4Deriv (q j) (p j) t k) =
          ∑ i : Fin N, ∑ j : Fin N, -(2 / eps) * rho u *
            (wt r q p delta i x t * wt r q p delta j x t *
              ((x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k)) := by
        intro k
        have h1 : (-(2 / eps) * rho u *
            ∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) =
            ∑ i : Fin N, -(2 / eps) * rho u *
              (wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) :=
          Finset.mul_sum _ _ _
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : (-(2 / eps) * rho u *
          (wt r q p delta i x t * wt r q p delta j x t *
            ∑ k : Fin 4, (x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k)) =
          ∑ k : Fin 4, -(2 / eps) * rho u * (wt r q p delta i x t * wt r q p delta j x t *
            ((x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k)) := by
        calc -(2 / eps) * rho u *
              (wt r q p delta i x t * wt r q p delta j x t *
                ∑ k : Fin 4, (x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k)
            = -(2 / eps) * rho u * ∑ k : Fin 4, wt r q p delta i x t * wt r q p delta j x t *
                ((x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k) := by
              rw [Finset.mul_sum]
          _ = ∑ k : Fin 4, -(2 / eps) * rho u * (wt r q p delta i x t * wt r q p delta j x t *
                ((x - path4 (q i) (p i) t) k * path4Deriv (q j) (p j) t k)) := by
              rw [Finset.mul_sum]
      rw [h3]
    have hsym : (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
        dot4 (x - path4 (q i) (p i) t)
          (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)) =
        -(1 / 2) * qPair r q p delta x t := by
      have hadd : 2 * (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t)
            (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)) =
          -qPair r q p delta x t := by
        conv_lhs =>
          rw [two_mul]
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        unfold qPair
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [dot4, Pi.sub_apply, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hdiff : (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
        dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) -
        (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q j) (p j) t)) =
        ∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t)
            (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dot4, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hA, hB]
    have hcomb : (2 / eps) * rho u *
        (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) +
        -(2 / eps) * rho u *
        (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
          dot4 (x - path4 (q i) (p i) t) (path4Deriv (q j) (p j) t)) =
        (2 / eps) * rho u *
          ((∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
            dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)) -
          (∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t *
            dot4 (x - path4 (q i) (p i) t) (path4Deriv (q j) (p j) t))) := by ring
    rw [hcomb, hdiff, hsym]
    ring
  have hpart2 : (∑ k : Fin 4, sigma u * ∑ j : Fin N, (-(2 / delta) * wt r q p delta j x t *
      ∑ m : Fin N, wt r q p delta m x t *
        (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) *
      path4Deriv (q j) (p j) t k) = (1 / delta) * sigma u * qPair r q p delta x t := by
    have hsym2 : (∑ j : Fin N, ∑ m : Fin N, wt r q p delta j x t * wt r q p delta m x t *
        dot4 (path4 (q m) (p m) t - path4 (q j) (p j) t) (path4Deriv (q j) (p j) t)) =
        -(1 / 2) * qPair r q p delta x t := by
      have hadd : 2 * (∑ j : Fin N, ∑ m : Fin N, wt r q p delta j x t * wt r q p delta m x t *
          dot4 (path4 (q m) (p m) t - path4 (q j) (p j) t) (path4Deriv (q j) (p j) t)) =
          -qPair r q p delta x t := by
        conv_lhs =>
          rw [two_mul]
          arg 2
          rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        unfold qPair
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [dot4, Pi.sub_apply, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hre : (∑ k : Fin 4, sigma u * ∑ j : Fin N, (-(2 / delta) * wt r q p delta j x t *
        ∑ m : Fin N, wt r q p delta m x t *
          (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) *
        path4Deriv (q j) (p j) t k) = -(2 / delta) * sigma u *
        ∑ j : Fin N, ∑ m : Fin N, wt r q p delta j x t * wt r q p delta m x t *
          dot4 (path4 (q m) (p m) t - path4 (q j) (p j) t) (path4Deriv (q j) (p j) t) := by
      simp only [dot4, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hre, hsym2]
    ring
  dsimp [dxTerm]
  rw [Finset.sum_add_distrib]
  linarith

lemma qPair_nonneg [NeZero N] (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    (delta : ℝ) (x : R4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ qPair r q p delta x t := by
  unfold qPair
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [dot4_path4_deriv_eq]
  have hw : 0 ≤ wt r q p delta i x t * wt r q p delta j x t :=
    mul_nonneg (wt_nonneg r q p delta i x t) (wt_nonneg r q p delta j x t)
  have hsin : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
      (by nlinarith [Real.pi_pos])
  have hdist : 0 ≤ (dist (p i) (p j)) ^ 2 - (dist (q i) (q j)) ^ 2 := by
    have := hexp i j
    nlinarith [dist_nonneg (x := q i) (y := q j)]
  positivity

def phiDelta (delta eps s' t : ℝ) : ℝ :=
  ∫ x : R4, sigma ((mDelta r q p delta x t - s') / eps)

def phiEps (eps s' t : ℝ) : ℝ :=
  ∫ x : R4, sigma ((m4 r q p x t - s') / eps)

def dtTerm (delta eps s' : ℝ) (x : R4) (t : ℝ) : ℝ :=
  (2 / eps) * rho ((mDelta r q p delta x t - s') / eps) *
    ∑ i : Fin N, wt r q p delta i x t *
      dot4 (x - path4 (q i) (p i) t) (path4Deriv (q i) (p i) t)

def divTerm (delta eps s' : ℝ) (x : R4) (t : ℝ) (k : Fin 4) : ℝ :=
  -(2 / eps) * rho ((mDelta r q p delta x t - s') / eps) *
    (∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) *
      vel r q p delta x t k +
    sigma ((mDelta r q p delta x t - s') / eps) *
      ∑ j : Fin N, (-(2 / delta) * wt r q p delta j x t *
        ∑ m : Fin N, wt r q p delta m x t *
          (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) *
        path4Deriv (q j) (p j) t k

lemma continuous_dtTerm [NeZero N] (delta eps s' : ℝ) :
    Continuous (fun (p0 : ℝ × R4) => dtTerm r q p delta eps s' p0.2 p0.1) := by
  have hm : Continuous (fun p0 : ℝ × R4 => (mDelta r q p delta p0.2 p0.1 - s') / eps) :=
    (((continuous_mDelta r q p).comp continuous_swap).sub continuous_const).div_const eps
  have hdot : ∀ i : Fin N, Continuous (fun p0 : ℝ × R4 =>
      ∑ k : Fin 4, (p0.2 k - path4 (q i) (p i) p0.1 k) * path4Deriv (q i) (p i) p0.1 k) :=
    fun i => continuous_sum_real Finset.univ (fun k (p0 : ℝ × R4) =>
      (p0.2 k - path4 (q i) (p i) p0.1 k) * path4Deriv (q i) (p i) p0.1 k) fun k _ =>
      Continuous.mul (((continuous_apply k).comp continuous_snd).sub
        ((continuous_path4 (q i) (p i) k).comp continuous_fst))
        ((continuous_path4Deriv (q i) (p i) k).comp continuous_fst)
  have hterm : ∀ i : Fin N, Continuous (fun p0 : ℝ × R4 =>
      wt r q p delta i p0.2 p0.1 *
        ∑ k : Fin 4, (p0.2 k - path4 (q i) (p i) p0.1 k) * path4Deriv (q i) (p i) p0.1 k) :=
    fun i => ((continuous_wt r q p i).comp continuous_swap).mul (hdot i)
  have hsum : Continuous (fun p0 : ℝ × R4 =>
      ∑ i : Fin N, wt r q p delta i p0.2 p0.1 *
        ∑ k : Fin 4, (p0.2 k - path4 (q i) (p i) p0.1 k) * path4Deriv (q i) (p i) p0.1 k) :=
    continuous_sum_real Finset.univ (fun i (p0 : ℝ × R4) =>
      wt r q p delta i p0.2 p0.1 *
        ∑ k : Fin 4, (p0.2 k - path4 (q i) (p i) p0.1 k) * path4Deriv (q i) (p i) p0.1 k)
      fun i _ => hterm i
  unfold dtTerm dot4
  exact (continuous_const.mul (continuous_rho.comp hm)).mul hsum

lemma continuous_divTerm_part1 [NeZero N] (delta eps s' : ℝ) (k : Fin 4) :
    Continuous (fun p0 : ℝ × R4 =>
      -(2 / eps) * rho ((mDelta r q p delta p0.2 p0.1 - s') / eps) *
        (∑ i : Fin N, wt r q p delta i p0.2 p0.1 *
          (p0.2 k - path4 (q i) (p i) p0.1 k)) *
        (∑ j : Fin N, wt r q p delta j p0.2 p0.1 * path4Deriv (q j) (p j) p0.1 k)) := by
  have hm : Continuous (fun p0 : ℝ × R4 => (mDelta r q p delta p0.2 p0.1 - s') / eps) :=
    (((continuous_mDelta r q p).comp continuous_swap).sub continuous_const).div_const eps
  have hwt1 : Continuous (fun p0 : ℝ × R4 =>
      ∑ i : Fin N, wt r q p delta i p0.2 p0.1 * (p0.2 k - path4 (q i) (p i) p0.1 k)) :=
    continuous_sum_real Finset.univ (fun i (p0 : ℝ × R4) =>
      wt r q p delta i p0.2 p0.1 * (p0.2 k - path4 (q i) (p i) p0.1 k)) fun i _ =>
      ((continuous_wt r q p i).comp continuous_swap).mul
        (((continuous_apply k).comp continuous_snd).sub
          ((continuous_path4 (q i) (p i) k).comp continuous_fst))
  have hwt2 : Continuous (fun p0 : ℝ × R4 =>
      ∑ j : Fin N, wt r q p delta j p0.2 p0.1 * path4Deriv (q j) (p j) p0.1 k) :=
    continuous_sum_real Finset.univ (fun j (p0 : ℝ × R4) =>
      wt r q p delta j p0.2 p0.1 * path4Deriv (q j) (p j) p0.1 k) fun j _ =>
      ((continuous_wt r q p j).comp continuous_swap).mul
        ((continuous_path4Deriv (q j) (p j) k).comp continuous_fst)
  exact ((continuous_const.mul (continuous_rho.comp hm)).mul hwt1).mul hwt2

lemma continuous_divTerm_part2 [NeZero N] (delta eps s' : ℝ) (k : Fin 4) :
    Continuous (fun p0 : ℝ × R4 =>
      sigma ((mDelta r q p delta p0.2 p0.1 - s') / eps) *
        ∑ j : Fin N, (-(2 / delta) * wt r q p delta j p0.2 p0.1 *
          ∑ m : Fin N, wt r q p delta m p0.2 p0.1 *
            (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) *
          path4Deriv (q j) (p j) p0.1 k) := by
  have hm : Continuous (fun p0 : ℝ × R4 => (mDelta r q p delta p0.2 p0.1 - s') / eps) :=
    (((continuous_mDelta r q p).comp continuous_swap).sub continuous_const).div_const eps
  have hterm : ∀ j : Fin N, Continuous (fun p0 : ℝ × R4 =>
      (-(2 / delta) * wt r q p delta j p0.2 p0.1 *
        ∑ m : Fin N, wt r q p delta m p0.2 p0.1 *
          (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) *
        path4Deriv (q j) (p j) p0.1 k) := by
    intro j
    have hinner : Continuous (fun p0 : ℝ × R4 =>
        ∑ m : Fin N, wt r q p delta m p0.2 p0.1 *
          (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) :=
      continuous_sum_real Finset.univ (fun m (p0 : ℝ × R4) =>
        wt r q p delta m p0.2 p0.1 *
          (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) fun m _ =>
        ((continuous_wt r q p m).comp continuous_swap).mul
          (((continuous_path4 (q m) (p m) k).comp continuous_fst).sub
            ((continuous_path4 (q j) (p j) k).comp continuous_fst))
    exact ((continuous_const.mul ((continuous_wt r q p j).comp continuous_swap)).mul
      hinner).mul ((continuous_path4Deriv (q j) (p j) k).comp continuous_fst)
  have hsum : Continuous (fun p0 : ℝ × R4 =>
      ∑ j : Fin N, (-(2 / delta) * wt r q p delta j p0.2 p0.1 *
        ∑ m : Fin N, wt r q p delta m p0.2 p0.1 *
          (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) *
        path4Deriv (q j) (p j) p0.1 k) :=
    continuous_sum_real Finset.univ
      (fun j (p0 : ℝ × R4) => (-(2 / delta) * wt r q p delta j p0.2 p0.1 *
        ∑ m : Fin N, wt r q p delta m p0.2 p0.1 *
          (path4 (q m) (p m) p0.1 k - path4 (q j) (p j) p0.1 k)) *
        path4Deriv (q j) (p j) p0.1 k)
      fun j _ => hterm j
  exact (continuous_sigma.comp hm).mul hsum

lemma continuous_divTerm [NeZero N] (delta eps s' : ℝ) (k : Fin 4) :
    Continuous (fun (p0 : ℝ × R4) => divTerm r q p delta eps s' p0.2 p0.1 k) := by
  unfold divTerm vel
  exact (continuous_divTerm_part1 r q p delta eps s' k).add
    (continuous_divTerm_part2 r q p delta eps s' k)

lemma continuous_qPair [NeZero N] (delta : ℝ) :
    Continuous (fun (p0 : ℝ × R4) => qPair r q p delta p0.2 p0.1) := by
  have hdot : ∀ i j : Fin N, Continuous (fun p0 : ℝ × R4 =>
      ∑ k : Fin 4, (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
        (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k)) :=
    fun i j => continuous_sum_real Finset.univ (fun k (p0 : ℝ × R4) =>
      (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
        (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k)) fun k _ =>
      Continuous.mul
        (((continuous_path4 (q i) (p i) k).comp continuous_fst).sub
          ((continuous_path4 (q j) (p j) k).comp continuous_fst))
        (((continuous_path4Deriv (q i) (p i) k).comp continuous_fst).sub
          ((continuous_path4Deriv (q j) (p j) k).comp continuous_fst))
  have hterm : ∀ i j : Fin N, Continuous (fun p0 : ℝ × R4 =>
      wt r q p delta i p0.2 p0.1 * wt r q p delta j p0.2 p0.1 *
        ∑ k : Fin 4, (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
          (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k)) :=
    fun i j => (((continuous_wt r q p i).comp continuous_swap).mul
      ((continuous_wt r q p j).comp continuous_swap)).mul (hdot i j)
  have hinner : ∀ i : Fin N, Continuous (fun p0 : ℝ × R4 =>
      ∑ j : Fin N, wt r q p delta i p0.2 p0.1 * wt r q p delta j p0.2 p0.1 *
        ∑ k : Fin 4, (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
          (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k)) :=
    fun i => continuous_sum_real Finset.univ (fun j (p0 : ℝ × R4) =>
      wt r q p delta i p0.2 p0.1 * wt r q p delta j p0.2 p0.1 *
        ∑ k : Fin 4, (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
          (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k))
      fun j _ => hterm i j
  unfold qPair dot4
  exact continuous_sum_real Finset.univ (fun i (p0 : ℝ × R4) =>
    ∑ j : Fin N, wt r q p delta i p0.2 p0.1 * wt r q p delta j p0.2 p0.1 *
      ∑ k : Fin 4, (path4 (q i) (p i) p0.1 k - path4 (q j) (p j) p0.1 k) *
        (path4Deriv (q i) (p i) p0.1 k - path4Deriv (q j) (p j) p0.1 k))
    fun i _ => hinner i

lemma continuous_m4_x [NeZero N] (t : ℝ) :
    Continuous (fun x : R4 => m4 r q p x t) :=
  continuous_curry_left (m4 r q p) (continuous_m4 r q p) t

lemma continuous_mDelta_x [NeZero N] (delta t : ℝ) :
    Continuous (fun x : R4 => mDelta r q p delta x t) :=
  continuous_curry_left (mDelta r q p delta) (continuous_mDelta r q p) t

lemma continuous_wt_x [NeZero N] (delta : ℝ) (i : Fin N) (t : ℝ) :
    Continuous (fun x : R4 => wt r q p delta i x t) :=
  continuous_curry_left (fun x τ => wt r q p delta i x τ) (continuous_wt r q p i) t

lemma continuous_dtTerm_x [NeZero N] (delta eps s' t : ℝ) :
    Continuous (fun x : R4 => dtTerm r q p delta eps s' x t) :=
  continuous_curry_right (dtTerm r q p delta eps s') (continuous_dtTerm r q p delta eps s') t

lemma continuous_divTerm_x [NeZero N] (delta eps s' t : ℝ) (k : Fin 4) :
    Continuous (fun x : R4 => divTerm r q p delta eps s' x t k) :=
  continuous_curry_right (fun x τ => divTerm r q p delta eps s' x τ k)
    (continuous_divTerm r q p delta eps s' k) t

lemma outside_box_ge_one [NeZero N] {s eps delta s' : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs1 : s' ≤ s)
    (x : R4) (t : ℝ)
    (hx : x ∉ Set.pi Set.univ (fun _ : Fin 4 =>
      Set.Icc (-(boxR r q p (s + eps + Real.log (N : ℝ) + 1)))
        (boxR r q p (s + eps + Real.log (N : ℝ) + 1)))) :
    1 ≤ (mDelta r q p delta x t - s') / eps := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hM : 0 ≤ s + eps + Real.log (N : ℝ) + 1 :=
    add_nonneg (add_nonneg (add_nonneg hs.le he.le) (Real.log_nonneg hN1)) zero_le_one
  have hm4 := m4_ge_outside_box r q p hM x t hx
  have hmd := m4_sub_le_mDelta r q p hd x t
  have hdlog : delta * Real.log (N : ℝ) ≤ Real.log (N : ℝ) :=
    mul_le_of_le_one_left (Real.log_nonneg hN1) hd1
  rw [le_div_iff₀ he]
  linarith

lemma hasDerivAt_sigma_t [NeZero N] {delta eps s' : ℝ} (hd : 0 < delta) (_he : 0 < eps)
    (x : R4) (t : ℝ) :
    HasDerivAt (fun τ => sigma ((mDelta r q p delta x τ - s') / eps))
      (dtTerm r q p delta eps s' x t) t := by
  have h1 := ((hasDerivAt_mDelta_t r q p hd x t).sub_const s').div_const eps
  have h2 := (hasDerivAt_sigma ((mDelta r q p delta x t - s') / eps)).comp t h1
  refine hasDerivAt_eq h2 (funext fun _ => rfl) ?_
  unfold dtTerm
  ring

lemma hasDerivAt_sigma_vel_x [NeZero N] {delta eps s' : ℝ} (hd : 0 < delta) (_he : 0 < eps)
    (x : R4) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun u => sigma ((mDelta r q p delta (Function.update x k u) t - s') / eps) *
      vel r q p delta (Function.update x k u) t k)
      (divTerm r q p delta eps s' x t k) (x k) := by
  have hmd : HasDerivAt
      (fun u => (mDelta r q p delta (Function.update x k u) t - s') / eps)
      ((2 * ∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) / eps) (x k) :=
    ((hasDerivAt_mDelta_x r q p hd x t k).sub_const s').div_const eps
  have hs0 : HasDerivAt sigma
      (-rho ((mDelta r q p delta (Function.update x k (x k)) t - s') / eps))
      ((mDelta r q p delta (Function.update x k (x k)) t - s') / eps) :=
    hasDerivAt_sigma _
  have hs1 : HasDerivAt (fun u => sigma ((mDelta r q p delta (Function.update x k u) t - s') / eps))
      (-(2 / eps) * rho ((mDelta r q p delta x t - s') / eps) *
        ∑ i : Fin N, wt r q p delta i x t * (x k - path4 (q i) (p i) t k)) (x k) := by
    refine hasDerivAt_eq (hs0.comp (x k) hmd) (funext fun _ => rfl) ?_
    simp only [Function.update_eq_self]
    ring
  have hv1 : HasDerivAt (fun u => vel r q p delta (Function.update x k u) t k)
      (∑ j : Fin N, (-(2 / delta) * wt r q p delta j x t *
        ∑ m : Fin N, wt r q p delta m x t *
          (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) * path4Deriv (q j) (p j) t k)
      (x k) := by
    have hterm : ∀ j : Fin N, HasDerivAt
        (fun u => wt r q p delta j (Function.update x k u) t * path4Deriv (q j) (p j) t k)
        ((-(2 / delta) * wt r q p delta j x t *
          ∑ m : Fin N, wt r q p delta m x t *
            (path4 (q m) (p m) t k - path4 (q j) (p j) t k)) * path4Deriv (q j) (p j) t k)
        (x k) := fun j => (hasDerivAt_wt_x r q p hd j x t k).mul_const (path4Deriv (q j) (p j) t k)
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  refine hasDerivAt_eq (hs1.mul hv1) (funext fun _ => rfl) ?_
  simp only [Function.update_eq_self, divTerm, vel]

lemma phiDelta_sub_eq_dt [NeZero N] {s eps delta a b s' : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs1 : s' ≤ s) (hab : a ≤ b) :
    phiDelta r q p delta eps s' b - phiDelta r q p delta eps s' a =
      ∫ t in a..b, ∫ x : R4, dtTerm r q p delta eps s' x t := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  have hsupp_sig : ∀ t x, x ∉ box4 →
      sigma ((mDelta r q p delta x t - s') / eps) = 0 := fun t x hx =>
    sigma_eq_zero (outside_box_ge_one r q p hs he hd hd1 hs1 x t hx)
  have hsupp_dt : ∀ t x, x ∉ box4 → dtTerm r q p delta eps s' x t = 0 := by
    intro t x hx
    simp [dtTerm, rho_eq_zero_of_ge (outside_box_ge_one r q p hs he hd hd1 hs1 x t hx)]
  have hint_sig : ∀ t, Integrable (fun x : R4 => sigma ((mDelta r q p delta x t - s') / eps)) := by
    intro t
    refine (continuous_sigma.comp
      (((continuous_mDelta r q p).comp (continuous_id.prodMk continuous_const)).sub
        continuous_const |>.div_const eps)).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact hbox fun x hx =>
      by_contra fun hx' => hx (hsupp_sig t x hx')
  have hFcont : Continuous (fun p0 : ℝ × R4 => dtTerm r q p delta eps s' p0.2 p0.1) :=
    continuous_dtTerm r q p delta eps s'
  have hint_prod : Integrable (fun p0 : ℝ × R4 => dtTerm r q p delta eps s' p0.2 p0.1)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have hcomp : IsCompact (Set.Icc a b ×ˢ box4) := isCompact_Icc.prod hbox
    have h1 : IntegrableOn (fun p0 : ℝ × R4 => dtTerm r q p delta eps s' p0.2 p0.1)
        (Set.Icc a b ×ˢ box4) (volume.prod volume) :=
      hFcont.continuousOn.integrableOn_compact hcomp
    have hsub : Set.Ioc a b ×ˢ box4 ⊆ Set.Icc a b ×ˢ box4 :=
      Set.prod_mono Set.Ioc_subset_Icc_self (fun _ h => h)
    have h2 := h1.mono_set hsub
    have hmeas : MeasurableSet (Set.Ioc a b ×ˢ box4) := measurableSet_Ioc.prod hbox.measurableSet
    have hind : Integrable
        ((Set.Ioc a b ×ˢ box4).indicator (fun p0 : ℝ × R4 => dtTerm r q p delta eps s' p0.2 p0.1))
        (volume.prod volume) :=
      (integrable_indicator_iff hmeas).mpr h2
    refine hind.integrableOn.congr_fun ?_ (measurableSet_Ioc.prod MeasurableSet.univ)
    intro p0 hp0
    have hp0_1 : p0.1 ∈ Set.Ioc a b := hp0.1
    by_cases hbx : p0.2 ∈ box4
    · rw [Set.indicator_of_mem (s := Set.Ioc a b ×ˢ box4) ⟨hp0_1, hbx⟩]
    · rw [Set.indicator_of_notMem (s := Set.Ioc a b ×ˢ box4) (fun h => hbx h.2)]
      exact (hsupp_dt p0.1 p0.2 hbx).symm
  have hfub : (∫ x : R4, ∫ t in a..b, dtTerm r q p delta eps s' x t) =
      ∫ t in a..b, ∫ x : R4, dtTerm r q p delta eps s' x t := by
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hab]
    calc ∫ x : R4, ∫ t : ℝ in Set.Ioc a b, dtTerm r q p delta eps s' x t
        = ∫ p0 : ℝ × R4, dtTerm r q p delta eps s' p0.2 p0.1
            ∂((volume.restrict (Set.Ioc a b)).prod volume) :=
          (integral_prod_symm _ hint_prod).symm
      _ = ∫ t : ℝ in Set.Ioc a b, ∫ x : R4, dtTerm r q p delta eps s' x t :=
          integral_prod _ hint_prod
  rw [← hfub]
  have hdiff : (∫ x : R4, sigma ((mDelta r q p delta x b - s') / eps)) -
      (∫ x : R4, sigma ((mDelta r q p delta x a - s') / eps)) =
      ∫ x : R4, (sigma ((mDelta r q p delta x b - s') / eps) -
        sigma ((mDelta r q p delta x a - s') / eps)) :=
    (integral_sub (hint_sig b) (hint_sig a)).symm
  unfold phiDelta
  rw [hdiff]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_sigma_t r q p hd he x t)
    ((hFcont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
  exact hftc.symm

def errTerm (delta eps s' : ℝ) (x : R4) (t : ℝ) : ℝ :=
  (1 / eps) * rho ((mDelta r q p delta x t - s') / eps) * qPair r q p delta x t

lemma continuous_errTerm [NeZero N] (delta eps s' : ℝ) :
    Continuous (fun p0 : ℝ × R4 => errTerm r q p delta eps s' p0.2 p0.1) := by
  unfold errTerm
  have hm : Continuous (fun p0 : ℝ × R4 => (mDelta r q p delta p0.2 p0.1 - s') / eps) :=
    (((continuous_mDelta r q p).comp continuous_swap).sub continuous_const).div_const eps
  exact (continuous_const.mul (continuous_rho.comp hm)).mul (continuous_qPair r q p delta)

lemma continuous_errTerm_x [NeZero N] (delta eps s' t : ℝ) :
    Continuous (fun x : R4 => errTerm r q p delta eps s' x t) :=
  continuous_curry_right (errTerm r q p delta eps s') (continuous_errTerm r q p delta eps s') t

lemma integral_divTerm_zero [NeZero N] {s eps delta s' : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs1 : s' ≤ s) (t : ℝ) (k : Fin 4) :
    ∫ x : R4, divTerm r q p delta eps s' x t k = 0 := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hM : 0 ≤ M :=
    add_nonneg (add_nonneg (add_nonneg hs.le he.le) (Real.log_nonneg hN1)) zero_le_one
  have hB : 0 ≤ B := boxR_nonneg r q p hM
  let G : R4 → ℝ := fun x =>
    sigma ((mDelta r q p delta x t - s') / eps) * vel r q p delta x t k
  let G' : R4 → ℝ := fun x => divTerm r q p delta eps s' x t k
  refine integral_partial_zero k B hB G G' ?_ ?_ ?_ ?_ ?_
  · have hsig : Continuous (fun x : R4 => sigma ((mDelta r q p delta x t - s') / eps)) :=
      continuous_sigma.comp
        (((continuous_mDelta_x r q p delta t).sub continuous_const).div_const eps)
    have hvel : Continuous (fun x : R4 => vel r q p delta x t k) := by
      unfold vel
      exact continuous_sum_real Finset.univ
        (fun j (x : R4) => wt r q p delta j x t * path4Deriv (q j) (p j) t k)
        fun j _ => (continuous_wt_x r q p delta j t).mul continuous_const
    exact hsig.mul hvel
  · exact continuous_divTerm_x r q p delta eps s' t k
  · intro x hx
    dsimp only [G]
    rw [sigma_eq_zero (outside_box_ge_one r q p hs he hd hd1 hs1 x t hx), zero_mul]
  · intro x hx
    have hge := outside_box_ge_one r q p hs he hd hd1 hs1 x t hx
    dsimp only [G']
    unfold divTerm
    rw [sigma_eq_zero hge, rho_eq_zero_of_ge hge]
    ring
  · intro x
    exact hasDerivAt_sigma_vel_x r q p hd he x t k

lemma dtTerm_diff_integral_ge [NeZero N]
    (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    {s eps delta : ℝ} (hs : 0 < s) (he : 0 < eps) (hd : 0 < delta) (hd1 : delta ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -(∫ x : R4, errTerm r q p delta eps s x t) +
      (∫ x : R4, errTerm r q p delta eps 0 x t) ≤
    (∫ x : R4, dtTerm r q p delta eps s x t) -
      (∫ x : R4, dtTerm r q p delta eps 0 x t) := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  have hint_dt : ∀ s', s' ≤ s →
      Integrable (fun x : R4 => dtTerm r q p delta eps s' x t) := by
    intro s' hs'
    refine (continuous_dtTerm_x r q p delta eps s' t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox fun x hx => by_contra fun hx' => by
        have hge := outside_box_ge_one r q p hs he hd hd1 hs' x t hx'
        apply hx
        dsimp only
        unfold dtTerm
        rw [rho_eq_zero_of_ge hge]
        ring)
  have hint_div : ∀ s', s' ≤ s → ∀ k : Fin 4,
      Integrable (fun x : R4 => divTerm r q p delta eps s' x t k) := by
    intro s' hs' k
    refine (continuous_divTerm_x r q p delta eps s' t k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox fun x hx => by_contra fun hx' => by
        have hge := outside_box_ge_one r q p hs he hd hd1 hs' x t hx'
        apply hx
        dsimp only
        unfold divTerm
        rw [sigma_eq_zero hge, rho_eq_zero_of_ge hge]
        ring)
  have hint_err : ∀ s', s' ≤ s →
      Integrable (fun x : R4 => errTerm r q p delta eps s' x t) := by
    intro s' hs'
    refine (continuous_errTerm_x r q p delta eps s' t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hbox fun x hx => by_contra fun hx' => by
        have hge := outside_box_ge_one r q p hs he hd hd1 hs' x t hx'
        apply hx
        dsimp only
        unfold errTerm
        rw [rho_eq_zero_of_ge hge]
        ring)
  have hpt : ∀ x : R4,
      -errTerm r q p delta eps s x t + errTerm r q p delta eps 0 x t ≤
      (dtTerm r q p delta eps s x t + ∑ k : Fin 4, divTerm r q p delta eps s x t k) -
      (dtTerm r q p delta eps 0 x t + ∑ k : Fin 4, divTerm r q p delta eps 0 x t k) := by
    intro x
    have hid_s := qPair_identity r q p (delta := delta) (eps := eps) (s' := s) x t
    have hid_0 := qPair_identity r q p (delta := delta) (eps := eps) (s' := 0) x t
    change dtTerm r q p delta eps s x t + ∑ k : Fin 4, divTerm r q p delta eps s x t k =
        (1 / delta) * sigma ((mDelta r q p delta x t - s) / eps) * qPair r q p delta x t -
          errTerm r q p delta eps s x t at hid_s
    change dtTerm r q p delta eps 0 x t + ∑ k : Fin 4, divTerm r q p delta eps 0 x t k =
        (1 / delta) * sigma ((mDelta r q p delta x t - 0) / eps) * qPair r q p delta x t -
          errTerm r q p delta eps 0 x t at hid_0
    have hsig : sigma ((mDelta r q p delta x t - 0) / eps) ≤
        sigma ((mDelta r q p delta x t - s) / eps) :=
      sigma_antitone (div_le_div_of_nonneg_right (by linarith) he.le)
    have hqp := qPair_nonneg r q p hexp delta x ht0 ht1
    have hnonneg : 0 ≤ (1 / delta) *
        (sigma ((mDelta r q p delta x t - s) / eps) -
          sigma ((mDelta r q p delta x t - 0) / eps)) * qPair r q p delta x t :=
      mul_nonneg (mul_nonneg (one_div_pos.mpr hd).le (sub_nonneg.mpr hsig)) hqp
    linarith
  have hint_neg : Integrable (fun x : R4 => -errTerm r q p delta eps s x t) :=
    (hint_err s le_rfl).neg
  have hL : Integrable (fun x : R4 =>
      -errTerm r q p delta eps s x t + errTerm r q p delta eps 0 x t) :=
    hint_neg.add (hint_err 0 hs.le)
  have hint_div_s : Integrable (fun x : R4 => ∑ k : Fin 4, divTerm r q p delta eps s x t k) :=
    integrable_finset_sum_real Finset.univ _ fun k _ => hint_div s le_rfl k
  have hint_div_0 : Integrable (fun x : R4 => ∑ k : Fin 4, divTerm r q p delta eps 0 x t k) :=
    integrable_finset_sum_real Finset.univ _ fun k _ => hint_div 0 hs.le k
  have hR1 : Integrable (fun x : R4 =>
      dtTerm r q p delta eps s x t + ∑ k : Fin 4, divTerm r q p delta eps s x t k) :=
    (hint_dt s le_rfl).add hint_div_s
  have hR0 : Integrable (fun x : R4 =>
      dtTerm r q p delta eps 0 x t + ∑ k : Fin 4, divTerm r q p delta eps 0 x t k) :=
    (hint_dt 0 hs.le).add hint_div_0
  have hineq := integral_mono hL (hR1.sub hR0) hpt
  have hdiv_zero : ∀ s', s' ≤ s →
      (∫ x : R4, ∑ k : Fin 4, divTerm r q p delta eps s' x t k) = 0 := by
    intro s' hs'
    rw [integral_finset_sum_real Finset.univ _ fun k _ => hint_div s' hs' k]
    simp [integral_divTerm_zero r q p hs he hd hd1 hs' t]
  have hlhs : (∫ x : R4, (-errTerm r q p delta eps s x t + errTerm r q p delta eps 0 x t)) =
      -(∫ x : R4, errTerm r q p delta eps s x t) +
        ∫ x : R4, errTerm r q p delta eps 0 x t := by
    rw [integral_add hint_neg (hint_err 0 hs.le), integral_neg]
  have hrhs : (∫ x : R4,
      (dtTerm r q p delta eps s x t + ∑ k : Fin 4, divTerm r q p delta eps s x t k) -
      (dtTerm r q p delta eps 0 x t + ∑ k : Fin 4, divTerm r q p delta eps 0 x t k)) =
      (∫ x : R4, dtTerm r q p delta eps s x t) -
        ∫ x : R4, dtTerm r q p delta eps 0 x t := by
    rw [integral_sub hR1 hR0, integral_add (hint_dt s le_rfl) hint_div_s,
      integral_add (hint_dt 0 hs.le) hint_div_0, hdiv_zero s le_rfl, hdiv_zero 0 hs.le,
      add_zero, add_zero]
  change (∫ x : R4, -errTerm r q p delta eps s x t + errTerm r q p delta eps 0 x t) ≤
      ∫ x : R4,
        (dtTerm r q p delta eps s x t + ∑ k : Fin 4, divTerm r q p delta eps s x t k) -
        (dtTerm r q p delta eps 0 x t + ∑ k : Fin 4, divTerm r q p delta eps 0 x t k) at hineq
  linarith

lemma path4Deriv_coord_le (i : Fin N) (t : ℝ) (k : Fin 4) :
    |path4Deriv (q i) (p i) t k| ≤ Real.pi * boundC r q p := by
  have hle : |path4Deriv (q i) (p i) t k| ≤
      Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := by
    have hc : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    fin_cases k <;> simp only [path4Deriv]
    · calc |-Real.pi * Real.sin (Real.pi * t) * (q i 0 - p i 0) / 2|
          = Real.pi * |Real.sin (Real.pi * t)| * |q i 0 - p i 0| / 2 := by
            rw [abs_div, abs_two, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi]
        _ ≤ Real.pi * 1 * (|q i 0| + |p i 0|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := by
            nlinarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
    · calc |-Real.pi * Real.sin (Real.pi * t) * (q i 1 - p i 1) / 2|
          = Real.pi * |Real.sin (Real.pi * t)| * |q i 1 - p i 1| / 2 := by
            rw [abs_div, abs_two, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi]
        _ ≤ Real.pi * 1 * (|q i 1| + |p i 1|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := by
            nlinarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
    · calc |Real.pi * Real.cos (Real.pi * t) * (q i 0 - p i 0) / 2|
          = Real.pi * |Real.cos (Real.pi * t)| * |q i 0 - p i 0| / 2 := by
            rw [abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg hpi]
        _ ≤ Real.pi * 1 * (|q i 0| + |p i 0|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := by
            nlinarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
    · calc |Real.pi * Real.cos (Real.pi * t) * (q i 1 - p i 1) / 2|
          = Real.pi * |Real.cos (Real.pi * t)| * |q i 1 - p i 1| / 2 := by
            rw [abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg hpi]
        _ ≤ Real.pi * 1 * (|q i 1| + |p i 1|) / 2 := by gcongr; exact abs_sub _ _
        _ ≤ Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := by
            nlinarith [abs_nonneg (q i 0), abs_nonneg (q i 1),
              abs_nonneg (p i 0), abs_nonneg (p i 1)]
  have hterm : |q i 0| + |q i 1| + |p i 0| + |p i 1| + 1 ≤ boundC r q p := by
    have hs : |q i 0| + |q i 1| + |p i 0| + |p i 1| + (r i) ^ 2 + 1 ≤
        ∑ j : Fin N, (|q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1) :=
      Finset.single_le_sum (f := fun j : Fin N =>
        |q j 0| + |q j 1| + |p j 0| + |p j 1| + (r j) ^ 2 + 1)
        (fun j _ => by positivity) (Finset.mem_univ i)
    unfold boundC
    linarith [sq_nonneg (r i)]
  calc |path4Deriv (q i) (p i) t k|
      ≤ Real.pi * (|q i 0| + |q i 1| + |p i 0| + |p i 1| + 1) := hle
    _ ≤ Real.pi * boundC r q p := by gcongr

def errBound (eps : ℝ) : ℝ :=
  (2 / eps) * (16 * Real.pi * (boundC r q p) ^ 2)

lemma abs_qPair_le [NeZero N] (delta : ℝ) (x : R4) (t : ℝ) :
    |qPair r q p delta x t| ≤ 16 * Real.pi * (boundC r q p) ^ 2 := by
  have hdot : ∀ i j : Fin N,
      |dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
        (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)| ≤
      16 * Real.pi * (boundC r q p) ^ 2 := by
    intro i j
    have hC : 0 ≤ boundC r q p := boundC_nonneg r q p
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    calc |∑ k : Fin 4, (path4 (q i) (p i) t k - path4 (q j) (p j) t k) *
          (path4Deriv (q i) (p i) t k - path4Deriv (q j) (p j) t k)|
        ≤ ∑ k : Fin 4, |(path4 (q i) (p i) t k - path4 (q j) (p j) t k) *
            (path4Deriv (q i) (p i) t k - path4Deriv (q j) (p j) t k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 4, (2 * boundC r q p) * (2 * (Real.pi * boundC r q p)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · calc |path4 (q i) (p i) t k - path4 (q j) (p j) t k|
                ≤ |path4 (q i) (p i) t k| + |path4 (q j) (p j) t k| := abs_sub _ _
              _ ≤ boundC r q p + boundC r q p :=
                  add_le_add (path4_coord_le_boundC r q p i t k) (path4_coord_le_boundC r q p j t k)
              _ = 2 * boundC r q p := by ring
          · calc |path4Deriv (q i) (p i) t k - path4Deriv (q j) (p j) t k|
                ≤ |path4Deriv (q i) (p i) t k| + |path4Deriv (q j) (p j) t k| := abs_sub _ _
              _ ≤ Real.pi * boundC r q p + Real.pi * boundC r q p :=
                  add_le_add (path4Deriv_coord_le r q p i t k) (path4Deriv_coord_le r q p j t k)
              _ = 2 * (Real.pi * boundC r q p) := by ring
      _ = 16 * Real.pi * (boundC r q p) ^ 2 := by
          simp [Finset.sum_const]; ring
  have hw_sum : ∑ i : Fin N, ∑ j : Fin N, wt r q p delta i x t * wt r q p delta j x t = 1 := by
    simp only [← Finset.mul_sum, wt_sum_one, mul_one]
  unfold qPair
  calc |∑ i : Fin N, ∑ j : Fin N,
        wt r q p delta i x t * wt r q p delta j x t *
          dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
            (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)|
      ≤ ∑ i : Fin N, |∑ j : Fin N,
          wt r q p delta i x t * wt r q p delta j x t *
            dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
              (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          |wt r q p delta i x t * wt r q p delta j x t *
            dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
              (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
          wt r q p delta i x t * wt r q p delta j x t * (16 * Real.pi * (boundC r q p) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hww : 0 ≤ wt r q p delta i x t * wt r q p delta j x t :=
          mul_nonneg (wt_nonneg r q p delta i x t) (wt_nonneg r q p delta j x t)
        rw [abs_mul, abs_of_nonneg hww]
        exact mul_le_mul_of_nonneg_left (hdot i j) hww
    _ = 16 * Real.pi * (boundC r q p) ^ 2 := by
        simp only [← Finset.sum_mul, hw_sum, one_mul]

lemma norm_errTerm_le [NeZero N] {s eps delta s' : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hs1 : s' ≤ s) (x : R4) (t : ℝ) :
    ‖errTerm r q p delta eps s' x t‖ ≤
      (Set.pi Set.univ (fun _ : Fin 4 =>
        Set.Icc (-(boxR r q p (s + eps + Real.log (N : ℝ) + 1)))
          (boxR r q p (s + eps + Real.log (N : ℝ) + 1)))).indicator
        (fun _ => errBound r q p eps) x := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  by_cases hx : x ∈ box4
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
    unfold errTerm errBound
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr he),
      abs_of_nonneg (rho_nonneg _)]
    have hq := abs_qPair_le r q p delta x t
    have hr := rho_le_two ((mDelta r q p delta x t - s') / eps)
    have h1e : 0 ≤ 1 / eps := (one_div_pos.mpr he).le
    have hqp_nonneg : 0 ≤ 16 * Real.pi * (boundC r q p) ^ 2 := by positivity
    calc 1 / eps * rho ((mDelta r q p delta x t - s') / eps) * |qPair r q p delta x t|
        ≤ 1 / eps * 2 * (16 * Real.pi * (boundC r q p) ^ 2) := by gcongr
      _ = 2 / eps * (16 * Real.pi * (boundC r q p) ^ 2) := by ring
  · rw [Set.indicator_of_notMem hx]
    have hrho : rho ((mDelta r q p delta x t - s') / eps) = 0 :=
      rho_eq_zero_of_ge (outside_box_ge_one r q p hs he hd hd1 hs1 x t hx)
    simp [errTerm, hrho]

lemma hyperplane_f4_eq_zero [NeZero N] (i j : Fin N) (hne : ¬(q i = q j ∧ p i = p j))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    volume {x : R4 | f4 r q p i x t = f4 r q p j x t} = 0 := by
  have hcne : path4 (q i) (p i) t ≠ path4 (q j) (p j) t :=
    path4_ne_of_ne hne ht0 ht1
  let c1 := path4 (q i) (p i) t
  let c2 := path4 (q j) (p j) t
  let u : R4 := fun k => 2 * (c2 k - c1 k)
  have hu : u ≠ 0 := by
    intro h
    apply hcne
    ext k
    have hk := congrFun h k
    simp only [u, Pi.zero_apply] at hk
    linarith
  let rhs : ℝ := normSq4 c2 - normSq4 c1 + (r i) ^ 2 - (r j) ^ 2
  have heq : {x : R4 | f4 r q p i x t = f4 r q p j x t} = {x : R4 | dot4 x u = rhs} := by
    ext x
    simp only [Set.mem_ofPred_eq, f4, normSq4, dot4, u, rhs, Pi.sub_apply]
    have hid : ∑ k : Fin 4, ((x k - c1 k) ^ 2 - (x k - c2 k) ^ 2) =
        (∑ k : Fin 4, x k * (2 * (c2 k - c1 k))) -
          (∑ k : Fin 4, c2 k ^ 2 - ∑ k : Fin 4, c1 k ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hid' : (∑ k : Fin 4, (x k - c1 k) ^ 2) - (∑ k : Fin 4, (x k - c2 k) ^ 2) =
        ∑ k : Fin 4, ((x k - c1 k) ^ 2 - (x k - c2 k) ^ 2) :=
      (Finset.sum_sub_distrib _ _).symm
    change (∑ k : Fin 4, (x k - c1 k) ^ 2) - r i ^ 2 =
        (∑ k : Fin 4, (x k - c2 k) ^ 2) - r j ^ 2 ↔ _
    rw [← sub_eq_zero, show ((∑ k : Fin 4, (x k - c1 k) ^ 2) - r i ^ 2) -
        ((∑ k : Fin 4, (x k - c2 k) ^ 2) - r j ^ 2) =
        ((∑ k : Fin 4, (x k - c1 k) ^ 2) - (∑ k : Fin 4, (x k - c2 k) ^ 2)) -
          (r i ^ 2 - r j ^ 2) from by ring, hid', hid]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact hyperplane_measure_zero u hu rhs

lemma tendsto_wt_mul_wt_zero [NeZero N] (i j : Fin N) (x : R4) (t : ℝ)
    (hne : f4 r q p i x t ≠ f4 r q p j x t) :
    Tendsto (fun n : ℕ => wt r q p (1 / ((n : ℝ) + 1)) i x t *
      wt r q p (1 / ((n : ℝ) + 1)) j x t) atTop (𝓝 0) := by
  let d : ℝ := |f4 r q p i x t - f4 r q p j x t|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-d * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    exact mul_nonneg (wt_nonneg r q p _ i x t) (wt_nonneg r q p _ j x t)
  · intro n
    set delta : ℝ := 1 / ((n : ℝ) + 1)
    have hdp : 0 < delta := one_div_pos.mpr (by positivity)
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hle : wt r q p delta j x t ≤ Real.exp (-d * ((n : ℝ) + 1)) := by
        have hden : Real.exp (-f4 r q p i x t / delta) ≤
            ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) :=
          Finset.single_le_sum (f := fun m => Real.exp (-f4 r q p m x t / delta))
            (fun m _ => Real.exp_nonneg _) (Finset.mem_univ i)
        have hwt : wt r q p delta j x t ≤
            Real.exp (-f4 r q p j x t / delta) / Real.exp (-f4 r q p i x t / delta) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hden
        rw [← Real.exp_sub] at hwt
        have hexp_eq : -f4 r q p j x t / delta - -f4 r q p i x t / delta =
            -d * ((n : ℝ) + 1) := by
          have hd_abs : d = f4 r q p j x t - f4 r q p i x t := by
            simp only [d, abs_of_neg (sub_neg.mpr hij)]; ring
          rw [hd_abs]
          simp only [delta]
          field_simp
          ring
        rwa [hexp_eq] at hwt
      calc wt r q p delta i x t * wt r q p delta j x t
          ≤ 1 * Real.exp (-d * ((n : ℝ) + 1)) :=
            mul_le_mul (wt_le_one r q p delta i x t) hle
              (wt_nonneg r q p delta j x t) zero_le_one
        _ = Real.exp (-d * ((n : ℝ) + 1)) := one_mul _
    · have hle : wt r q p delta i x t ≤ Real.exp (-d * ((n : ℝ) + 1)) := by
        have hden : Real.exp (-f4 r q p j x t / delta) ≤
            ∑ m : Fin N, Real.exp (-f4 r q p m x t / delta) :=
          Finset.single_le_sum (f := fun m => Real.exp (-f4 r q p m x t / delta))
            (fun m _ => Real.exp_nonneg _) (Finset.mem_univ j)
        have hwt : wt r q p delta i x t ≤
            Real.exp (-f4 r q p i x t / delta) / Real.exp (-f4 r q p j x t / delta) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hden
        rw [← Real.exp_sub] at hwt
        have hexp_eq : -f4 r q p i x t / delta - -f4 r q p j x t / delta =
            -d * ((n : ℝ) + 1) := by
          have hd_abs : d = f4 r q p i x t - f4 r q p j x t := by
            simp only [d, abs_of_pos (sub_pos.mpr hji)]
          rw [hd_abs]
          simp only [delta]
          field_simp
          ring
        rwa [hexp_eq] at hwt
      calc wt r q p delta i x t * wt r q p delta j x t
          ≤ Real.exp (-d * ((n : ℝ) + 1)) * 1 :=
            mul_le_mul hle (wt_le_one r q p delta j x t)
              (wt_nonneg r q p delta j x t) (Real.exp_nonneg _)
        _ = Real.exp (-d * ((n : ℝ) + 1)) := mul_one _

lemma tendsto_errIntegral [NeZero N] {s eps s' a b : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hs1 : s' ≤ s) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Tendsto (fun n : ℕ =>
      ∫ t in a..b, ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) atTop (𝓝 0) := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  let boundX : R4 → ℝ := box4.indicator (fun _ => errBound r q p eps)
  have hint_boundX : Integrable boundX volume :=
    (integrable_indicator_iff hbox.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hbox)
  have hdt_x : ∀ t ∈ Set.Ioo a b,
      Tendsto (fun n : ℕ => ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t)
        atTop (𝓝 0) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have ht1 : t < 1 := lt_trans ht.2 hb
    let badX : Set R4 := ⋃ i : Fin N, ⋃ j : Fin N,
      if ¬(q i = q j ∧ p i = p j) then {x : R4 | f4 r q p i x t = f4 r q p j x t} else ∅
    have hbad : volume badX = 0 := by
      refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
      split_ifs with hne
      · exact measure_empty
      · exact hyperplane_f4_eq_zero r q p i j hne ht0 ht1
    have hbad' : volume {x : R4 | ¬(x ∉ badX)} = 0 := by simpa using hbad
    have hae_lim : ∀ᵐ x : R4 ∂volume,
        Tendsto (fun n : ℕ => errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) atTop (𝓝 0) := by
      refine (ae_iff.mpr hbad').mono fun x hx => ?_
      have hqpair : Tendsto (fun n : ℕ => qPair r q p (1 / ((n : ℝ) + 1)) x t) atTop (𝓝 0) := by
        unfold qPair
        have hsum0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _j : Fin N, (0 : ℝ) := by simp
        rw [hsum0]
        refine tendsto_finset_sum_real Finset.univ _ _ fun i _ =>
          tendsto_finset_sum_real Finset.univ _ _ fun j _ => ?_
        by_cases hne : q i = q j ∧ p i = p j
        · have heq : path4 (q i) (p i) t = path4 (q j) (p j) t := by
            rw [hne.1, hne.2]
          have hz : (fun n : ℕ => wt r q p (1 / ((n : ℝ) + 1)) i x t *
              wt r q p (1 / ((n : ℝ) + 1)) j x t *
              dot4 (path4 (q i) (p i) t - path4 (q j) (p j) t)
                (path4Deriv (q i) (p i) t - path4Deriv (q j) (p j) t)) = fun _ => 0 := by
            ext n
            simp [heq, dot4]
          rw [hz]
          exact tendsto_const_nhds
        · have hfne : f4 r q p i x t ≠ f4 r q p j x t := by
            intro hfeq
            apply hx
            exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hne, hfeq]⟩⟩
          simpa using (tendsto_wt_mul_wt_zero r q p i j x t hfne).mul tendsto_const_nhds
      have hle_lim : Tendsto
          (fun n : ℕ => (2 / eps) * |qPair r q p (1 / ((n : ℝ) + 1)) x t|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hqpair.abs)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) ?_ hle_lim)
      intro n
      unfold errTerm
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr he),
        abs_of_nonneg (rho_nonneg _)]
      have hr := rho_le_two ((mDelta r q p (1 / ((n : ℝ) + 1)) x t - s') / eps)
      have h1e : 0 ≤ 1 / eps := (one_div_pos.mpr he).le
      calc 1 / eps * rho _ * |qPair r q p (1 / ((n : ℝ) + 1)) x t|
          ≤ 1 / eps * 2 * |qPair r q p (1 / ((n : ℝ) + 1)) x t| := by gcongr
        _ = 2 / eps * |qPair r q p (1 / ((n : ℝ) + 1)) x t| := by ring
    have haesm : ∀ n : ℕ, AEStronglyMeasurable
        (fun x : R4 => errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) volume := fun n =>
      (continuous_errTerm_x r q p (1 / ((n : ℝ) + 1)) eps s' t).aestronglyMeasurable
    have hbd : ∀ n : ℕ, ∀ᵐ x : R4 ∂volume,
        ‖errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t‖ ≤ boundX x := by
      intro n
      refine ae_of_all _ fun x => ?_
      have hdpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
      have hdle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact norm_errTerm_le r q p hs he hdpos hdle hs1 x t
    simpa using tendsto_integral_of_dominated_convergence boundX haesm hint_boundX hbd hae_lim
  let μI := volume.restrict (Set.Ioc a b)
  let C_I : ℝ := ∫ x : R4, boundX x
  have hint_CI : Integrable (fun _ : ℝ => C_I) μI :=
    (continuousOn_const (c := C_I)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have haesm_t : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun t : ℝ => ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) μI := by
    intro n
    have hcont_t : Continuous
        (fun t : ℝ => ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) := by
      refine continuous_iff_continuousAt.mpr fun t0 => ?_
      have hc := continuous_errTerm r q p (1 / ((n : ℝ) + 1)) eps s'
      have hdpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
      have hdle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact continuousAt_of_dominated (F := fun t x =>
          errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t)
        (bound := boundX) (x₀ := t0)
        (Eventually.of_forall fun t =>
          (continuous_errTerm_x r q p (1 / ((n : ℝ) + 1)) eps s' t).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ fun x =>
          norm_errTerm_le r q p hs he hdpos hdle hs1 x t)
        hint_boundX
        (ae_of_all _ fun x =>
          (hc.comp (Continuous.prodMk_left x)).continuousAt)
    exact hcont_t.aestronglyMeasurable
  have hbd_t : ∀ n : ℕ, ∀ᵐ t : ℝ ∂μI,
      ‖∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t‖ ≤ C_I := by
    intro n
    refine ae_of_all _ fun t => ?_
    have hdpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    have hdle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hint_err : Integrable (fun x : R4 =>
        errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t) volume :=
      hint_boundX.mono'
        (continuous_errTerm_x r q p (1 / ((n : ℝ) + 1)) eps s' t).aestronglyMeasurable
        (ae_of_all _ fun x => norm_errTerm_le r q p hs he hdpos hdle hs1 x t)
    calc ‖∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t‖
        ≤ ∫ x : R4, ‖errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : R4, boundX x :=
          integral_mono hint_err.norm hint_boundX fun x =>
            norm_errTerm_le r q p hs he hdpos hdle hs1 x t
  have hae_t : ∀ᵐ t : ℝ ∂μI,
      Tendsto (fun n : ℕ => ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s' x t)
        atTop (𝓝 0) := by
    have hdiff : volume (Set.Ioc a b \ Set.Ioo a b) = 0 := by
      have hsub : Set.Ioc a b \ Set.Ioo a b ⊆ {b} := fun t ⟨ht1, ht2⟩ =>
        by simp only [Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at ht1 ht2
           exact le_antisymm ht1.2 (ht2 ht1.1)
      exact measure_mono_null hsub (measure_singleton b)
    have hae_ioo : ∀ᵐ t : ℝ ∂μI, t ∈ Set.Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
      refine measure_mono_null (fun t ht => ?_) hdiff
      simp only [not_imp] at ht
      exact ⟨ht.1, ht.2⟩
    exact hae_ioo.mono fun t ht => hdt_x t ht
  have htend := tendsto_integral_of_dominated_convergence (fun _ : ℝ => C_I)
    haesm_t hint_CI hbd_t hae_t
  simp_rw [intervalIntegral.integral_of_le hab]
  simpa using htend

lemma phiDelta_tendsto_phiEps [NeZero N] {s eps s' : ℝ} (hs : 0 < s) (he : 0 < eps)
    (hs1 : s' ≤ s) (t : ℝ) :
    Tendsto (fun n : ℕ => phiDelta r q p (1 / ((n : ℝ) + 1)) eps s' t)
      atTop (𝓝 (phiEps r q p eps s' t)) := by
  set M := s + eps + Real.log (N : ℝ) + 1
  set B := boxR r q p M
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  let boundX : R4 → ℝ := box4.indicator (fun _ => 1)
  have hint_bound : Integrable boundX volume :=
    (integrable_indicator_iff hbox.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hbox)
  have haesm : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : R4 => sigma ((mDelta r q p (1 / ((n : ℝ) + 1)) x t - s') / eps))
        volume := fun n =>
    (continuous_sigma.comp
      (((continuous_mDelta_x r q p (1 / ((n : ℝ) + 1)) t).sub continuous_const).div_const
        eps)).aestronglyMeasurable
  have hbd : ∀ n : ℕ, ∀ᵐ x : R4 ∂volume,
      ‖sigma ((mDelta r q p (1 / ((n : ℝ) + 1)) x t - s') / eps)‖ ≤ boundX x := by
    intro n
    refine ae_of_all _ fun x => ?_
    have hdpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    have hdle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    dsimp only [boundX]
    by_cases hx : x ∈ box4
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sigma_nonneg _)]
      exact sigma_le_one _
    · rw [Set.indicator_of_notMem hx,
        sigma_eq_zero (outside_box_ge_one r q p hs he hdpos hdle hs1 x t hx), norm_zero]
  have hae : ∀ᵐ x : R4 ∂volume,
      Tendsto (fun n : ℕ => sigma ((mDelta r q p (1 / ((n : ℝ) + 1)) x t - s') / eps))
        atTop (𝓝 (sigma ((m4 r q p x t - s') / eps))) := by
    refine ae_of_all _ fun x => ?_
    have hm_lim : Tendsto (fun n : ℕ => mDelta r q p (1 / ((n : ℝ) + 1)) x t)
        atTop (𝓝 (m4 r q p x t)) := by
      have hlog : Tendsto (fun n : ℕ => m4 r q p x t - (1 / ((n : ℝ) + 1)) * Real.log (N : ℝ))
          atTop (𝓝 (m4 r q p x t)) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlog tendsto_const_nhds ?_ ?_
      · intro n
        exact m4_sub_le_mDelta r q p (one_div_pos.mpr (by positivity)) x t
      · intro n
        exact mDelta_le_m4 r q p (one_div_pos.mpr (by positivity)) x t
    exact (continuous_sigma.continuousAt).tendsto.comp
      ((hm_lim.sub tendsto_const_nhds).div_const eps)
  exact tendsto_integral_of_dominated_convergence boundX haesm hint_bound hbd hae

lemma phiEps_diff_mono [NeZero N] (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    {s eps a b : ℝ} (hs : 0 < s) (he : 0 < eps) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    phiEps r q p eps s a - phiEps r q p eps 0 a ≤
      phiEps r q p eps s b - phiEps r q p eps 0 b := by
  have hineq : ∀ n : ℕ,
      -(∫ t in a..b, ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s x t) +
        (∫ t in a..b, ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps 0 x t) ≤
      (phiDelta r q p (1 / ((n : ℝ) + 1)) eps s b -
        phiDelta r q p (1 / ((n : ℝ) + 1)) eps 0 b) -
      (phiDelta r q p (1 / ((n : ℝ) + 1)) eps s a -
        phiDelta r q p (1 / ((n : ℝ) + 1)) eps 0 a) := by
    intro n
    set delta : ℝ := 1 / ((n : ℝ) + 1)
    have hd : 0 < delta := one_div_pos.mpr (by positivity)
    have hd1 : delta ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hphi_s := phiDelta_sub_eq_dt r q p hs he hd hd1 le_rfl hab
    have hphi_0 := phiDelta_sub_eq_dt r q p hs he hd hd1 hs.le hab
    have hint_t : ∀ s', s' ≤ s →
        IntervalIntegrable (fun t => ∫ x : R4, errTerm r q p delta eps s' x t) volume a b := by
      intro s' hs'
      refine Continuous.intervalIntegrable ?_ a b
      refine continuous_iff_continuousAt.mpr fun t0 => ?_
      set M := s + eps + Real.log (N : ℝ) + 1
      set B := boxR r q p M
      set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
      have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
      let boundX : R4 → ℝ := box4.indicator (fun _ => errBound r q p eps)
      have hint_bx : Integrable boundX volume :=
        (integrable_indicator_iff hbox.measurableSet).mpr
          (continuousOn_const.integrableOn_compact hbox)
      have hc := continuous_errTerm r q p delta eps s'
      exact continuousAt_of_dominated
        (Eventually.of_forall fun t =>
          (continuous_errTerm_x r q p delta eps s' t).aestronglyMeasurable)
        (Eventually.of_forall fun t => ae_of_all _ fun x =>
          norm_errTerm_le r q p hs he hd hd1 hs' x t)
        hint_bx
        (ae_of_all _ fun x =>
          (hc.comp (Continuous.prodMk_left x)).continuousAt)
    have hint_dt_t : ∀ s', s' ≤ s →
        IntervalIntegrable (fun t => ∫ x : R4, dtTerm r q p delta eps s' x t) volume a b := by
      intro s' hs'
      refine Continuous.intervalIntegrable ?_ a b
      refine continuous_iff_continuousAt.mpr fun t0 => ?_
      set M := s + eps + Real.log (N : ℝ) + 1
      set B := boxR r q p M
      set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
      have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
      have hsupp : ∀ t x, x ∉ box4 → dtTerm r q p delta eps s' x t = 0 := fun t x hx => by
        unfold dtTerm
        rw [rho_eq_zero_of_ge (outside_box_ge_one r q p hs he hd hd1 hs' x t hx)]
        ring
      have hc := continuous_dtTerm r q p delta eps s'
      have hcomp_bd : IsCompact (Set.Icc (t0 - 1) (t0 + 1) ×ˢ box4) := isCompact_Icc.prod hbox
      obtain ⟨Cdt, hCdt⟩ := hcomp_bd.bddAbove_image
        ((continuous_abs.comp hc).continuousOn)
      let boundDt : R4 → ℝ := box4.indicator (fun _ => max Cdt 0)
      have hint_bd : Integrable boundDt volume :=
        (integrable_indicator_iff hbox.measurableSet).mpr
          (continuousOn_const.integrableOn_compact hbox)
      refine continuousAt_of_dominated
        (Eventually.of_forall fun t =>
          (continuous_dtTerm_x r q p delta eps s' t).aestronglyMeasurable)
        (by
          filter_upwards [Icc_mem_nhds (by linarith : t0 - 1 < t0)
            (by linarith : t0 < t0 + 1)] with t ht
          exact ae_of_all _ fun x => by
            dsimp only [boundDt]
            by_cases hx : x ∈ box4
            · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
              exact le_trans (hCdt ⟨(t, x), ⟨ht, hx⟩, rfl⟩) (le_max_left _ _)
            · rw [Set.indicator_of_notMem hx, hsupp t x hx, norm_zero])
        hint_bd
        (ae_of_all _ fun x =>
          (hc.comp (Continuous.prodMk_left x)).continuousAt)
    have him := intervalIntegral.integral_mono_on hab
      ((hint_t s le_rfl).neg.add (hint_t 0 hs.le))
      ((hint_dt_t s le_rfl).sub (hint_dt_t 0 hs.le))
      fun t ht => dtTerm_diff_integral_ge r q p hexp hs he hd hd1
        (le_trans ha.le ht.1) (le_trans ht.2 hb.le)
    rw [intervalIntegral.integral_add (hint_t s le_rfl).neg (hint_t 0 hs.le),
      intervalIntegral.integral_sub (hint_dt_t s le_rfl) (hint_dt_t 0 hs.le)] at him
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at him
    linarith
  have hlim_L : Tendsto (fun n : ℕ =>
      -(∫ t in a..b, ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps s x t) +
        (∫ t in a..b, ∫ x : R4, errTerm r q p (1 / ((n : ℝ) + 1)) eps 0 x t))
      atTop (𝓝 0) := by
    have h1 := tendsto_errIntegral r q p hs he le_rfl ha hab hb
    have h2 := tendsto_errIntegral r q p hs he hs.le ha hab hb
    simpa using h1.neg.add h2
  have hlim_R : Tendsto (fun n : ℕ =>
      (phiDelta r q p (1 / ((n : ℝ) + 1)) eps s b -
        phiDelta r q p (1 / ((n : ℝ) + 1)) eps 0 b) -
      (phiDelta r q p (1 / ((n : ℝ) + 1)) eps s a -
        phiDelta r q p (1 / ((n : ℝ) + 1)) eps 0 a))
      atTop (𝓝 ((phiEps r q p eps s b - phiEps r q p eps 0 b) -
        (phiEps r q p eps s a - phiEps r q p eps 0 a))) := by
    exact ((phiDelta_tendsto_phiEps r q p hs he le_rfl b).sub
      (phiDelta_tendsto_phiEps r q p hs he hs.le b)).sub
      ((phiDelta_tendsto_phiEps r q p hs he le_rfl a).sub
        (phiDelta_tendsto_phiEps r q p hs he hs.le a))
  have hle0 := le_of_tendsto_of_tendsto' hlim_L hlim_R hineq
  linarith

def V4 (s' t : ℝ) : ℝ :=
  ∫ x : R4, {x : R4 | m4 r q p x t ≤ s'}.indicator (fun _ => (1 : ℝ)) x

lemma measurableSet_m4_le [NeZero N] (s' t : ℝ) :
    MeasurableSet {x : R4 | m4 r q p x t ≤ s'} :=
  (isClosed_le (continuous_m4_x r q p t) continuous_const).measurableSet

lemma m4_le_box_of_le [NeZero N] {s s' t : ℝ} (hs : 0 ≤ s) (hs1 : s' ≤ s)
    (x : R4) (hx : x ∉ Set.pi Set.univ (fun _ : Fin 4 =>
      Set.Icc (-(boxR r q p (s + 2))) (boxR r q p (s + 2)))) :
    s' + 2 ≤ m4 r q p x t := by
  have hm4 := m4_ge_outside_box r q p (by linarith : 0 ≤ s + 2) x t hx
  linarith

lemma phiEps_tendsto_V4 [NeZero N] {s s' : ℝ} (hs : 0 < s) (hs1 : s' ≤ s) (t : ℝ) :
    Tendsto (fun n : ℕ => phiEps r q p (1 / ((n : ℝ) + 1)) s' t)
      atTop (𝓝 (V4 r q p s' t)) := by
  set B := boxR r q p (s + 2)
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  let boundX : R4 → ℝ := box4.indicator (fun _ => 1)
  have hint_bd : Integrable boundX volume :=
    (integrable_indicator_iff hbox.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hbox)
  have haesm : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : R4 => sigma ((m4 r q p x t - s') / (1 / ((n : ℝ) + 1))))
        volume := fun n =>
    (continuous_sigma.comp
      (((continuous_m4_x r q p t).sub continuous_const).div_const _)).aestronglyMeasurable
  have hbd : ∀ n : ℕ, ∀ᵐ x : R4 ∂volume,
      ‖sigma ((m4 r q p x t - s') / (1 / ((n : ℝ) + 1)))‖ ≤ boundX x := by
    intro n
    refine ae_of_all _ fun x => ?_
    dsimp only [boundX]
    by_cases hx : x ∈ box4
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sigma_nonneg _)]
      exact sigma_le_one _
    · have hm4 := m4_le_box_of_le r q p hs.le hs1 x (t := t) hx
      have hge : 1 ≤ (m4 r q p x t - s') / (1 / ((n : ℝ) + 1)) := by
        have hep : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
        have he1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        rw [le_div_iff₀ hep]
        linarith
      rw [Set.indicator_of_notMem hx, sigma_eq_zero hge, norm_zero]
  have hae : ∀ᵐ x : R4 ∂volume,
      Tendsto (fun n : ℕ => sigma ((m4 r q p x t - s') / (1 / ((n : ℝ) + 1))))
        atTop (𝓝 ({x : R4 | m4 r q p x t ≤ s'}.indicator (fun _ => (1 : ℝ)) x)) := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : m4 r q p x t ≤ s'
    · rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      symm
      exact sigma_eq_one (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
        (one_div_pos.mpr (by positivity)).le)
    · rw [Set.indicator_of_notMem hx]
      have hlt : 0 < m4 r q p x t - s' := sub_pos.mpr (lt_of_not_ge hx)
      obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hlt
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩)
      have hn' : (1 : ℝ) / ((n : ℝ) + 1) ≤ m4 r q p x t - s' := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) := by
          gcongr
        exact h1.trans hN0.le
      have hge : 1 ≤ (m4 r q p x t - s') / (1 / ((n : ℝ) + 1)) := by
        rw [le_div_iff₀ (one_div_pos.mpr (by positivity))]
        linarith
      exact (sigma_eq_zero hge).symm
  exact tendsto_integral_of_dominated_convergence boundX haesm hint_bd hbd hae

lemma V4_diff_mono_open [NeZero N] (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j))
    {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    V4 r q p s a - V4 r q p 0 a ≤ V4 r q p s b - V4 r q p 0 b := by
  have h1 : ∀ n : ℕ,
      phiEps r q p (1 / ((n : ℝ) + 1)) s a - phiEps r q p (1 / ((n : ℝ) + 1)) 0 a ≤
      phiEps r q p (1 / ((n : ℝ) + 1)) s b - phiEps r q p (1 / ((n : ℝ) + 1)) 0 b :=
    fun n => phiEps_diff_mono r q p hexp hs (one_div_pos.mpr (by positivity)) ha hab hb
  have hL : Tendsto (fun n : ℕ =>
      phiEps r q p (1 / ((n : ℝ) + 1)) s a - phiEps r q p (1 / ((n : ℝ) + 1)) 0 a)
      atTop (𝓝 (V4 r q p s a - V4 r q p 0 a)) :=
    (phiEps_tendsto_V4 r q p hs le_rfl a).sub (phiEps_tendsto_V4 r q p hs hs.le a)
  have hR : Tendsto (fun n : ℕ =>
      phiEps r q p (1 / ((n : ℝ) + 1)) s b - phiEps r q p (1 / ((n : ℝ) + 1)) 0 b)
      atTop (𝓝 (V4 r q p s b - V4 r q p 0 b)) :=
    (phiEps_tendsto_V4 r q p hs le_rfl b).sub (phiEps_tendsto_V4 r q p hs hs.le b)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall h1)

lemma V4_tendsto_t [NeZero N] {s s' : ℝ} (hs : 0 < s) (hs1 : s' ≤ s)
    {t0 : ℝ} {ts : ℕ → ℝ} (hts : Tendsto ts atTop (𝓝 t0)) :
    Tendsto (fun n : ℕ => V4 r q p s' (ts n)) atTop (𝓝 (V4 r q p s' t0)) := by
  set B := boxR r q p (s + 2)
  set box4 : Set R4 := Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)
  have hbox : IsCompact box4 := isCompact_univ_pi fun _ => isCompact_Icc
  let boundX : R4 → ℝ := box4.indicator (fun _ => 1)
  have hint_bd : Integrable boundX volume :=
    (integrable_indicator_iff hbox.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hbox)
  have haesm : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun x : R4 => {x : R4 | m4 r q p x (ts n) ≤ s'}.indicator (fun _ => (1 : ℝ)) x)
        volume := fun n =>
    (measurable_const.indicator (measurableSet_m4_le r q p s' (ts n))).aestronglyMeasurable
  have hbd : ∀ n : ℕ, ∀ᵐ x : R4 ∂volume,
      ‖{x : R4 | m4 r q p x (ts n) ≤ s'}.indicator (fun _ => (1 : ℝ)) x‖ ≤ boundX x := by
    intro n
    refine ae_of_all _ fun x => ?_
    dsimp only [boundX]
    by_cases hx : x ∈ box4
    · rw [Set.indicator_of_mem hx]
      by_cases hm : m4 r q p x (ts n) ≤ s'
      · simp [hm]
      · simp [hm]
    · have hm4 : s' + 2 ≤ m4 r q p x (ts n) := m4_le_box_of_le r q p hs.le hs1 x hx
      have hnot : ¬(m4 r q p x (ts n) ≤ s') := by linarith
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot, norm_zero]
  let bad : Set R4 := {x : R4 | m4 r q p x t0 = s'}
  have hsub_bad : bad ⊆
      ⋃ i : Fin N, {x : R4 | normSq4 (x - path4 (q i) (p i) t0) = s' + (r i) ^ 2} := by
    intro x hx
    change m4 r q p x t0 = s' at hx
    rw [m4_eq_inf'] at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f4 r q p i x t0)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hfi : f4 r q p i x t0 = s' := hi.symm.trans hx
    unfold f4 at hfi
    linarith
  have hbad0 : volume bad = 0 :=
    measure_mono_null hsub_bad (measure_iUnion_null fun i => sphere4_measure_zero _ _)
  have hbad0' : volume {x : R4 | ¬(x ∉ bad)} = 0 := by simpa using hbad0
  have hae : ∀ᵐ x : R4 ∂volume,
      Tendsto (fun n : ℕ =>
        {x : R4 | m4 r q p x (ts n) ≤ s'}.indicator (fun _ => (1 : ℝ)) x)
        atTop (𝓝 ({x : R4 | m4 r q p x t0 ≤ s'}.indicator (fun _ => (1 : ℝ)) x)) := by
    refine (ae_iff.mpr hbad0').mono fun x hx => ?_
    have hm_lim : Tendsto (fun n : ℕ => m4 r q p x (ts n)) atTop (𝓝 (m4 r q p x t0)) :=
      ((continuous_m4 r q p).comp (Continuous.prodMk_right x)).continuousAt.tendsto.comp hts
    have hne : m4 r q p x t0 ≠ s' := hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.indicator_of_mem hlt.le]
      have hev : ∀ᶠ n in atTop, m4 r q p x (ts n) < s' := hm_lim.eventually (eventually_lt_nhds hlt)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      symm
      exact Set.indicator_of_mem hn.le _
    · rw [Set.indicator_of_notMem hgt.not_ge]
      have hev : ∀ᶠ n in atTop, s' < m4 r q p x (ts n) := hm_lim.eventually (eventually_gt_nhds hgt)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      symm
      exact Set.indicator_of_notMem hn.not_ge _
  exact tendsto_integral_of_dominated_convergence boundX haesm hint_bd hbd hae

lemma V4_diff_mono_endpoints [NeZero N]
    (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) {s : ℝ} (hs : 0 < s) :
    V4 r q p s 0 - V4 r q p 0 0 ≤ V4 r q p s 1 - V4 r q p 0 1 := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun n => ?_
    simp [a]
    ring
  have hb1 : Tendsto b atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub ha0
    simpa [b, a] using ht
  have hineq : ∀ᶠ n in atTop,
      V4 r q p s (a n) - V4 r q p 0 (a n) ≤ V4 r q p s (b n) - V4 r q p 0 (b n) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have han0 : 0 < a n := one_div_pos.mpr (by linarith)
    have hanb : a n ≤ b n := by
      have h13 : a n ≤ 1 / 3 := by
        unfold a
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      unfold b
      linarith
    have hbn1 : b n < 1 := by
      unfold b
      linarith [han0]
    exact V4_diff_mono_open r q p hexp hs han0 hanb hbn1
  have hL : Tendsto (fun n => V4 r q p s (a n) - V4 r q p 0 (a n)) atTop
      (𝓝 (V4 r q p s 0 - V4 r q p 0 0)) :=
    (V4_tendsto_t r q p hs le_rfl ha0).sub (V4_tendsto_t r q p hs hs.le ha0)
  have hR : Tendsto (fun n => V4 r q p s (b n) - V4 r q p 0 (b n)) atTop
      (𝓝 (V4 r q p s 1 - V4 r q p 0 1)) :=
    (V4_tendsto_t r q p hs le_rfl hb1).sub (V4_tendsto_t r q p hs hs.le hb1)
  exact le_of_tendsto_of_tendsto hL hR hineq

def m2 [NeZero N] (c : Fin N → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (dist z (c i)) ^ 2 - (r i) ^ 2)

lemma continuous_m2 [NeZero N] (c : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Continuous (m2 r c) := by
  unfold m2
  exact continuous_finset_inf'_real Finset.univ Finset.univ_nonempty
    (fun i z => (dist z (c i)) ^ 2 - (r i) ^ 2)
    fun i _ => ((continuous_id.dist continuous_const).pow 2).sub continuous_const

def unitBallArea : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

lemma unitBallArea_pos : 0 < unitBallArea := by
  unfold unitBallArea
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

lemma volume_closedBall_fin2 (c : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    volume {w : EuclideanSpace ℝ (Fin 2) | (dist w c) ^ 2 ≤ u} =
      ENNReal.ofReal (unitBallArea * max 0 u) := by
  by_cases hu : u ≤ 0
  · rw [max_eq_left hu, mul_zero, ENNReal.ofReal_zero]
    by_cases hu0 : u < 0
    · have hemp : {w : EuclideanSpace ℝ (Fin 2) | (dist w c) ^ 2 ≤ u} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        nlinarith [sq_nonneg (dist w c)]
      rw [hemp, measure_empty]
    · have hu_eq : u = 0 := le_antisymm hu (not_lt.mp hu0)
      subst hu_eq
      have hsing : {w : EuclideanSpace ℝ (Fin 2) | (dist w c) ^ 2 ≤ 0} = ({c} : Set _) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))),
          fun h => by rw [h, dist_self]; norm_num⟩
      rw [hsing, measure_singleton]
  · have hu0 : 0 < u := lt_of_not_ge hu
    have heq : {w : EuclideanSpace ℝ (Fin 2) | (dist w c) ^ 2 ≤ u} =
        Metric.closedBall c (Real.sqrt u) := by
      ext w
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall]
      constructor
      · intro h
        exact Real.le_sqrt_of_sq_le h
      · intro h
        have hd : 0 ≤ dist w c := dist_nonneg
        calc (dist w c) ^ 2 ≤ (Real.sqrt u) ^ 2 := by gcongr
          _ = u := Real.sq_sqrt hu0.le
    have htrans : c +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt u) =
        Metric.closedBall c (Real.sqrt u) := by
      ext w
      simp only [Set.mem_vadd_set, Metric.mem_closedBall, dist_eq_norm, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hw
        refine ⟨w - c, by simpa using hw, add_sub_cancel c w⟩
    have hscale : (Real.sqrt u) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt u) := by
      have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      ext w
      simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        exact mul_le_of_le_one_right hs.le hx
      · intro hw
        refine ⟨(Real.sqrt u)⁻¹ • w, ?_, smul_inv_smul₀ hs.ne' w⟩
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
        exact inv_mul_le_one_of_le₀ hw hs.le
    have hv_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    rw [heq, ← htrans, measure_vadd, ← hscale, Measure.addHaar_smul volume (Real.sqrt u),
      finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt hu0.le,
      ← ENNReal.ofReal_toReal hv_fin, ← measureReal_def, ← ENNReal.ofReal_mul hu0.le,
      mul_comm, max_eq_right hu0.le]
    rfl

lemma m2_bound_outside [NeZero N] (c : Fin N → EuclideanSpace ℝ (Fin 2)) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → M ≤ m2 r c z := by
  let S : ℝ := ∑ i : Fin N, (dist (c i) 0 + (r i) ^ 2)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => add_nonneg dist_nonneg (sq_nonneg _)
  let R : ℝ := S + |M| + 2
  refine ⟨R, by positivity, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  push Not at hz
  refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
  have hci : dist (c i) 0 + (r i) ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun j => dist (c j) 0 + (r j) ^ 2)
      (fun j _ => add_nonneg dist_nonneg (sq_nonneg _)) (Finset.mem_univ i)
  have hdz : S + |M| + 2 - dist (c i) 0 ≤ dist z (c i) := by
    have htri := dist_triangle z (c i) 0
    rw [dist_zero_right] at htri
    linarith
  have hpos : |M| + 2 + (r i) ^ 2 ≤ dist z (c i) := by linarith
  have hge1 : 1 ≤ dist z (c i) := by linarith [abs_nonneg M, sq_nonneg (r i)]
  have hsq : dist z (c i) ≤ (dist z (c i)) ^ 2 := by nlinarith
  linarith [le_abs_self M]

lemma V4_slice_eq [NeZero N] (c : Fin N → EuclideanSpace ℝ (Fin 2)) (s' t : ℝ)
    (hslice : ∀ z w i,
      f4 r q p i (eE2 (z, w)) t = ((dist z (c i)) ^ 2 - (r i) ^ 2) + (dist w 0) ^ 2) :
    V4 r q p s' t = ∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (s' - m2 r c z) := by
  have hmset : MeasurableSet {x : R4 | m4 r q p x t ≤ s'} := measurableSet_m4_le r q p s' t
  have hV4 : V4 r q p s' t = (volume {x : R4 | m4 r q p x t ≤ s'}).toReal := by
    unfold V4
    have h1 : (fun _ : R4 => (1 : ℝ)) = 1 := rfl
    rw [h1, integral_indicator_one hmset, measureReal_def]
  have hpre : eE2 ⁻¹' {x : R4 | m4 r q p x t ≤ s'} =
      {p0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        (dist p0.2 0) ^ 2 ≤ s' - m2 r c p0.1} := by
    ext ⟨z, w⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hm4_eq : m4 r q p (eE2 (z, w)) t = m2 r c z + (dist w 0) ^ 2 := by
      rw [m4_eq_inf']
      unfold m2
      refine le_antisymm ?_ ?_
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i => (dist z (c i)) ^ 2 - (r i) ^ 2)
        have h1 : Finset.univ.inf' Finset.univ_nonempty
            (fun i => f4 r q p i (eE2 (z, w)) t) ≤ f4 r q p i (eE2 (z, w)) t :=
          Finset.inf'_le (fun j => f4 r q p j (eE2 (z, w)) t) (Finset.mem_univ i)
        rw [hslice, ← hi] at h1
        exact h1
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
        rw [hslice]
        have h1 : m2 r c z ≤ (dist z (c i)) ^ 2 - (r i) ^ 2 :=
          Finset.inf'_le (fun j => (dist z (c j)) ^ 2 - (r j) ^ 2) (Finset.mem_univ i)
        unfold m2 at h1
        gcongr
    rw [hm4_eq]
    constructor <;> intro h <;> linarith
  have hvol : volume {x : R4 | m4 r q p x t ≤ s'} =
      ∫⁻ z : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (unitBallArea * max 0 (s' - m2 r c z)) := by
    rw [← volume_preserving_eE2.measure_preimage hmset.nullMeasurableSet]
    rw [Measure.prod_apply (hmset.preimage eE2.measurable)]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    have hslice_z : Prod.mk z ⁻¹' (eE2 ⁻¹' {x : R4 | m4 r q p x t ≤ s'}) =
        {w : EuclideanSpace ℝ (Fin 2) | (dist w 0) ^ 2 ≤ s' - m2 r c z} := by
      rw [hpre]
      rfl
    dsimp only
    rw [hslice_z, volume_closedBall_fin2]
  obtain ⟨R, _, hR⟩ := m2_bound_outside r c (s' + 1)
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) =>
      unitBallArea * max 0 (s' - m2 r c z)) :=
    (continuous_const (y := unitBallArea)).mul
      ((continuous_const (y := (0 : ℝ))).max
        ((continuous_const (y := s')).sub (continuous_m2 r c)))
  have hsupp : ∀ z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      unitBallArea * max 0 (s' - m2 r c z) = 0 := by
    intro z hz
    have hm2 := hR z hz
    rw [max_eq_left (by linarith), mul_zero]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) =>
      unitBallArea * max 0 (s' - m2 r c z)) volume := by
    refine hcont.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) fun z hz =>
      by_contra fun hz' => hz (hsupp z hz')
  have hnonneg : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ unitBallArea * max 0 (s' - m2 r c z) :=
    fun z => mul_nonneg unitBallArea_pos.le (le_max_left 0 _)
  rw [hV4, hvol, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

lemma V4_zero_eq [NeZero N] (s' : ℝ) :
    V4 r q p s' 0 = ∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (s' - m2 r q z) := by
  refine V4_slice_eq r q p q s' 0 fun z w i => ?_
  unfold f4
  rw [normSq4_eE2_sub_zero]
  ring

lemma V4_one_eq [NeZero N] (s' : ℝ) :
    V4 r q p s' 1 = ∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (s' - m2 r p z) := by
  refine V4_slice_eq r q p p s' 1 fun z w i => ?_
  unfold f4
  rw [normSq4_eE2_sub_one]
  ring

lemma tendsto_s_quotient [NeZero N] (c : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ =>
      ((∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (1 / ((n : ℝ) + 1) - m2 r c z)) -
        (∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (0 - m2 r c z))) /
        (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (unitBallArea * volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0})) := by
  obtain ⟨R, _, hR⟩ := m2_bound_outside r c 2
  set cb : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  have hcb_comp : IsCompact cb := isCompact_closedBall _ _
  let boundZ : EuclideanSpace ℝ (Fin 2) → ℝ := cb.indicator (fun _ => unitBallArea)
  have hint_bd : Integrable boundZ volume :=
    (integrable_indicator_iff hcb_comp.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hcb_comp)
  have hcont_m : ∀ s' : ℝ, Integrable (fun z : EuclideanSpace ℝ (Fin 2) =>
      unitBallArea * max 0 (s' - m2 r c z)) volume := by
    intro s'
    obtain ⟨Rs, _, hRs⟩ := m2_bound_outside r c (s' + 1)
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 2) =>
        unitBallArea * max 0 (s' - m2 r c z)) :=
      (continuous_const (y := unitBallArea)).mul
        ((continuous_const (y := (0 : ℝ))).max
          ((continuous_const (y := s')).sub (continuous_m2 r c)))
    refine hc.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 Rs) fun z hz =>
      by_contra fun hz' => by
        apply hz
        dsimp only
        rw [max_eq_left (by linarith [hRs z hz']), mul_zero]
  have heq : ∀ n : ℕ,
      ((∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (1 / ((n : ℝ) + 1) - m2 r c z)) -
        (∫ z : EuclideanSpace ℝ (Fin 2), unitBallArea * max 0 (0 - m2 r c z))) /
        (1 / ((n : ℝ) + 1)) =
      ∫ z : EuclideanSpace ℝ (Fin 2),
        unitBallArea * ((max 0 (1 / ((n : ℝ) + 1) - m2 r c z) - max 0 (0 - m2 r c z)) /
          (1 / ((n : ℝ) + 1))) := by
    intro n
    rw [← integral_sub (hcont_m (1 / ((n : ℝ) + 1))) (hcont_m 0), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    ring
  simp_rw [heq]
  have haesm : ∀ n : ℕ, AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) =>
      unitBallArea * ((max 0 (1 / ((n : ℝ) + 1) - m2 r c z) - max 0 (0 - m2 r c z)) /
        (1 / ((n : ℝ) + 1)))) volume := by
    intro n
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 2) =>
        unitBallArea * ((max 0 (1 / ((n : ℝ) + 1) - m2 r c z) - max 0 (0 - m2 r c z)) /
          (1 / ((n : ℝ) + 1)))) :=
      continuous_const.mul ((((continuous_const.max
        (continuous_const.sub (continuous_m2 r c))).sub
        (continuous_const.max (continuous_const.sub (continuous_m2 r c))))).div_const _)
    exact hc.aestronglyMeasurable
  have hbd : ∀ n : ℕ, ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume,
      ‖unitBallArea * ((max 0 (1 / ((n : ℝ) + 1) - m2 r c z) - max 0 (0 - m2 r c z)) /
        (1 / ((n : ℝ) + 1)))‖ ≤ boundZ z := by
    intro n
    refine ae_of_all _ fun z => ?_
    set sn : ℝ := 1 / ((n : ℝ) + 1)
    have hsn_pos : 0 < sn := one_div_pos.mpr (by positivity)
    have hsn_le : sn ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    dsimp only [boundZ]
    by_cases hz : z ∈ cb
    · rw [Set.indicator_of_mem hz]
      have h0 : 0 ≤ (max 0 (sn - m2 r c z) - max 0 (0 - m2 r c z)) / sn :=
        div_nonneg (sub_nonneg.mpr (max_le_max_left 0 (by linarith))) hsn_pos.le
      have h1 : (max 0 (sn - m2 r c z) - max 0 (0 - m2 r c z)) / sn ≤ 1 := by
        rw [div_le_one hsn_pos]
        rcases le_total 0 (0 - m2 r c z) with hle | hge
        · rw [max_eq_right hle, max_eq_right (by linarith)]
          linarith
        · rw [max_eq_left hge]
          rcases le_total 0 (sn - m2 r c z) with hs1 | hs2
          · rw [max_eq_right hs1]; linarith
          · rw [max_eq_left hs2]; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg unitBallArea_pos.le h0)]
      exact mul_le_of_le_one_right unitBallArea_pos.le h1
    · rw [Set.indicator_of_notMem hz]
      have hm2 : 2 ≤ m2 r c z := hR z hz
      rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, zero_div, mul_zero,
        norm_zero]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂volume,
      Tendsto (fun n : ℕ =>
        unitBallArea * ((max 0 (1 / ((n : ℝ) + 1) - m2 r c z) - max 0 (0 - m2 r c z)) /
          (1 / ((n : ℝ) + 1))))
        atTop
        (𝓝 ({z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0}.indicator
          (fun _ => unitBallArea) z)) := by
    refine ae_of_all _ fun z => ?_
    by_cases hz : m2 r c z ≤ 0
    · rw [Set.indicator_of_mem hz]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      symm
      dsimp only
      have hsn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
      rw [max_eq_right (by linarith : 0 ≤ 1 / ((n : ℝ) + 1) - m2 r c z),
        max_eq_right (by linarith : 0 ≤ 0 - m2 r c z)]
      have hnum : 1 / ((n : ℝ) + 1) - m2 r c z - (0 - m2 r c z) = 1 / ((n : ℝ) + 1) := by ring
      rw [hnum, div_self hsn_pos.ne', mul_one]
    · rw [Set.indicator_of_notMem hz]
      have hpos : 0 < m2 r c z := lt_of_not_ge hz
      obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hpos
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩)
      symm
      dsimp only
      have hn' : 1 / ((n : ℝ) + 1) ≤ m2 r c z := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) := by gcongr
        exact h1.trans hN0.le
      rw [max_eq_left (sub_nonpos.mpr hn'), max_eq_left (sub_nonpos.mpr hpos.le),
        sub_self, zero_div, mul_zero]
  have hlim := tendsto_integral_of_dominated_convergence boundZ haesm hint_bd hbd hae
  have hmset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0} :=
    (isClosed_le (continuous_m2 r c) continuous_const).measurableSet
  have hval : ∫ z : EuclideanSpace ℝ (Fin 2),
      {z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0}.indicator (fun _ => unitBallArea) z =
      unitBallArea * volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0} := by
    rw [integral_indicator hmset, setIntegral_const, smul_eq_mul, mul_comm]
  rwa [hval] at hlim

end Config

lemma kneser_poulsen_plane_neZero (N : ℕ) [NeZero N] (r : Fin N → ℝ)
    (q p : Fin N → EuclideanSpace ℝ (Fin 2)) (hr : ∀ i, 0 ≤ r i)
    (hexp : ∀ i j, dist (q i) (q j) ≤ dist (p i) (p j)) :
    volume (⋃ i, Metric.closedBall (q i) (r i)) ≤
      volume (⋃ i, Metric.closedBall (p i) (r i)) := by
  have hineq : ∀ n : ℕ,
      V4 r q p (1 / ((n : ℝ) + 1)) 0 - V4 r q p 0 0 ≤
      V4 r q p (1 / ((n : ℝ) + 1)) 1 - V4 r q p 0 1 := fun n =>
    V4_diff_mono_endpoints r q p hexp (one_div_pos.mpr (by positivity))
  have hq : Tendsto (fun n : ℕ =>
      (V4 r q p (1 / ((n : ℝ) + 1)) 0 - V4 r q p 0 0) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (unitBallArea * volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r q z ≤ 0})) := by
    simpa [V4_zero_eq] using tendsto_s_quotient r q
  have hp : Tendsto (fun n : ℕ =>
      (V4 r q p (1 / ((n : ℝ) + 1)) 1 - V4 r q p 0 1) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (unitBallArea * volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r p z ≤ 0})) := by
    simpa [V4_one_eq] using tendsto_s_quotient r p
  have hle_pi := le_of_tendsto_of_tendsto hq hp (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (hineq n) (one_div_pos.mpr (by positivity)).le)
  have hle_real : volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r q z ≤ 0} ≤
      volume.real {z : EuclideanSpace ℝ (Fin 2) | m2 r p z ≤ 0} :=
    le_of_mul_le_mul_left hle_pi unitBallArea_pos
  have heq_set : ∀ c : Fin N → EuclideanSpace ℝ (Fin 2),
      {z : EuclideanSpace ℝ (Fin 2) | m2 r c z ≤ 0} = ⋃ i, Metric.closedBall (c i) (r i) := by
    intro c
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, m2]
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i => (dist z (c i)) ^ 2 - (r i) ^ 2)
      refine ⟨i, ?_⟩
      have hsq : (dist z (c i)) ^ 2 ≤ (r i) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := z) (y := c i), hr i]
    · rintro ⟨i, hi⟩
      refine le_trans (Finset.inf'_le (fun j => (dist z (c j)) ^ 2 - (r j) ^ 2)
        (Finset.mem_univ i)) ?_
      have hsq : (dist z (c i)) ^ 2 ≤ (r i) ^ 2 := by
        nlinarith [dist_nonneg (x := z) (y := c i), hr i]
      linarith
  rw [heq_set q, heq_set p, measureReal_def, measureReal_def] at hle_real
  have hp_fin : volume (⋃ i, Metric.closedBall (p i) (r i)) ≠ ⊤ := by
    refine ((measure_iUnion_le _).trans_lt ?_).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top
  have hq_fin : volume (⋃ i, Metric.closedBall (q i) (r i)) ≠ ⊤ := by
    refine ((measure_iUnion_le _).trans_lt ?_).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => measure_closedBall_lt_top
  exact (ENNReal.toReal_le_toReal hq_fin hp_fin).mp hle_real

theorem kneser_poulsen_plane : Boundless.Problems.Curated.KneserPoulsen.Plane := by
  intro N r p q hr hexp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact kneser_poulsen_plane_neZero N r q p hr hexp

end

end KPPlaneProof

theorem BR.solution : Boundless.Problems.Curated.KneserPoulsen.Plane :=
  KPPlaneProof.kneser_poulsen_plane
