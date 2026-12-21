import Boundless.Problems.Curated.UserLevelDpSgdNoiseConjecture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open Boundless.Problems.Curated.UserLevelDpSgdNoiseConjecture
noncomputable section
namespace SamplingSeparation

def g (s j : ℝ) := normalPdf j s
def v (s j x : ℝ) := g s j x * (x - j)^2

theorem nz {s : ℝ} (hs : 0 < s) : (s^2).toNNReal ≠ 0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hs))

theorem gp {s : ℝ} (hs : 0 < s) (j x : ℝ) : 0 < g s j x :=
  gaussianPDFReal_pos _ _ _ (nz hs)

theorem gi (s j : ℝ) : Integrable (g s j) := integrable_gaussianPDFReal _ _

theorem gm {s : ℝ} (hs : 0 < s) (j : ℝ) : (∫ x, g s j x) = 1 :=
  integral_gaussianPDFReal_eq_one _ (nz hs)

theorem vm {s : ℝ} (hs : 0 < s) (j : ℝ) : (∫ x, v s j x) = s^2 := by
  have h := variance_fun_id_gaussianReal (μ := j) (v := (s^2).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal] at h
  rw [integral_gaussianReal_eq_integral_smul (nz hs), Real.coe_toNNReal _ (sq_nonneg s)] at h
  exact h

theorem vi {s : ℝ} (hs : 0 < s) (j : ℝ) : Integrable (v s j) := by
  by_contra h
  exact (sq_pos_of_pos hs).ne (by rw [← vm hs j, integral_undef h])

def H (f : ℝ → ℝ) : ℝ := ∫ x, max 0 (f x)

theorem reduce (f h : ℝ → ℝ) :
    deltaOf 1 0 (prodPdf 1 f) (prodPdf 1 h) =
    max (H (fun x => f x - h x)) (H (fun x => h x - f x)) := by
  unfold deltaOf hockeyStick H prodPdf
  simp only [Real.exp_zero, one_mul, Fin.prod_univ_one]
  congr 1
  · exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (fun x => max 0 (f x - h x))
  · exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (fun x => max 0 (h x - f x))

theorem strict {f h : ℝ → ℝ} (hf : Integrable f) (hh : Integrable h)
    (hp : ∀ x, max 0 (f x) < h x) : H f < ∫ x, h x := by
  have hi : Integrable (fun x => max 0 (f x)) := (integrable_zero _ _ _).sup hf
  have hle : (fun x => max 0 (f x)) ≤ h := fun x => (hp x).le
  refine lt_of_le_of_ne (integral_mono hi hh hle) ?_
  intro he
  obtain ⟨x,hx⟩ := ((integral_eq_iff_of_ae_le hi hh (Filter.Eventually.of_forall hle)).mp he).exists
  exact (hp x).ne hx

def U (s : ℝ) := deltaOf 1 0 (prodPdf 1 (normalPdf 0 s))
  (prodPdf 1 (bernMixPdf (1/2) s))
def E (s : ℝ) := deltaOf 1 0 (prodPdf 1 (normalPdf 0 s))
  (prodPdf 1 (binomMixPdf 2 (1/2) s))

theorem mix (s x : ℝ) : binomMixPdf 2 (1/2) s x =
    (1/4) * g s 0 x + (1/2) * g s 1 x + (1/4) * g s 2 x := by
  norm_num [binomMixPdf, Finset.sum_range_succ, Nat.choose, g]

theorem upperU {s : ℝ} (hs : 0 < s) : U s < 1/2 := by
  unfold U
  rw [reduce]
  have ib : Integrable (bernMixPdf (1/2) s) :=
    ((gi s 0).const_mul (1-1/2)).add ((gi s 1).const_mul (1/2))
  apply max_lt
  · refine lt_of_lt_of_eq (strict ((gi s 0).sub ib) ((gi s 0).const_mul (1/2)) ?_) ?_
    · intro x
      change max 0 (g s 0 x - ((1-1/2)*g s 0 x + (1/2)*g s 1 x)) < (1/2)*g s 0 x
      apply max_lt <;> linarith [gp hs 0 x, gp hs 1 x]
    · rw [integral_const_mul, gm hs, mul_one]
  · refine lt_of_lt_of_eq (strict (ib.sub (gi s 0)) ((gi s 1).const_mul (1/2)) ?_) ?_
    · intro x
      change max 0 ((1-1/2)*g s 0 x + (1/2)*g s 1 x - g s 0 x) < (1/2)*g s 1 x
      apply max_lt <;> linarith [gp hs 0 x, gp hs 1 x]
    · rw [integral_const_mul, gm hs, mul_one]

theorem bi (s : ℝ) : Integrable (binomMixPdf 2 (1/2) s) := by
  rw [show binomMixPdf 2 (1/2) s = _ from funext (mix s)]
  exact (((gi s 0).const_mul (1/4)).add ((gi s 1).const_mul (1/2))).add
    ((gi s 2).const_mul (1/4))

theorem upperE {s : ℝ} (hs : 0 < s) : E s < 3/4 := by
  unfold E
  rw [reduce]
  apply max_lt
  · refine lt_of_lt_of_eq (strict ((gi s 0).sub (bi s)) ((gi s 0).const_mul (3/4)) ?_) ?_
    · intro x
      change max 0 (g s 0 x - binomMixPdf 2 (1/2) s x) < (3/4)*g s 0 x
      rw [mix]
      apply max_lt <;> linarith [gp hs 0 x, gp hs 1 x, gp hs 2 x]
    · rw [integral_const_mul, gm hs, mul_one]
  · have ih := ((gi s 1).const_mul (1/2 : ℝ)).add ((gi s 2).const_mul (1/4 : ℝ))
    refine lt_of_lt_of_eq (strict ((bi s).sub (gi s 0)) ih ?_) ?_
    · intro x
      change max 0 (binomMixPdf 2 (1/2) s x - g s 0 x) < (1/2)*g s 1 x + (1/4)*g s 2 x
      rw [mix]
      apply max_lt <;> linarith [gp hs 0 x, gp hs 1 x, gp hs 2 x]
    · change (∫ x, (1/2)*g s 1 x + (1/4)*g s 2 x) = _
      rw [integral_add ((gi s 1).const_mul _) ((gi s 2).const_mul _),
        integral_const_mul, integral_const_mul, gm hs, gm hs]
      norm_num

def L (s x : ℝ) := 3/4*g s 0 x - 3*v s 0 x - 2*v s 1 x - v s 2 x

theorem point {s : ℝ} (hs : 0 < s) (x : ℝ) :
    L s x ≤ max 0 (g s 0 x - binomMixPdf 2 (1/2) s x) := by
  rw [mix]
  unfold L v
  have h0 := (gp hs 0 x).le
  have h1 := (gp hs 1 x).le
  have h2 := (gp hs 2 x).le
  by_cases hx : x ≤ 1/2
  · apply le_max_of_le_right
    have hA : 1/4 ≤ (x-1)^2 := by nlinarith [sq_nonneg (x-1/2)]
    have hB : 1/4 ≤ (x-2)^2 := by nlinarith [sq_nonneg (x-1/2)]
    linarith [mul_le_mul_of_nonneg_left hA h1, mul_le_mul_of_nonneg_left hB h2,
      mul_nonneg h0 (sq_nonneg (x-0))]
  · apply le_max_of_le_left
    have hC : 1/4 ≤ (x-0)^2 := by nlinarith [sq_nonneg (x-1/2)]
    linarith [mul_le_mul_of_nonneg_left hC h0, mul_nonneg h1 (sq_nonneg (x-1)),
      mul_nonneg h2 (sq_nonneg (x-2))]

theorem lowerE {s : ℝ} (hs : 0 < s) : 3/4 - 6*s^2 ≤ E s := by
  unfold E
  rw [reduce]
  apply le_max_of_le_left
  have h0 := (gi s 0).const_mul (3/4 : ℝ)
  have h1 := (vi hs 0).const_mul (3 : ℝ)
  have h2 := (vi hs 1).const_mul (2 : ℝ)
  have h3 := vi hs 2
  have h01 : Integrable (fun x => 3/4*g s 0 x - 3*v s 0 x) := h0.sub h1
  have h012 : Integrable (fun x => 3/4*g s 0 x - 3*v s 0 x - 2*v s 1 x) := h01.sub h2
  have he : (∫ x, L s x) = 3/4 - 6*s^2 := by
    unfold L
    rw [integral_sub h012 h3, integral_sub h01 h2,
      integral_sub h0 h1, integral_const_mul, integral_const_mul, integral_const_mul,
      gm hs, vm hs, vm hs, vm hs]
    ring
  rw [← he]
  exact integral_mono (((h0.sub h1).sub h2).sub h3)
    ((integrable_zero _ _ _).sup ((gi s 0).sub (bi s))) (point hs)

end SamplingSeparation
open SamplingSeparation

theorem BR.solution : ¬ Boundless.Problems.Curated.UserLevelDpSgdNoiseConjecture.Goal := by
  intro h
  let δ := max (1/2) (E 1)
  have hd : δ < 3/4 := max_lt (by norm_num) (upperE (by norm_num))
  have hd' : 1/2 ≤ δ := le_max_left _ _
  have hu : sigmaUls 0 δ 1 (1/2) ≤ 0 := by
    by_contra! ht
    let s := sigmaUls 0 δ 1 (1/2) / 2
    have hs : 0 < s := half_pos ht
    have hh : sigmaUls 0 δ 1 (1/2) ≤ s := by
      unfold sigmaUls
      apply csInf_le
      · exact ⟨0, fun _ hy => hy.1.le⟩
      · exact ⟨hs, (upperU hs).le.trans hd'⟩
    exact (half_lt_self ht).not_ge hh
  have hel : (3/4-δ)/6 ≤ sigmaEls 0 δ 1 (1/2) 2 := by
    unfold sigmaEls
    apply le_csInf
    · exact ⟨1, by norm_num, show E 1 ≤ δ from le_max_right _ _⟩
    · intro s hs
      have hl := (lowerE hs.1).trans (show E s ≤ δ from hs.2)
      by_cases hc : s ≤ 1
      · nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr hc)]
      · linarith
  have hf := h 0 δ (1/2) 1 2 le_rfl (by linarith) (by linarith)
    (by decide) (by norm_num) (by norm_num) (by decide)
  norm_num at hf
  linarith
