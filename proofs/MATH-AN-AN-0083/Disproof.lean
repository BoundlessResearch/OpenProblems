import Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

section
open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace MHSLR

noncomputable def F1 (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (-(2 * Real.pi * (u * t) : ℝ) * Complex.I) * a u

noncomputable def G1 (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp ((2 * Real.pi * (t * u) : ℝ) * Complex.I) * a u

noncomputable def w1 (s t : ℝ) : ℝ := (1 + 4 * Real.pi ^ 2 * |t| ^ 2) ^ (s / 2)

lemma F1_eq (a : ℝ → ℂ) : F1 a = 𝓕 a := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold F1
  congr 1; funext u; rw [smul_eq_mul]; congr 2; push_cast; ring

lemma G1_eq (a : ℝ → ℂ) : G1 a = 𝓕⁻ a := by
  funext t
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  unfold G1
  congr 1; funext u; rw [smul_eq_mul]; congr 2; push_cast; ring

lemma hcs_iteratedDeriv {h : ℝ → ℂ} (hs : HasCompactSupport h) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k h) := by
  apply (hs.iteratedFDeriv (𝕜 := ℝ) k).mono'
  intro x hx
  apply subset_tsupport
  intro h0
  apply hx
  rw [iteratedDeriv_eq_iteratedFDeriv, h0]
  rfl

lemma integrable_iteratedDeriv {h : ℝ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (k : ℕ) : Integrable (iteratedDeriv k h) :=
  (hc.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
    (hcs_iteratedDeriv hs k)

/-- `(1 + 4π²t²) ĥ(t) = (h − h'')^(t)`. -/
lemma weight_fourier {h : ℝ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) (t : ℝ) :
    ((1 + 4 * Real.pi ^ 2 * t ^ 2 : ℝ) : ℂ) * 𝓕 h t =
      𝓕 (fun u => h u - iteratedDeriv 2 h u) t := by
  have h2 := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (n := 2) (f := h)
    (by exact_mod_cast hc) (fun k _ => integrable_iteratedDeriv hc hs k)
    (by exact_mod_cast le_top)) t
  have hint0 : Integrable h := by
    simpa using integrable_iteratedDeriv hc hs 0
  have hsub : 𝓕 (fun u => h u - iteratedDeriv 2 h u) t = 𝓕 h t - 𝓕 (iteratedDeriv 2 h) t := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · exact hint0.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun u => by
        rw [Complex.norm_exp_ofReal_mul_I])
    · exact (integrable_iteratedDeriv hc hs 2).bdd_mul (c := 1) (by fun_prop)
        (Filter.Eventually.of_forall fun u => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [hsub, h2, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma contDiff_sub_d2 {h : ℝ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => h u - iteratedDeriv 2 h u) := by
  refine hc.sub ?_
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv 2 hc

lemma hcs_sub_d2 {h : ℝ → ℂ} (hs : HasCompactSupport h) :
    HasCompactSupport (fun u => h u - iteratedDeriv 2 h u) :=
  hs.sub (hcs_iteratedDeriv hs 2)

/-- Fourier inversion for smooth compactly supported functions on `ℝ`. -/
lemma inv_fourier_cs {k : ℝ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) k) (hs : HasCompactSupport k) :
    𝓕⁻ (𝓕 k) = k := by
  set S : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hc
  have e : 𝓕 k = ⇑(𝓕 S : 𝓢(ℝ, ℂ)) := by
    rw [SchwartzMap.fourier_coe]; rfl
  apply Continuous.fourierInv_fourier_eq hc.continuous
  · exact hc.continuous.integrable_of_hasCompactSupport hs
  · rw [e]; exact (𝓕 S : 𝓢(ℝ, ℂ)).integrable

/-- **Sobolev identity for `s = 2`.** `G1 (w1 2 · F1 h) = h − h''`. -/
theorem sobolev2_eq {h : ℝ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    G1 (fun t => (w1 2 t : ℂ) * F1 h t) = fun u => h u - iteratedDeriv 2 h u := by
  have hw : ∀ t : ℝ, w1 2 t = 1 + 4 * Real.pi ^ 2 * t ^ 2 := by
    intro t; unfold w1; rw [div_self two_ne_zero, Real.rpow_one, sq_abs]
  have : (fun t => (w1 2 t : ℂ) * F1 h t) = 𝓕 (fun u => h u - iteratedDeriv 2 h u) := by
    funext t; rw [hw, F1_eq, weight_fourier hc hs]
  rw [this, G1_eq, inv_fourier_cs (contDiff_sub_d2 hc) (hcs_sub_d2 hs)]

end MHSLR

end

section
namespace MHSLR

def rs (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | k + 1 => ((rs z k).1 + z ^ (2 ^ k) * (rs z k).2, (rs z k).1 - z ^ (2 ^ k) * (rs z k).2)

def rsd (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (0, 0)
  | k + 1 =>
    ((rsd z k).1 + ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rs z k).2 + z ^ (2 ^ k) * (rsd z k).2,
     (rsd z k).1 - (((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rs z k).2 + z ^ (2 ^ k) * (rsd z k).2))

def rsd2 (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (0, 0)
  | k + 1 =>
    ((rsd2 z k).1 + ((((2 ^ k : ℕ) : ℂ) * (((2 ^ k - 1 : ℕ) : ℂ) * z ^ (2 ^ k - 1 - 1))) * (rs z k).2
        + ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rsd z k).2
        + (((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rsd z k).2 + z ^ (2 ^ k) * (rsd2 z k).2)),
     (rsd2 z k).1 - ((((2 ^ k : ℕ) : ℂ) * (((2 ^ k - 1 : ℕ) : ℂ) * z ^ (2 ^ k - 1 - 1))) * (rs z k).2
        + ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rsd z k).2
        + (((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rsd z k).2 + z ^ (2 ^ k) * (rsd2 z k).2)))

lemma par (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]; ring

lemma rs_hasDerivAt (z : ℂ) (k : ℕ) :
    HasDerivAt (fun w => (rs w k).1) (rsd z k).1 z ∧
      HasDerivAt (fun w => (rs w k).2) (rsd z k).2 z := by
  induction k with
  | zero => simp only [rs, rsd]; exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hq := (hasDerivAt_pow (2 ^ k) z).mul h2
    constructor
    · simp only [rs, rsd]; convert h1.add hq using 1
      ring
    · simp only [rs, rsd]; convert h1.sub hq using 1

lemma rsd_hasDerivAt (z : ℂ) (k : ℕ) :
    HasDerivAt (fun w => (rsd w k).1) (rsd2 z k).1 z ∧
      HasDerivAt (fun w => (rsd w k).2) (rsd2 z k).2 z := by
  induction k with
  | zero => simp only [rsd, rsd2]; exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hA := (((hasDerivAt_pow (2 ^ k - 1) z).const_mul (((2 ^ k : ℕ) : ℂ))).mul
      (rs_hasDerivAt z k).2)
    have hB := (hasDerivAt_pow (2 ^ k) z).mul h2
    constructor
    · simp only [rsd, rsd2]; convert (h1.add hA).add hB using 1
      ring
    · simp only [rsd, rsd2]; convert h1.sub (hA.add hB) using 1

section bounds
variable (z : ℂ) (hz : ‖z‖ = 1)
include hz

lemma npow1 (j : ℕ) : ‖z ^ j‖ = 1 := by rw [norm_pow, hz, one_pow]

theorem rs_energy (k : ℕ) :
    ‖(rs z k).1‖ ^ 2 + ‖(rs z k).2‖ ^ 2 = 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [rs]; norm_num
  | succ k ih =>
    have hw : ‖z ^ (2 ^ k) * (rs z k).2‖ = ‖(rs z k).2‖ := by
      rw [norm_mul, npow1 z hz, one_mul]
    simp only [rs]
    rw [par, hw, ih, pow_succ]; ring

theorem rsd_energy (k : ℕ) :
    ‖(rsd z k).1‖ ^ 2 + ‖(rsd z k).2‖ ^ 2 ≤ 2 * ((2 : ℝ) ^ k) ^ 3 := by
  induction k with
  | zero => simp [rsd]
  | succ k ih =>
    set M : ℝ := (2 : ℝ) ^ k with hM
    have hM0 : 0 ≤ M := by positivity
    set b := z ^ (2 ^ k) * (rsd z k).2
    set c := ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rs z k).2
    have hb : ‖b‖ = ‖(rsd z k).2‖ := by rw [norm_mul, npow1 z hz, one_mul]
    have hQ : ‖(rs z k).2‖ ^ 2 ≤ 2 * M := by
      have := rs_energy z hz k; nlinarith [sq_nonneg ‖(rs z k).1‖]
    have hcast : ‖(((2 ^ k : ℕ) : ℂ))‖ = M := by
      rw [Complex.norm_natCast, hM]; push_cast; rfl
    have hc : ‖c‖ = M * ‖(rs z k).2‖ := by
      simp only [c, norm_mul, npow1 z hz, mul_one, hcast]
    have e1 : (rsd z (k + 1)).1 = (rsd z k).1 + (c + b) := by
      simp only [rsd, b, c]; ring
    have e2 : (rsd z (k + 1)).2 = (rsd z k).1 - (c + b) := by simp only [rsd, b, c]
    rw [e1, e2, par]
    have hbc : ‖c + b‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have := norm_add_le c b
      nlinarith [norm_nonneg (c + b), norm_nonneg b, norm_nonneg c, sq_nonneg (‖b‖ - ‖c‖)]
    rw [hb, hc, mul_pow] at hbc
    have hM2 : M ^ 2 * ‖(rs z k).2‖ ^ 2 ≤ M ^ 2 * (2 * M) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    rw [show (2 : ℝ) ^ (k + 1) = 2 * M by rw [pow_succ, hM]; ring]
    nlinarith [sq_nonneg ‖(rsd z k).1‖, sq_nonneg ‖(rsd z k).2‖]

theorem rsd2_energy (k : ℕ) :
    ‖(rsd2 z k).1‖ ^ 2 + ‖(rsd2 z k).2‖ ^ 2 ≤ 3 * ((2 : ℝ) ^ k) ^ 5 := by
  induction k with
  | zero => simp [rsd2]
  | succ k ih =>
    set M : ℝ := (2 : ℝ) ^ k with hM
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
    set A := (((2 ^ k : ℕ) : ℂ) * (((2 ^ k - 1 : ℕ) : ℂ) * z ^ (2 ^ k - 1 - 1))) * (rs z k).2
    set B := ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1) * (rsd z k).2
    set D := z ^ (2 ^ k) * (rsd2 z k).2
    have hQ : ‖(rs z k).2‖ ^ 2 ≤ 2 * M := by
      have := rs_energy z hz k; nlinarith [sq_nonneg ‖(rs z k).1‖]
    have hQ' : ‖(rsd z k).2‖ ^ 2 ≤ 2 * M ^ 3 := by
      have := rsd_energy z hz k; nlinarith [sq_nonneg ‖(rsd z k).1‖]
    have hcast : ‖(((2 ^ k : ℕ) : ℂ))‖ = M := by
      rw [Complex.norm_natCast, hM]; push_cast; rfl
    have hcast2 : ‖(((2 ^ k - 1 : ℕ) : ℂ))‖ ≤ M := by
      rw [Complex.norm_natCast]
      have : ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      rw [hM]; exact_mod_cast this
    have hA : ‖A‖ ≤ M ^ 2 * ‖(rs z k).2‖ := by
      simp only [A, norm_mul, npow1 z hz, mul_one, hcast]
      have h0 := norm_nonneg (rs z k).2
      have h1 : M * ‖(((2 ^ k - 1 : ℕ) : ℂ))‖ ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hcast2 (by linarith)
      exact mul_le_mul_of_nonneg_right h1 h0
    have hB : ‖B‖ = M * ‖(rsd z k).2‖ := by simp only [B, norm_mul, npow1 z hz, mul_one, hcast]
    have hD : ‖D‖ = ‖(rsd2 z k).2‖ := by rw [norm_mul, npow1 z hz, one_mul]
    have e1 : (rsd2 z (k + 1)).1 = (rsd2 z k).1 + (A + B + (B + D)) := by
      simp only [rsd2, A, B, D]
    have e2 : (rsd2 z (k + 1)).2 = (rsd2 z k).1 - (A + B + (B + D)) := by simp only [rsd2, A, B, D]
    rw [e1, e2, par]
    have h4 : ‖A + B + (B + D)‖ ≤ ‖A‖ + 2 * ‖B‖ + ‖D‖ := by
      calc ‖A + B + (B + D)‖ ≤ ‖A + B‖ + ‖B + D‖ := norm_add_le _ _
        _ ≤ (‖A‖ + ‖B‖) + (‖B‖ + ‖D‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = _ := by ring
    have hsq : ‖A + B + (B + D)‖ ^ 2 ≤ 3 * (‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 + ‖D‖ ^ 2) := by
      have h0 := norm_nonneg (A + B + (B + D))
      nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg D, sq_nonneg (‖A‖ - 2 * ‖B‖),
        sq_nonneg (‖A‖ - ‖D‖), sq_nonneg (2 * ‖B‖ - ‖D‖)]
    have hA2 : ‖A‖ ^ 2 ≤ M ^ 4 * (2 * M) := by
      have := pow_le_pow_left₀ (norm_nonneg A) hA 2
      calc ‖A‖ ^ 2 ≤ (M ^ 2 * ‖(rs z k).2‖) ^ 2 := this
        _ = M ^ 4 * ‖(rs z k).2‖ ^ 2 := by ring
        _ ≤ M ^ 4 * (2 * M) := mul_le_mul_of_nonneg_left hQ (by positivity)
    have hB2 : ‖B‖ ^ 2 ≤ M ^ 2 * (2 * M ^ 3) := by
      rw [hB, mul_pow]; exact mul_le_mul_of_nonneg_left hQ' (by positivity)
    rw [hD] at hsq
    rw [show (2 : ℝ) ^ (k + 1) = 2 * M by rw [pow_succ, hM]; ring]
    nlinarith [sq_nonneg ‖(rsd2 z k).1‖, sq_nonneg ‖(rsd2 z k).2‖]

end bounds

/-- The Rudin–Shapiro pair are `±1` polynomials of length `2^k`. -/
theorem rs_coeffs (k : ℕ) : ∃ ε δ : ℕ → ℂ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ (∀ j, δ j = 1 ∨ δ j = -1) ∧
    ∀ z : ℂ, (rs z k).1 = ∑ j ∈ Finset.range (2 ^ k), ε j * z ^ j ∧
      (rs z k).2 = ∑ j ∈ Finset.range (2 ^ k), δ j * z ^ j := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
      fun z => by simp [rs]⟩
  | succ k ih =>
    obtain ⟨ε, δ, hε, hδ, h⟩ := ih
    refine ⟨fun j => if j < 2 ^ k then ε j else δ (j - 2 ^ k),
      fun j => if j < 2 ^ k then ε j else -δ (j - 2 ^ k), ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs
      · exact hε j
      · exact hδ _
    · intro j; dsimp only; split_ifs
      · exact hε j
      · rcases hδ (j - 2 ^ k) with h' | h' <;> simp [h']
    · intro z
      obtain ⟨h1, h2⟩ := h z
      simp only [rs, h1, h2]
      rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_range_add]
      constructor
      · congr 1
        · apply Finset.sum_congr rfl; intro j hj
          rw [Finset.mem_range] at hj; simp [hj]
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          simp [pow_add]; ring
      · rw [sub_eq_add_neg]
        congr 1
        · apply Finset.sum_congr rfl; intro j hj
          rw [Finset.mem_range] at hj; simp [hj]
        · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
          simp [pow_add]; ring

end MHSLR

end

section
open MeasureTheory

namespace MHSLR

noncomputable def cc (ℓ : ℝ) : ℂ := ((-(2 * Real.pi * ℓ) : ℝ) : ℂ) * Complex.I
noncomputable def zz (ℓ u : ℝ) : ℂ := Complex.exp (cc ℓ * u)
noncomputable def pp (ℓ : ℝ) (k : ℕ) (u : ℝ) : ℂ := (rs (zz ℓ u) k).1
noncomputable def p1 (ℓ : ℝ) (k : ℕ) (u : ℝ) : ℂ := (rsd (zz ℓ u) k).1 * (cc ℓ * zz ℓ u)
noncomputable def p2 (ℓ : ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  (rsd2 (zz ℓ u) k).1 * (cc ℓ * zz ℓ u) * (cc ℓ * zz ℓ u) + (rsd (zz ℓ u) k).1 * (cc ℓ * (cc ℓ * zz ℓ u))
/-- The symbol `a(u) = ψ(u) P_k(e^{-2πiℓu})`. -/
noncomputable def aa (ψ : ℝ → ℂ) (ℓ : ℝ) (k : ℕ) (u : ℝ) : ℂ := ψ u * pp ℓ k u

lemma zz_hasDerivAt (ℓ u : ℝ) : HasDerivAt (zz ℓ) (cc ℓ * zz ℓ u) u := by
  have h0 : HasDerivAt (fun x : ℝ => cc ℓ * (x : ℂ)) (cc ℓ * 1) u :=
    (hasDerivAt_id u).ofReal_comp.const_mul _
  have h := h0.cexp
  show HasDerivAt (fun x : ℝ => Complex.exp (cc ℓ * x)) _ u
  convert h using 1
  unfold zz; ring

lemma norm_zz (ℓ u : ℝ) : ‖zz ℓ u‖ = 1 := by
  unfold zz cc
  rw [show (((-(2 * Real.pi * ℓ) : ℝ) : ℂ) * Complex.I * (u : ℂ)) =
    (((-(2 * Real.pi * ℓ) * u : ℝ)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_cc (ℓ : ℝ) : ‖cc ℓ‖ = 2 * Real.pi * |ℓ| := by
  unfold cc
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma pp_hasDerivAt (ℓ : ℝ) (k : ℕ) (u : ℝ) : HasDerivAt (pp ℓ k) (p1 ℓ k u) u :=
  (rs_hasDerivAt (zz ℓ u) k).1.comp u (zz_hasDerivAt ℓ u)

lemma p1_hasDerivAt (ℓ : ℝ) (k : ℕ) (u : ℝ) : HasDerivAt (p1 ℓ k) (p2 ℓ k u) u := by
  have h1 := (rsd_hasDerivAt (zz ℓ u) k).1.comp u (zz_hasDerivAt ℓ u)
  have h2 := (zz_hasDerivAt ℓ u).const_mul (cc ℓ)
  have := h1.mul h2
  unfold p1 p2
  convert this using 1 <;> rfl

lemma pp_contDiff (ℓ : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (pp ℓ k) := by
  have hz : ContDiff ℝ (⊤ : ℕ∞) (zz ℓ) := by
    unfold zz
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun u => (rs (zz ℓ u) k).1) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun u => (rs (zz ℓ u) k).2) := by
    intro k
    induction k with
    | zero => simp only [rs]; exact ⟨contDiff_const, contDiff_const⟩
    | succ k ih =>
      simp only [rs]
      exact ⟨ih.1.add ((hz.pow _).mul ih.2), ih.1.sub ((hz.pow _).mul ih.2)⟩
  exact (this k).1

section psi
variable {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
include hψ

lemma psi_hasDerivAt (u : ℝ) : HasDerivAt ψ (deriv ψ u) u :=
  ((hψ.differentiable (by simp)) u).hasDerivAt

lemma psi'_contDiff : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2

lemma psi'_hasDerivAt (u : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) u) u :=
  (((psi'_contDiff hψ).differentiable (by simp)) u).hasDerivAt

lemma aa_deriv (ℓ : ℝ) (k : ℕ) :
    deriv (aa ψ ℓ k) = fun u => deriv ψ u * pp ℓ k u + ψ u * p1 ℓ k u := by
  funext u
  exact ((psi_hasDerivAt hψ u).mul (pp_hasDerivAt ℓ k u)).deriv

lemma aa_deriv2 (ℓ : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv 2 (aa ψ ℓ k) u =
      deriv (deriv ψ) u * pp ℓ k u + 2 * (deriv ψ u * p1 ℓ k u) + ψ u * p2 ℓ k u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, aa_deriv hψ]
  have h := ((psi'_hasDerivAt hψ u).mul (pp_hasDerivAt ℓ k u)).add
    ((psi_hasDerivAt hψ u).mul (p1_hasDerivAt ℓ k u))
  rw [show (fun u => deriv ψ u * pp ℓ k u + ψ u * p1 ℓ k u) =
    (deriv ψ * pp ℓ k + ψ * p1 ℓ k) from rfl, h.deriv]; ring

lemma aa_contDiff (ℓ : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (aa ψ ℓ k) :=
  hψ.mul (pp_contDiff ℓ k)

end psi

/-- Pointwise bounds on the Rudin–Shapiro symbol and its derivatives, with `Y = (2^k)^{5/2}`. -/
lemma pp_bounds (ℓ : ℝ) (k : ℕ) (u : ℝ) :
    ‖pp ℓ k u‖ ≤ 2 * √(((2 : ℝ) ^ k) ^ 5) ∧
    ‖p1 ℓ k u‖ ≤ 2 * Real.pi * |ℓ| * (2 * √(((2 : ℝ) ^ k) ^ 5)) ∧
    ‖p2 ℓ k u‖ ≤ (2 * Real.pi * |ℓ|) ^ 2 * (4 * √(((2 : ℝ) ^ k) ^ 5)) := by
  set M : ℝ := (2 : ℝ) ^ k with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  set Y := √(M ^ 5)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hz := norm_zz ℓ u
  have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 4 * M ^ 5 → x ≤ 2 * Y := by
    intro x hx h
    have : x = √(x ^ 2) := (Real.sqrt_sq hx).symm
    rw [this]
    calc √(x ^ 2) ≤ √(4 * M ^ 5) := Real.sqrt_le_sqrt h
      _ = 2 * Y := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hM5 : M ≤ M ^ 5 := by nlinarith [pow_le_pow_right₀ hM1 (show 1 ≤ 5 by norm_num)]
  have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by norm_num)
  have e0 := rs_energy (zz ℓ u) hz k
  have e1 := rsd_energy (zz ℓ u) hz k
  have e2 := rsd2_energy (zz ℓ u) hz k
  rw [← hM] at e0 e1 e2
  have b0 : ‖pp ℓ k u‖ ≤ 2 * Y := key _ (norm_nonneg _) (by
    unfold pp; nlinarith [sq_nonneg ‖(rs (zz ℓ u) k).2‖])
  have b1 : ‖(rsd (zz ℓ u) k).1‖ ≤ 2 * Y := key _ (norm_nonneg _) (by
    nlinarith [sq_nonneg ‖(rsd (zz ℓ u) k).2‖])
  have b2 : ‖(rsd2 (zz ℓ u) k).1‖ ≤ 2 * Y := key _ (norm_nonneg _) (by
    nlinarith [sq_nonneg ‖(rsd2 (zz ℓ u) k).2‖])
  have hc := norm_cc ℓ
  have hc0 : 0 ≤ 2 * Real.pi * |ℓ| := by positivity
  refine ⟨b0, ?_, ?_⟩
  · unfold p1
    rw [norm_mul, norm_mul, hc, hz, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left b1 hc0
  · unfold p2
    have t1 : ‖(rsd2 (zz ℓ u) k).1 * (cc ℓ * zz ℓ u) * (cc ℓ * zz ℓ u)‖ ≤
        (2 * Real.pi * |ℓ|) ^ 2 * (2 * Y) := by
      rw [norm_mul, norm_mul, norm_mul, hc, hz, mul_one]
      nlinarith [norm_nonneg (rsd2 (zz ℓ u) k).1]
    have t2 : ‖(rsd (zz ℓ u) k).1 * (cc ℓ * (cc ℓ * zz ℓ u))‖ ≤
        (2 * Real.pi * |ℓ|) ^ 2 * (2 * Y) := by
      rw [norm_mul, norm_mul, norm_mul, hc, hz, mul_one]
      nlinarith [norm_nonneg (rsd (zz ℓ u) k).1]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (2 * Real.pi * |ℓ|) ^ 2 * (2 * Y) + (2 * Real.pi * |ℓ|) ^ 2 * (2 * Y) := add_le_add t1 t2
      _ = _ := by ring

end MHSLR

end

section
open MeasureTheory

namespace MHSLR

section
variable {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : tsupport ψ ⊆ Set.Icc (9 / 10) (11 / 10))
include hψ hsupp

omit hψ in
lemma psi_hcs : HasCompactSupport ψ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp

omit hψ in
lemma aa_hcs (ℓ : ℝ) (k : ℕ) : HasCompactSupport (aa ψ ℓ k) :=
  (psi_hcs hsupp).mul_right

lemma aa_zero_off (ℓ : ℝ) (k : ℕ) (u : ℝ) (hu : u ∉ Set.Icc (9 / 10 : ℝ) (11 / 10)) :
    aa ψ ℓ k u - iteratedDeriv 2 (aa ψ ℓ k) u = 0 := by
  have h0 : ψ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu (hsupp h))
  have h1 : deriv ψ u = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hsupp (tsupport_deriv_subset h)))
  have h2 : deriv (deriv ψ) u = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hu (hsupp (tsupport_deriv_subset (tsupport_deriv_subset h))))
  rw [aa_deriv2 hψ, aa, h0, h1, h2]; ring

/-- Upper bound for the `L^4_{(2)}` Sobolev norm of the Rudin–Shapiro symbol. -/
theorem aa_sobolev_bound (ℓ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
    eLpNorm (G1 (fun t => (w1 2 t : ℂ) * F1 (aa ψ ℓ k) t)) (ENNReal.ofReal 4) volume ≤
      ENNReal.ofReal (K * √(((2 : ℝ) ^ k) ^ 5)) := by
  have hcs := psi_hcs hsupp
  obtain ⟨B0, hB0⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B1, hB1⟩ := (psi'_contDiff hψ).continuous.bounded_above_of_compact_support
    (hcs.deriv)
  obtain ⟨B2, hB2⟩ := (psi'_contDiff (psi'_contDiff hψ)).continuous.bounded_above_of_compact_support
    (hcs.deriv.deriv)
  have hB0' : 0 ≤ B0 := le_trans (norm_nonneg _) (hB0 0)
  have hB1' : 0 ≤ B1 := le_trans (norm_nonneg _) (hB1 0)
  have hB2' : 0 ≤ B2 := le_trans (norm_nonneg _) (hB2 0)
  set L := 2 * Real.pi * |ℓ|
  have hL : 0 ≤ L := by positivity
  refine ⟨2 * B0 + 2 * B2 + 4 * B1 * L + 4 * B0 * L ^ 2, by positivity, fun k => ?_⟩
  set Y := √(((2 : ℝ) ^ k) ^ 5)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hpt : ∀ u, ‖aa ψ ℓ k u - iteratedDeriv 2 (aa ψ ℓ k) u‖ ≤
      (2 * B0 + 2 * B2 + 4 * B1 * L + 4 * B0 * L ^ 2) * Y := by
    intro u
    obtain ⟨b0, b1, b2⟩ := pp_bounds ℓ k u
    rw [aa_deriv2 hψ, aa]
    have e : ψ u * pp ℓ k u - (deriv (deriv ψ) u * pp ℓ k u + 2 * (deriv ψ u * p1 ℓ k u) +
        ψ u * p2 ℓ k u) = ψ u * pp ℓ k u - deriv (deriv ψ) u * pp ℓ k u
          - 2 * (deriv ψ u * p1 ℓ k u) - ψ u * p2 ℓ k u := by ring
    rw [e]
    have n1 : ‖ψ u * pp ℓ k u‖ ≤ B0 * (2 * Y) := by
      rw [norm_mul]; exact mul_le_mul (hB0 u) b0 (norm_nonneg _) hB0'
    have n2 : ‖deriv (deriv ψ) u * pp ℓ k u‖ ≤ B2 * (2 * Y) := by
      rw [norm_mul]; exact mul_le_mul (hB2 u) b0 (norm_nonneg _) hB2'
    have n3 : ‖2 * (deriv ψ u * p1 ℓ k u)‖ ≤ 2 * (B1 * (L * (2 * Y))) := by
      rw [norm_mul, norm_mul, Complex.norm_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hB1 u) b1 (norm_nonneg _) hB1') (by norm_num)
    have n4 : ‖ψ u * p2 ℓ k u‖ ≤ B0 * (L ^ 2 * (4 * Y)) := by
      rw [norm_mul]; exact mul_le_mul (hB0 u) b2 (norm_nonneg _) hB0'
    calc _ ≤ ‖ψ u * pp ℓ k u - deriv (deriv ψ) u * pp ℓ k u - 2 * (deriv ψ u * p1 ℓ k u)‖
          + ‖ψ u * p2 ℓ k u‖ := norm_sub_le _ _
      _ ≤ (‖ψ u * pp ℓ k u - deriv (deriv ψ) u * pp ℓ k u‖ + ‖2 * (deriv ψ u * p1 ℓ k u)‖)
          + ‖ψ u * p2 ℓ k u‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖ψ u * pp ℓ k u‖ + ‖deriv (deriv ψ) u * pp ℓ k u‖) + ‖2 * (deriv ψ u * p1 ℓ k u)‖)
          + ‖ψ u * p2 ℓ k u‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((B0 * (2 * Y) + B2 * (2 * Y)) + 2 * (B1 * (L * (2 * Y)))) + B0 * (L ^ 2 * (4 * Y)) := by
          gcongr
      _ = _ := by ring
  rw [sobolev2_eq (aa_contDiff hψ ℓ k) (aa_hcs hsupp ℓ k)]
  have hcont : Continuous (fun u => aa ψ ℓ k u - iteratedDeriv 2 (aa ψ ℓ k) u) :=
    (contDiff_sub_d2 (aa_contDiff hψ ℓ k)).continuous
  rw [← eLpNorm_restrict_eq_of_support_subset (s := Set.Icc (9 / 10 : ℝ) (11 / 10))
    hcont.aestronglyMeasurable (by
      intro u hu; by_contra h; exact hu (aa_zero_off hψ hsupp ℓ k u h))]
  refine (eLpNorm_le_of_ae_bound hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have h1 : ENNReal.ofReal (11 / 10 - 9 / 10) ^ (ENNReal.ofReal 4).toReal⁻¹ ≤ 1 := by
    apply ENNReal.rpow_le_one _ (by positivity)
    rw [ENNReal.ofReal_le_one]; norm_num
  calc _ ≤ 1 * ENNReal.ofReal ((2 * B0 + 2 * B2 + 4 * B1 * L + 4 * B0 * L ^ 2) * Y) :=
        mul_le_mul' h1 le_rfl
    _ = _ := one_mul _

end

end MHSLR

end

section
open MeasureTheory

namespace MHSLR

/-- One-dimensional heat kernel `φ_t(y) = t⁻¹ e^{-π (y/t)²}`. -/
noncomputable def heat1 (t y : ℝ) : ℝ := t⁻¹ * Real.exp (-(Real.pi * (y / t) ^ 2))

lemma sqrt_cpow {t : ℝ} (ht : 0 < t) : ((t : ℂ) ^ 2) ^ (1 / 2 : ℂ) = t := by
  have h1 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le]

/-- `∫ φ_t(x₀ − v) e^{2πivξ} dv = e^{2πix₀ξ − πt²ξ²}`. -/
lemma heat_fourier (t : ℝ) (ht : 0 < t) (x0 ξ : ℝ) :
    ∫ v : ℝ, (heat1 t (x0 - v) : ℂ) * Complex.exp ((2 * Real.pi * (ξ * v) : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (x0 * ξ) : ℝ) * Complex.I - ((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set b : ℂ := -(Real.pi : ℂ) / (t : ℂ) ^ 2
  set c : ℂ := 2 * Real.pi * x0 / (t : ℂ) ^ 2 + 2 * Real.pi * ξ * Complex.I
  set d : ℂ := -(Real.pi : ℂ) * x0 ^ 2 / (t : ℂ) ^ 2
  have hint : ∀ v : ℝ, (heat1 t (x0 - v) : ℂ) * Complex.exp ((2 * Real.pi * (ξ * v) : ℝ) * Complex.I) =
      (t : ℂ)⁻¹ * Complex.exp (b * v ^ 2 + c * v + d) := by
    intro v
    unfold heat1
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [b, c, d]
    field_simp
    ring
  simp_rw [hint]
  rw [integral_const_mul]
  have hb : b.re < 0 := by
    simp only [b]
    rw [show -(Real.pi : ℂ) / (t : ℂ) ^ 2 = ((-(Real.pi / t ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
    have : 0 < Real.pi / t ^ 2 := by positivity
    linarith
  rw [integral_cexp_quadratic hb]
  have h1 : (Real.pi : ℂ) / -b = (t : ℂ) ^ 2 := by
    simp only [b]; field_simp
  rw [h1, sqrt_cpow ht, ← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  congr 1
  simp only [b, c, d]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma heat1_nonneg (t y : ℝ) (ht : 0 < t) : 0 ≤ heat1 t y := by unfold heat1; positivity

lemma integrable_heat1 (t : ℝ) (ht : 0 < t) (x0 : ℝ) : Integrable (fun v => heat1 t (x0 - v)) := by
  have : Integrable (fun y : ℝ => heat1 t y) := by
    unfold heat1
    have := (integrable_exp_neg_mul_sq (show 0 < Real.pi / t ^ 2 by positivity)).const_mul t⁻¹
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    congr 2; field_simp
  exact this.comp_sub_left x0

/-- Heat semigroup on a Fourier integral: `φ_t * (b^∨)(x₀) = ∫ b(ξ) e^{2πix₀ξ − πt²ξ²} dξ`. -/
theorem heat_conv_fourierInv (b : ℝ → ℂ) (hb : Integrable b) (t : ℝ) (ht : 0 < t) (x0 : ℝ) :
    ∫ v : ℝ, (heat1 t (x0 - v) : ℂ) *
        ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * (ξ * v) : ℝ) * Complex.I) * b ξ =
      ∫ ξ : ℝ, b ξ * Complex.exp ((2 * Real.pi * (x0 * ξ) : ℝ) * Complex.I -
        ((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ)) := by
  have hF : Integrable (Function.uncurry fun (v ξ : ℝ) => (heat1 t (x0 - v) : ℂ) *
      (Complex.exp ((2 * Real.pi * (ξ * v) : ℝ) * Complex.I) * b ξ)) (volume.prod volume) := by
    have hp : Integrable (fun z : ℝ × ℝ => ((heat1 t (x0 - z.1) : ℝ) : ℂ) * b z.2)
        (volume.prod volume) :=
      ((integrable_heat1 t ht x0).ofReal).mul_prod hb
    refine hp.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · show AEStronglyMeasurable (fun z : ℝ × ℝ => (heat1 t (x0 - z.1) : ℂ) *
        (Complex.exp ((2 * Real.pi * (z.2 * z.1) : ℝ) * Complex.I) * b z.2)) _
      have h1 : Continuous (fun z : ℝ × ℝ => (heat1 t (x0 - z.1) : ℂ)) := by
        unfold heat1; fun_prop
      have h2 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp ((2 * Real.pi * (z.2 * z.1) : ℝ) * Complex.I)) := by fun_prop
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hb.1.comp_snd)
    · obtain ⟨v, ξ⟩ := z
      have e : ‖Complex.exp (2 * (Real.pi : ℂ) * ((ξ : ℂ) * (v : ℂ)) * Complex.I)‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * ((ξ : ℂ) * (v : ℂ)) * Complex.I =
          ((2 * Real.pi * (ξ * v) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp [Function.uncurry, e]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hF]
  congr 1; funext ξ
  rw [← heat_fourier t ht x0 ξ, ← integral_const_mul]
  congr 1; funext v; ring

end MHSLR

end

section
open MeasureTheory
open scoped FourierTransform

namespace MHSLR

section gauss
variable (s : ℝ)

noncomputable def e0 (ξ : ℝ) : ℝ := Real.exp (-(Real.pi * s * ξ ^ 2))
noncomputable def e1 (ξ : ℝ) : ℝ := (-(2 * Real.pi * s * ξ)) * e0 s ξ
noncomputable def e2 (ξ : ℝ) : ℝ := (4 * Real.pi ^ 2 * s ^ 2 * ξ ^ 2 - 2 * Real.pi * s) * e0 s ξ
noncomputable def e3 (ξ : ℝ) : ℝ :=
  (-(8 * Real.pi ^ 3 * s ^ 3 * ξ ^ 3) + 12 * Real.pi ^ 2 * s ^ 2 * ξ) * e0 s ξ

lemma e0_hd (ξ : ℝ) : HasDerivAt (e0 s) (e1 s ξ) ξ := by
  have h : HasDerivAt (fun ξ : ℝ => -(Real.pi * s * ξ ^ 2)) (-(Real.pi * s * (2 * ξ))) ξ := by
    have := ((hasDerivAt_pow 2 ξ).const_mul (Real.pi * s)).neg
    convert this using 1; simp
  show HasDerivAt (fun ξ => Real.exp (-(Real.pi * s * ξ ^ 2))) _ ξ
  convert h.exp using 1
  unfold e1 e0; ring

lemma e1_hd (ξ : ℝ) : HasDerivAt (e1 s) (e2 s ξ) ξ := by
  have h := ((hasDerivAt_id ξ).const_mul (-(2 * Real.pi * s))).mul (e0_hd s ξ)
  unfold e1 e2
  convert h using 1
  · funext y; simp
  · unfold e1; simp; ring

lemma e2_hd (ξ : ℝ) : HasDerivAt (e2 s) (e3 s ξ) ξ := by
  have hp : HasDerivAt (fun y : ℝ => 4 * Real.pi ^ 2 * s ^ 2 * y ^ 2 - 2 * Real.pi * s)
      (4 * Real.pi ^ 2 * s ^ 2 * (2 * ξ)) ξ := by
    have := ((hasDerivAt_pow 2 ξ).const_mul (4 * Real.pi ^ 2 * s ^ 2)).sub_const (2 * Real.pi * s)
    convert this using 1; simp
  have h := hp.mul (e0_hd s ξ)
  unfold e2 e3
  convert h using 1
  unfold e1; ring

/-- `s^j e^{-s} ≤ j!`. -/
lemma pow_exp_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ j * Real.exp (-x) ≤ j.factorial := by
  have h := Real.pow_div_factorial_le_exp x hx j
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  linarith [mul_comm (j.factorial : ℝ) (Real.exp x)]

lemma e0_le {ξ : ℝ} (hs : 0 ≤ s) (hξ : 4 / 5 ≤ ξ) : e0 s ξ ≤ Real.exp (-s) := by
  unfold e0
  apply Real.exp_le_exp.mpr
  have hpi := Real.pi_gt_three
  have : 1 ≤ Real.pi * ξ ^ 2 := by nlinarith
  nlinarith

lemma e_bounds {ξ : ℝ} (hs : 0 ≤ s) (h1 : 4 / 5 ≤ ξ) (h2 : ξ ≤ 6 / 5) :
    |e0 s ξ| ≤ 1 ∧ |e1 s ξ| ≤ 16 ∧ |e2 s ξ| ≤ 600 ∧ |e3 s ξ| ≤ 30000 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have he := e0_le s hs h1
  have hpos : 0 < e0 s ξ := Real.exp_pos _
  have q1 := pow_exp_le 1 hs
  have q2 := pow_exp_le 2 hs
  have q3 := pow_exp_le 3 hs
  simp only [Nat.factorial, Nat.succ_eq_add_one] at q1 q2 q3
  norm_num at q1 q2 q3
  have hE : 0 < Real.exp (-s) := Real.exp_pos _
  have hξ0 : 0 ≤ ξ := by linarith
  have a1 : s * e0 s ξ ≤ 1 := le_trans (mul_le_mul_of_nonneg_left he hs) q1
  have a2 : s ^ 2 * e0 s ξ ≤ 2 := le_trans (mul_le_mul_of_nonneg_left he (by positivity)) q2
  have a3 : s ^ 3 * e0 s ξ ≤ 6 := le_trans (mul_le_mul_of_nonneg_left he (by positivity)) q3
  have hs1 : 0 ≤ s * e0 s ξ := by positivity
  have hs2 : 0 ≤ s ^ 2 * e0 s ξ := by positivity
  have hs3 : 0 ≤ s ^ 3 * e0 s ξ := by positivity
  have he1 : e0 s ξ ≤ 1 := le_trans he (by rw [Real.exp_le_one_iff]; linarith)
  have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
  have pi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have pi3 : Real.pi ^ 3 ≤ 64 := by nlinarith
  have x2 : ξ ^ 2 ≤ 2 := by nlinarith
  have x3 : ξ ^ 3 ≤ 2 := by nlinarith
  have m : ∀ c C X Y : ℝ, 0 ≤ c → c ≤ C → 0 ≤ X → X ≤ Y → c * X ≤ C * Y := fun c C X Y h1 h2 h3 h4 =>
    mul_le_mul h2 h4 h3 (le_trans h1 h2)
  refine ⟨by rw [abs_of_pos hpos]; exact he1, ?_, ?_, ?_⟩
  · have eq : e1 s ξ = -((2 * Real.pi * ξ) * (s * e0 s ξ)) := by unfold e1; ring
    rw [eq, abs_neg, abs_of_nonneg (by positivity)]
    have := m (2 * Real.pi * ξ) 16 _ 1 (by positivity) (by nlinarith) hs1 a1
    linarith
  · have eq : e2 s ξ = (4 * Real.pi ^ 2 * ξ ^ 2) * (s ^ 2 * e0 s ξ) - (2 * Real.pi) * (s * e0 s ξ) := by
      unfold e2; ring
    rw [eq]
    have t1 := m (4 * Real.pi ^ 2 * ξ ^ 2) 128 _ 2 (by positivity) (by nlinarith) hs2 a2
    have t2 := m (2 * Real.pi) 8 _ 1 (by positivity) (by nlinarith) hs1 a1
    have p1 : 0 ≤ (4 * Real.pi ^ 2 * ξ ^ 2) * (s ^ 2 * e0 s ξ) := by positivity
    have p2 : 0 ≤ (2 * Real.pi) * (s * e0 s ξ) := by positivity
    rw [abs_le]; constructor <;> linarith
  · have eq : e3 s ξ = -((8 * Real.pi ^ 3 * ξ ^ 3) * (s ^ 3 * e0 s ξ)) +
        (12 * Real.pi ^ 2 * ξ) * (s ^ 2 * e0 s ξ) := by unfold e3; ring
    rw [eq]
    have t1 := m (8 * Real.pi ^ 3 * ξ ^ 3) 1024 _ 6 (by positivity)
      (by have := mul_le_mul pi3 x3 (by positivity) (by norm_num); nlinarith) hs3 a3
    have t2 := m (12 * Real.pi ^ 2 * ξ) 384 _ 2 (by positivity) (by nlinarith) hs2 a2
    have p1 : 0 ≤ (8 * Real.pi ^ 3 * ξ ^ 3) * (s ^ 3 * e0 s ξ) := by positivity
    have p2 : 0 ≤ (12 * Real.pi ^ 2 * ξ) * (s ^ 2 * e0 s ξ) := by positivity
    rw [abs_le]; constructor <;> linarith

end gauss

end MHSLR

end

section
open MeasureTheory
open scoped FourierTransform

namespace MHSLR

section
variable {b : ℝ → ℂ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)

noncomputable def hh (b : ℝ → ℂ) (s : ℝ) (ξ : ℝ) : ℂ := b ξ * (e0 s ξ : ℂ)

lemma ofe_hd (s ξ : ℝ) : HasDerivAt (fun y => (e0 s y : ℂ)) (e1 s ξ : ℂ) ξ := (e0_hd s ξ).ofReal_comp
lemma ofe1_hd (s ξ : ℝ) : HasDerivAt (fun y => (e1 s y : ℂ)) (e2 s ξ : ℂ) ξ := (e1_hd s ξ).ofReal_comp
lemma ofe2_hd (s ξ : ℝ) : HasDerivAt (fun y => (e2 s y : ℂ)) (e3 s ξ : ℂ) ξ := (e2_hd s ξ).ofReal_comp

include hb

lemma hh_d3 (s ξ : ℝ) : iteratedDeriv 3 (hh b s) ξ =
    deriv (deriv (deriv b)) ξ * e0 s ξ + 3 * (deriv (deriv b) ξ * e1 s ξ) +
      3 * (deriv b ξ * e2 s ξ) + b ξ * e3 s ξ := by
  have b0 := psi_hasDerivAt hb
  have b1 := psi_hasDerivAt (psi'_contDiff hb)
  have b2 := psi_hasDerivAt (psi'_contDiff (psi'_contDiff hb))
  have d1 : deriv (hh b s) = fun y => deriv b y * (e0 s y : ℂ) + b y * (e1 s y : ℂ) := by
    funext y; exact ((b0 y).mul (ofe_hd s y)).deriv
  have d2 : deriv (deriv (hh b s)) = fun y => (deriv (deriv b) y * (e0 s y : ℂ) +
      deriv b y * (e1 s y : ℂ)) + (deriv b y * (e1 s y : ℂ) + b y * (e2 s y : ℂ)) := by
    rw [d1]; funext y
    exact (((b1 y).mul (ofe_hd s y)).add ((b0 y).mul (ofe1_hd s y))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d2]
  have := ((((b2 ξ).mul (ofe_hd s ξ)).add ((b1 ξ).mul (ofe1_hd s ξ))).add
    (((b1 ξ).mul (ofe1_hd s ξ)).add ((b0 ξ).mul (ofe2_hd s ξ)))).deriv
  exact this.trans (by ring)

lemma hh_contDiff (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (hh b s) := by
  unfold hh
  have : ContDiff ℝ (⊤ : ℕ∞) (e0 s) := by unfold e0; fun_prop
  exact hb.mul (Complex.ofRealCLM.contDiff.comp this)

variable (hsupp : tsupport b ⊆ Set.Icc (4 / 5) (6 / 5))
include hsupp

omit hb in
lemma b_hcs : HasCompactSupport b :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp

omit hb in
lemma hh_hcs (s : ℝ) : HasCompactSupport (hh b s) :=
  (b_hcs hsupp).mul_right

/-- Uniform decay of the heat-damped Fourier integral. -/
theorem heat_decay : ∃ K : ℝ, ∀ t : ℝ, 0 < t → ∀ x0 : ℝ,
    ‖∫ ξ : ℝ, b ξ * Complex.exp ((2 * Real.pi * (x0 * ξ) : ℝ) * Complex.I -
        ((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ))‖ * (1 + |x0| ^ 3) ≤ K := by
  have hcs := b_hcs hsupp
  obtain ⟨B0, hB0⟩ := hb.continuous.bounded_above_of_compact_support hcs
  obtain ⟨B1, hB1⟩ := (psi'_contDiff hb).continuous.bounded_above_of_compact_support hcs.deriv
  obtain ⟨B2, hB2⟩ := (psi'_contDiff (psi'_contDiff hb)).continuous.bounded_above_of_compact_support
    hcs.deriv.deriv
  obtain ⟨B3, hB3⟩ := (psi'_contDiff (psi'_contDiff (psi'_contDiff hb))).continuous.bounded_above_of_compact_support
    hcs.deriv.deriv.deriv
  have hB0' : 0 ≤ B0 := le_trans (norm_nonneg _) (hB0 0)
  have hB1' : 0 ≤ B1 := le_trans (norm_nonneg _) (hB1 0)
  have hB2' : 0 ≤ B2 := le_trans (norm_nonneg _) (hB2 0)
  have hB3' : 0 ≤ B3 := le_trans (norm_nonneg _) (hB3 0)
  set Kb := B3 + 3 * (B2 * 16) + 3 * (B1 * 600) + B0 * 30000
  refine ⟨(∫ ξ, ‖b ξ‖) + ((2 * Real.pi) ^ 3)⁻¹ * (Kb * (2 / 5)), fun t ht x0 => ?_⟩
  set s := t ^ 2
  have hs : 0 ≤ s := by positivity
  -- the integral is a Fourier transform
  have hF : (∫ ξ : ℝ, b ξ * Complex.exp ((2 * Real.pi * (x0 * ξ) : ℝ) * Complex.I -
        ((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ))) = 𝓕 (hh b s) (-x0) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext ξ
    unfold hh e0
    rw [smul_eq_mul, Complex.exp_sub, Complex.ofReal_exp]
    rw [show ((-2 * Real.pi * ξ * -x0 : ℝ) : ℂ) = ((2 * Real.pi * (x0 * ξ) : ℝ) : ℂ) by push_cast; ring]
    rw [show ((-(Real.pi * s * ξ ^ 2) : ℝ) : ℂ) = -((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ)
      by simp [s], Complex.exp_neg]
    field_simp
  rw [hF]
  have main := Real.one_add_pow_mul_norm_fourier_le (n := 3) ((hh_contDiff hb s).of_le (by simp))
    (fun k _ => integrable_iteratedDeriv (hh_contDiff hb s) (hh_hcs hsupp s) k) (-x0)
  rw [abs_neg] at main
  have hint0 : ∫ ξ, ‖hh b s ξ‖ ≤ ∫ ξ, ‖b ξ‖ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hb.continuous.integrable_of_hasCompactSupport hcs).norm
    filter_upwards with ξ
    unfold hh
    have hpos : 0 < e0 s ξ := by unfold e0; exact Real.exp_pos _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have : e0 s ξ ≤ 1 := by
      unfold e0; rw [Real.exp_le_one_iff]
      have := mul_nonneg (mul_nonneg Real.pi_pos.le hs) (sq_nonneg ξ); linarith
    nlinarith [norm_nonneg (b ξ)]
  have hpt : ∀ ξ, ‖iteratedDeriv 3 (hh b s) ξ‖ ≤ (Set.Icc (4 / 5 : ℝ) (6 / 5)).indicator
      (fun _ => Kb) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Set.Icc (4 / 5 : ℝ) (6 / 5)
    · rw [Set.indicator_of_mem hξ, hh_d3 hb]
      obtain ⟨c0, c1, c2, c3⟩ := e_bounds s hs hξ.1 hξ.2
      have n1 : ‖deriv (deriv (deriv b)) ξ * (e0 s ξ : ℂ)‖ ≤ B3 * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hB3 ξ) c0 (abs_nonneg _) hB3'
      have n2 : ‖3 * (deriv (deriv b) ξ * (e1 s ξ : ℂ))‖ ≤ 3 * (B2 * 16) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
        exact mul_le_mul (hB2 ξ) c1 (abs_nonneg _) hB2'
      have n3 : ‖3 * (deriv b ξ * (e2 s ξ : ℂ))‖ ≤ 3 * (B1 * 600) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
        exact mul_le_mul (hB1 ξ) c2 (abs_nonneg _) hB1'
      have n4 : ‖b ξ * (e3 s ξ : ℂ)‖ ≤ B0 * 30000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hB0 ξ) c3 (abs_nonneg _) hB0'
      calc _ ≤ ‖deriv (deriv (deriv b)) ξ * (e0 s ξ : ℂ) + 3 * (deriv (deriv b) ξ * (e1 s ξ : ℂ)) +
            3 * (deriv b ξ * (e2 s ξ : ℂ))‖ + ‖b ξ * (e3 s ξ : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖deriv (deriv (deriv b)) ξ * (e0 s ξ : ℂ) + 3 * (deriv (deriv b) ξ * (e1 s ξ : ℂ))‖ +
            ‖3 * (deriv b ξ * (e2 s ξ : ℂ))‖) + ‖b ξ * (e3 s ξ : ℂ)‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ ((‖deriv (deriv (deriv b)) ξ * (e0 s ξ : ℂ)‖ + ‖3 * (deriv (deriv b) ξ * (e1 s ξ : ℂ))‖) +
            ‖3 * (deriv b ξ * (e2 s ξ : ℂ))‖) + ‖b ξ * (e3 s ξ : ℂ)‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ ((B3 * 1 + 3 * (B2 * 16)) + 3 * (B1 * 600)) + B0 * 30000 := by gcongr
        _ = Kb := by ring
    · rw [Set.indicator_of_notMem hξ, hh_d3 hb]
      have h0 : b ξ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hξ (hsupp h))
      have h1 : deriv b ξ = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hξ (hsupp (tsupport_deriv_subset h)))
      have h2 : deriv (deriv b) ξ = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hξ (hsupp (tsupport_deriv_subset (tsupport_deriv_subset h))))
      have h3 : deriv (deriv (deriv b)) ξ = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hξ (hsupp (tsupport_deriv_subset (tsupport_deriv_subset
          (tsupport_deriv_subset h)))))
      simp [h0, h1, h2, h3]
  have hint3 : ∫ ξ, ‖iteratedDeriv 3 (hh b s) ξ‖ ≤ Kb * (2 / 5) := by
    calc _ ≤ ∫ ξ, (Set.Icc (4 / 5 : ℝ) (6 / 5)).indicator (fun _ => Kb) ξ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          · exact (integrableOn_const (C := Kb) (by simp)).integrable_indicator measurableSet_Icc
          · exact Filter.Eventually.of_forall hpt
      _ = Kb * (2 / 5) := by
          rw [integral_indicator_const _ measurableSet_Icc]
          simp only [measureReal_def, Real.volume_Icc, smul_eq_mul]
          rw [ENNReal.toReal_ofReal (by norm_num)]; ring
  have hK : 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ := by positivity
  calc ‖𝓕 (hh b s) (-x0)‖ * (1 + |x0| ^ 3) = (1 + |x0| ^ 3) * ‖𝓕 (hh b s) (-x0)‖ := by ring
    _ ≤ _ := main
    _ ≤ _ := by gcongr

end

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal FourierTransform

namespace MHSLR

/-- `h u = 1` for `u ≤ 1.44`, `h u = 0` for `u ≥ 2.56`. -/
noncomputable def h (u : ℝ) : ℝ := Real.smoothTransition ((256 / 100 - u) / (112 / 100))

lemma h_one {u : ℝ} (hu : u ≤ 144 / 100) : h u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma h_zero {u : ℝ} (hu : 256 / 100 ≤ u) : h u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

lemma h_contDiff : ContDiff ℝ (⊤ : ℕ∞) h :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

noncomputable def Φ {m n : ℕ} (ξ : W m n) : ℝ := h (‖ξ‖ ^ 2)

noncomputable def Ψ {m n : ℕ} (ξ : W m n) : ℂ := ((Φ ξ - Φ ((2 : ℝ) • ξ) : ℝ) : ℂ)

lemma Φ_contDiff {m n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (Φ : W m n → ℝ) :=
  h_contDiff.comp (contDiff_norm_sq ℝ)

lemma norm_two_smul {m n : ℕ} (ξ : W m n) : ‖(2 : ℝ) • ξ‖ = 2 * ‖ξ‖ := by
  rw [norm_smul]; norm_num

lemma Φ_one {m n : ℕ} {ξ : W m n} (hξ : ‖ξ‖ ≤ 12 / 10) : Φ ξ = 1 := by
  apply h_one; have := norm_nonneg ξ; nlinarith

lemma Φ_zero {m n : ℕ} {ξ : W m n} (hξ : 16 / 10 ≤ ‖ξ‖) : Φ ξ = 0 := by
  apply h_zero; nlinarith

lemma Ψ_support {m n : ℕ} (ξ : W m n) (h0 : Ψ ξ ≠ 0) : 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  by_contra hc
  apply h0
  rcases not_and_or.mp hc with h1 | h1
  · rw [not_le] at h1
    have h2 : ‖(2 : ℝ) • ξ‖ ≤ 12 / 10 := by rw [norm_two_smul]; linarith
    simp [Ψ, Φ_one h2, Φ_one (show ‖ξ‖ ≤ 12 / 10 by linarith)]
  · rw [not_le] at h1
    have h2 : 16 / 10 ≤ ‖(2 : ℝ) • ξ‖ := by rw [norm_two_smul]; linarith
    simp [Ψ, Φ_zero h2, Φ_zero (show 16 / 10 ≤ ‖ξ‖ by linarith)]

lemma Ψ_eq_one {m n : ℕ} {ξ : W m n} (h1 : 8 / 10 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ 12 / 10) : Ψ ξ = 1 := by
  have h3 : 16 / 10 ≤ ‖(2 : ℝ) • ξ‖ := by rw [norm_two_smul]; linarith
  simp [Ψ, Φ_one h2, Φ_zero h3]

/-- Telescoping. -/
lemma tel (g : ℤ → ℂ) (B : ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (g (B + 1 + i) - g (B + 1 + i - 1)) = g (B + k) - g B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : B + 1 + (k : ℤ) = B + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : B + ((k + 1 : ℕ) : ℤ) - 1 = B + k := by push_cast; ring
    rw [e1, e2]; ring

lemma tsum_tel (g : ℤ → ℂ) (A B : ℤ) (hBA : B ≤ A) (hA : ∀ j, A ≤ j → g j = 1)
    (hB : ∀ j, j ≤ B → g j = 0) : ∑' j : ℤ, (g j - g (j - 1)) = 1 := by
  set k : ℕ := (A - B).toNat with hk
  have hkA : B + (k : ℤ) = A := by rw [hk, Int.toNat_of_nonneg (by omega)]; ring
  set s : Finset ℤ := (Finset.range k).image (fun i : ℕ => B + 1 + (i : ℤ))
  have hs : ∀ j ∉ s, g j - g (j - 1) = 0 := by
    intro j hj
    by_cases h1 : j ≤ B
    · rw [hB j h1, hB (j - 1) (by omega)]; simp
    · by_cases h2 : B + 1 + k ≤ j
      · rw [hA j (by omega), hA (j - 1) (by omega)]; simp
      · exfalso; apply hj
        rw [Finset.mem_image]
        refine ⟨(j - B - 1).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]; omega
        · omega
  rw [tsum_eq_sum hs, Finset.sum_image (by intro a _ b _ hab; simpa using hab), tel, hkA,
    hA A le_rfl, hB B le_rfl]
  simp

lemma zpow_smul_norm {m n : ℕ} (ξ : W m n) (j : ℤ) :
    ‖((2 : ℝ) ^ (-j)) • ξ‖ = (2 : ℝ) ^ (-j) * ‖ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]

lemma zpow_smul_norm' {m n : ℕ} (ξ : W m n) (j : ℤ) :
    ‖((2 : ℝ) ^ j) • ξ‖ = (2 : ℝ) ^ j * ‖ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _)]

lemma Ψ_partition {m n : ℕ} (ξ : W m n) (hξ : ξ ≠ 0) :
    ∑' j : ℤ, Ψ (((2 : ℝ) ^ (-j)) • ξ) = 1 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set g : ℤ → ℂ := fun j => ((Φ (((2 : ℝ) ^ (-j)) • ξ) : ℝ) : ℂ)
  have hg : ∀ j : ℤ, Ψ (((2 : ℝ) ^ (-j)) • ξ) = g j - g (j - 1) := by
    intro j
    simp only [Ψ, g, smul_smul]
    have : (2 : ℝ) * 2 ^ (-j) = 2 ^ (-(j - 1)) := by
      rw [show -(j - 1) = 1 + -j by ring, zpow_add₀ two_ne_zero, zpow_one]
    rw [this]; push_cast; ring
  simp_rw [hg]
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 / ‖ξ‖) (one_lt_two : (1 : ℝ) < 2)
  apply tsum_tel g A (-(K : ℤ)) (by omega)
  · intro j hj
    simp only [g]
    rw [Φ_one]; · simp
    rw [zpow_smul_norm]
    have h1 : (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (-(A : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-(A : ℤ)) * ‖ξ‖ < 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]; linarith
    have := zpow_pos (show (0 : ℝ) < 2 by norm_num) (-j)
    nlinarith
  · intro j hj
    simp only [g]
    rw [Φ_zero]; · simp
    rw [zpow_smul_norm]
    have h1 : (2 : ℝ) ^ (K : ℤ) ≤ (2 : ℝ) ^ (-j) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : 2 < (2 : ℝ) ^ (K : ℤ) * ‖ξ‖ := by
      rw [zpow_natCast]; rwa [div_lt_iff₀ hn] at hK
    nlinarith

lemma Ψ_contDiff {m n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (Ψ : W m n → ℂ) := by
  unfold Ψ
  exact Complex.ofRealCLM.contDiff.comp
    (Φ_contDiff.sub (Φ_contDiff.comp (contDiff_id.const_smul (2 : ℝ))))

/-- An admissible cut-off that is identically `1` on `0.8 ≤ ‖ξ‖ ≤ 1.2`. -/
theorem cutoff_exists (m n : ℕ) :
    ∃ Ψ : W m n → ℂ, Cutoff Ψ ∧ ∀ ξ, 8 / 10 ≤ ‖ξ‖ → ‖ξ‖ ≤ 12 / 10 → Ψ ξ = 1 :=
  ⟨Ψ, ⟨Ψ_contDiff, Ψ_support, Ψ_partition⟩, fun _ h1 h2 => Ψ_eq_one h1 h2⟩


lemma Ψ_zero_small {m n : ℕ} {ξ : W m n} (hξ : ‖ξ‖ ≤ 6 / 10) : Ψ ξ = 0 := by
  have h2 : ‖(2 : ℝ) • ξ‖ ≤ 12 / 10 := by rw [norm_two_smul]; linarith
  simp [Ψ, Φ_one h2, Φ_one (show ‖ξ‖ ≤ 12 / 10 by linarith)]

lemma Ψ_zero_large {m n : ℕ} {ξ : W m n} (hξ : 16 / 10 ≤ ‖ξ‖) : Ψ ξ = 0 := by
  have h2 : 16 / 10 ≤ ‖(2 : ℝ) • ξ‖ := by rw [norm_two_smul]; linarith
  simp [Ψ, Φ_zero h2, Φ_zero hξ]

lemma sobolev_zero {m n : ℕ} (r : ℝ) (s : Fin m → ℝ) :
    sobolev (fun _ : W m n => (0 : ℂ)) r s = 0 := by
  have h1 : Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (fun _ : W m n => (0 : ℂ)) = fun _ => 0 := by
    funext ξ; simp [Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier]
  have h2 : fourierInv (fun ξ : W m n => (weight s ξ : ℂ) * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (fun _ => (0 : ℂ)) ξ) =
      fun _ => 0 := by
    funext x; simp [fourierInv, h1]
  rw [sobolev, h2]
  exact MeasureTheory.eLpNorm_fun_zero

/-- Lemma 1 of PROOF.md (dyadic part): for a symbol supported in `0.8 ≤ ‖ξ‖ ≤ 1.2`, only the
`j = 0` piece survives, and the cut-off acts as the identity on it. -/
theorem symbolNorm_eq_sobolev {m n : ℕ} (σ : W m n → ℂ)
    (hσ : ∀ ξ, σ ξ ≠ 0 → 8 / 10 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 12 / 10) (r : ℝ) (s : Fin m → ℝ) :
    symbolNorm σ Ψ r s = sobolev σ r s := by
  have h0 : (fun ξ => σ (((2 : ℝ) ^ (0 : ℤ)) • ξ) * Ψ ξ) = σ := by
    funext ξ
    by_cases hz : σ ξ = 0
    · simp [hz]
    · obtain ⟨a, b⟩ := hσ ξ hz
      simp [Ψ_eq_one a b]
  have hj : ∀ j : ℤ, j ≠ 0 → (fun ξ => σ (((2 : ℝ) ^ j) • ξ) * Ψ ξ) = fun _ => 0 := by
    intro j hj
    funext ξ
    by_cases hz : σ (((2 : ℝ) ^ j) • ξ) = 0
    · simp [hz]
    obtain ⟨a, b⟩ := hσ _ hz
    rw [zpow_smul_norm' ] at a b
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · -- j ≤ -1: ‖ξ‖ ≥ 1.6
      have hp : (2 : ℝ) ^ j ≤ 1 / 2 := by
        have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      have hpos := zpow_pos (show (0 : ℝ) < 2 by norm_num) j
      have : 16 / 10 ≤ ‖ξ‖ := by nlinarith [norm_nonneg ξ]
      simp [Ψ_zero_large this]
    · have hp : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      have : ‖ξ‖ ≤ 6 / 10 := by nlinarith [norm_nonneg ξ]
      simp [Ψ_zero_small this]
  unfold symbolNorm
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [h0]
    · rw [hj j hj0, sobolev_zero]; exact bot_le
  · exact le_iSup_of_le (0 : ℤ) (by rw [h0])


lemma heat_eq (n : ℕ) {t : ℝ} (ht : 0 < t) (x : E n) :
    heat n t x = t⁻¹ ^ n * Real.exp (-(Real.pi / t ^ 2) * ‖x‖ ^ 2) := by
  unfold heat; congr 2; field_simp

/-- The Gauss kernel has integral one. -/
lemma integral_heat (n : ℕ) {t : ℝ} (ht : 0 < t) : ∫ x, heat n t x = 1 := by
  simp_rw [heat_eq n ht]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace,
    Fintype.card_fin]
  have : Real.pi / (Real.pi / t ^ 2) = t ^ 2 := by field_simp
  rw [this, ← Real.rpow_natCast_mul (by positivity), inv_pow]
  rw [show ((2 : ℕ) : ℝ) * (n / 2) = n by push_cast; ring, Real.rpow_natCast]
  field_simp

lemma heat_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) (x : E n) : 0 ≤ heat n t x := by
  unfold heat; positivity

lemma integrable_heat (n : ℕ) {t : ℝ} (ht : 0 < t) : Integrable (heat n t) := by
  by_contra h
  have := integral_heat n ht
  rw [integral_undef h] at this
  norm_num at this

/-- Pointwise: the heat maximal function is bounded by the sup norm. -/
lemma maximal_le {n : ℕ} (f : SchwartzMap (E n) ℂ) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (x : E n) :
    maximal f x ≤ M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  unfold maximal
  apply Real.iSup_le _ hM0
  intro t
  have ht : (0 : ℝ) < t := t.2
  have hint : Integrable (fun y => heat n t (x - y) * M) :=
    ((integrable_heat n ht).comp_sub_left x).mul_const M
  calc ‖∫ y, (heat n t (x - y) : ℂ) * f y‖
      ≤ ∫ y, heat n t (x - y) * M := by
        apply norm_integral_le_of_norm_le hint
        filter_upwards with y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg n ht _)]
        exact mul_le_mul_of_nonneg_left (hM y) (heat_nonneg n ht _)
    _ = M := by
        rw [integral_mul_const, integral_sub_left_eq_self (heat n t) volume x, integral_heat n ht,
          one_mul]


lemma conv_continuous {n : ℕ} (f : SchwartzMap (E n) ℂ) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M)
    {t : ℝ} (ht : 0 < t) : Continuous fun x => ∫ y, (heat n t (x - y) : ℂ) * f y := by
  have e : (fun x => ∫ y, (heat n t (x - y) : ℂ) * f y) =
      fun x => ∫ z, (heat n t z : ℂ) * f (x - z) := by
    funext x
    rw [← integral_sub_left_eq_self (fun y => (heat n t (x - y) : ℂ) * f y) volume x]
    simp
  rw [e]
  apply continuous_of_dominated (bound := fun z => heat n t z * M)
  · intro x
    have hc : Continuous (heat n t) := by unfold heat; fun_prop
    exact ((Complex.continuous_ofReal.comp hc).mul
      (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg n ht _)]
    exact mul_le_mul_of_nonneg_left (hM _) (heat_nonneg n ht _)
  · exact (integrable_heat n ht).mul_const M
  · filter_upwards with z
    exact continuous_const.mul (f.continuous.comp (continuous_id.sub continuous_const))

lemma conv_le {n : ℕ} (f : SchwartzMap (E n) ℂ) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) (x : E n)
    {t : ℝ} (ht : 0 < t) : ‖∫ y, (heat n t (x - y) : ℂ) * f y‖ ≤ M := by
  have hint : Integrable (fun y => heat n t (x - y) * M) :=
    ((integrable_heat n ht).comp_sub_left x).mul_const M
  calc ‖∫ y, (heat n t (x - y) : ℂ) * f y‖
      ≤ ∫ y, heat n t (x - y) * M := by
        apply norm_integral_le_of_norm_le hint
        filter_upwards with y
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heat_nonneg n ht _)]
        exact mul_le_mul_of_nonneg_left (hM y) (heat_nonneg n ht _)
    _ = M := by
        rw [integral_mul_const, integral_sub_left_eq_self (heat n t) volume x, integral_heat n ht,
          one_mul]

lemma maximal_measurable {n : ℕ} (f : SchwartzMap (E n) ℂ) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) :
    Measurable (maximal f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
  · intro x
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact conv_le f M hM x t.2
  · intro t
    exact (conv_continuous f M hM t.2).norm.lowerSemicontinuous

/-- `‖f‖_{H^∞} ≤ sup |f|` for the heat-maximal quasi-norm of the statement. -/
theorem hardy_top_le {n : ℕ} (f : SchwartzMap (E n) ℂ) (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) :
    hardy f ⊤ ≤ ENNReal.ofReal M := by
  unfold hardy
  rw [eLpNorm_exponent_top (maximal_measurable f M hM).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards with x
  have h0 : 0 ≤ maximal f x := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact maximal_le f M hM x


/-- `ℝ × ℝ ≃ᵐ (ℝ¹)²`, `(a, b) ↦ (a, b)` in blocks. -/
noncomputable def Le : (ℝ × ℝ) ≃ᵐ W 2 1 :=
  MeasurableEquiv.finTwoArrow.symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodUnique (Fin 2) (Fin 1)).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 2 × Fin 1 → ℝ)))

lemma Le_mp : MeasurePreserving Le volume volume :=
  ((volume_preserving_finTwoArrow ℝ).symm _).trans
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2 × Fin 1)).symm)

/-- The one-dimensional point `a ∈ ℝ¹`. -/
noncomputable def blk (a : ℝ) : E 1 := WithLp.toLp 2 fun _ => a

lemma Le_apply (p : ℝ × ℝ) (k : Fin 2) (i : Fin 1) :
    WithLp.ofLp (Le p) (k, i) = ![p.1, p.2] k := by
  fin_cases k <;> fin_cases i <;> rfl

lemma block_Le0 (p : ℝ × ℝ) : block (Le p) 0 = blk p.1 := by
  ext i; simp [block, blk, Le_apply]

lemma block_Le1 (p : ℝ × ℝ) : block (Le p) 1 = blk p.2 := by
  ext i; simp [block, blk, Le_apply]

/-- Lemma 2 of PROOF.md: a tensor symbol gives a product of two linear multipliers. -/
theorem T_tensor (A B : ℝ → ℂ) (σ : W 2 1 → ℂ) (hσ : ∀ p, σ (Le p) = A p.1 * B p.2)
    (f : Fin 2 → SchwartzMap (E 1) ℂ) (x : E 1) :
    T σ f x =
      (∫ a : ℝ, A a * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 0 : E 1 → ℂ) (blk a) *
          Complex.exp ((2 * Real.pi * (inner ℝ x (blk a) : ℝ) : ℂ) * Complex.I)) *
      (∫ b : ℝ, B b * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk b) *
          Complex.exp ((2 * Real.pi * (inner ℝ x (blk b) : ℝ) : ℂ) * Complex.I)) := by
  unfold T
  refine (Le_mp.integral_comp' _).symm.trans ?_
  have h : ∀ p : ℝ × ℝ,
      σ (Le p) * (∏ k, Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f k : E 1 → ℂ) (block (Le p) k)) *
        Complex.exp ((2 * Real.pi * (inner ℝ x (∑ k, block (Le p) k) : ℝ) : ℂ) * Complex.I) =
      (A p.1 * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 0 : E 1 → ℂ) (blk p.1) *
          Complex.exp ((2 * Real.pi * (inner ℝ x (blk p.1) : ℝ) : ℂ) * Complex.I)) *
      (B p.2 * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk p.2) *
          Complex.exp ((2 * Real.pi * (inner ℝ x (blk p.2) : ℝ) : ℂ) * Complex.I)) := by
    intro p
    rw [hσ, Fin.prod_univ_two, Fin.sum_univ_two, block_Le0, block_Le1, inner_add_right]
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (((inner ℝ x (blk p.1) + inner ℝ x (blk p.2) : ℝ)) : ℂ) *
        Complex.I = 2 * (Real.pi : ℂ) * ((inner ℝ x (blk p.1) : ℝ) : ℂ) * Complex.I +
        2 * (Real.pi : ℂ) * ((inner ℝ x (blk p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [h]
  exact integral_prod_mul
    (fun a : ℝ => A a * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 0 : E 1 → ℂ) (blk a) *
      Complex.exp ((2 * Real.pi * (inner ℝ x (blk a) : ℝ) : ℂ) * Complex.I))
    (fun b : ℝ => B b * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk b) *
      Complex.exp ((2 * Real.pi * (inner ℝ x (blk b) : ℝ) : ℂ) * Complex.I))


lemma inner_Le (p q : ℝ × ℝ) : inner ℝ (Le p) (Le q) = p.1 * q.1 + p.2 * q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Le_apply, mul_comm]

lemma norm_blk (t : ℝ) : ‖blk t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]; simp [blk, Real.sqrt_sq_eq_abs]

/-- One-dimensional Fourier transform and its inverse, in the source's normalisation. -/
lemma fourier_tensor (a b : ℝ → ℂ) (F : W 2 1 → ℂ) (hF : ∀ p, F (Le p) = a p.1 * b p.2)
    (q : ℝ × ℝ) : Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier F (Le q) = F1 a q.1 * F1 b q.2 := by
  unfold Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier
  refine (Le_mp.integral_comp' _).symm.trans ?_
  have h : ∀ p : ℝ × ℝ, Complex.exp (-(2 * Real.pi * (inner ℝ (Le p) (Le q) : ℝ) : ℂ) *
      Complex.I) * F (Le p) =
      (Complex.exp (-(2 * Real.pi * (p.1 * q.1) : ℝ) * Complex.I) * a p.1) *
      (Complex.exp (-(2 * Real.pi * (p.2 * q.2) : ℝ) * Complex.I) * b p.2) := by
    intro p
    rw [hF, inner_Le, ← mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [h]
  exact integral_prod_mul
    (fun u : ℝ => Complex.exp (-(2 * Real.pi * (u * q.1) : ℝ) * Complex.I) * a u)
    (fun u : ℝ => Complex.exp (-(2 * Real.pi * (u * q.2) : ℝ) * Complex.I) * b u)

/-- The 1D Bessel weight. -/

lemma weight_Le (s : Fin 2 → ℝ) (q : ℝ × ℝ) : weight s (Le q) = w1 (s 0) q.1 * w1 (s 1) q.2 := by
  simp [weight, Fin.prod_univ_two, block_Le0, block_Le1, norm_blk, w1]

lemma fourierInv_tensor (A B : ℝ → ℂ) (H : W 2 1 → ℂ) (hH : ∀ q, H (Le q) = A q.1 * B q.2)
    (p : ℝ × ℝ) : fourierInv H (Le p) = G1 A p.1 * G1 B p.2 := by
  unfold fourierInv
  refine (Le_mp.integral_comp' _).symm.trans ?_
  have h : ∀ q : ℝ × ℝ, Complex.exp ((2 * Real.pi * (inner ℝ (Le p) (Le q) : ℝ) : ℂ) *
      Complex.I) * H (Le q) =
      (Complex.exp ((2 * Real.pi * (p.1 * q.1) : ℝ) * Complex.I) * A q.1) *
      (Complex.exp ((2 * Real.pi * (p.2 * q.2) : ℝ) * Complex.I) * B q.2) := by
    intro q
    rw [hH, inner_Le, ← mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [h]
  exact integral_prod_mul
    (fun u : ℝ => Complex.exp ((2 * Real.pi * (p.1 * u) : ℝ) * Complex.I) * A u)
    (fun u : ℝ => Complex.exp ((2 * Real.pi * (p.2 * u) : ℝ) * Complex.I) * B u)

/-- Lemma 1 (tensor part), pointwise: the Sobolev integrand of a tensor symbol is the tensor of
the one-dimensional Sobolev integrands. -/
theorem sobolev_integrand_tensor (a b : ℝ → ℂ) (F : W 2 1 → ℂ) (hF : ∀ p, F (Le p) = a p.1 * b p.2)
    (s : Fin 2 → ℝ) (p : ℝ × ℝ) :
    fourierInv (fun ξ => (weight s ξ : ℂ) * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier F ξ) (Le p) =
      G1 (fun t => (w1 (s 0) t : ℂ) * F1 a t) p.1 * G1 (fun t => (w1 (s 1) t : ℂ) * F1 b t) p.2 := by
  apply fourierInv_tensor
  intro q
  rw [weight_Le, fourier_tensor a b F hF]
  push_cast; ring

theorem eLpNorm_tensor (g₁ g₂ : ℝ → ℂ) (h₁ : Measurable g₁) (h₂ : Measurable g₂) {r : ℝ}
    (hr : 0 < r) :
    eLpNorm (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) (ENNReal.ofReal r) volume =
      eLpNorm g₁ (ENNReal.ofReal r) volume * eLpNorm g₂ (ENNReal.ofReal r) volume := by
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) :=
    (h₁.comp measurable_fst).mul (h₂.comp measurable_snd)
  rw [eLpNorm_eq_eLpNorm' hr0 hrt hm.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hr0 hrt h₁.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hr0 hrt h₂.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofReal hr.le]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  exact lintegral_prod_mul (μ := volume) (ν := volume)
    ((h₁.eNorm.pow_const r).aemeasurable) ((h₂.eNorm.pow_const r).aemeasurable)


lemma meas_param (k : ℝ → ℝ → ℂ) (hk : Measurable (Function.uncurry k)) :
    Measurable (fun t => ∫ u, k t u) :=
  (MeasureTheory.StronglyMeasurable.integral_prod_right (ν := volume)
    hk.stronglyMeasurable).measurable

lemma F1_meas (a : ℝ → ℂ) (ha : Measurable a) : Measurable (F1 a) := by
  apply meas_param (fun t u => Complex.exp (-(2 * Real.pi * (u * t) : ℝ) * Complex.I) * a u)
  apply Measurable.mul
  · fun_prop
  · exact ha.comp measurable_snd

lemma G1_meas (a : ℝ → ℂ) (ha : Measurable a) : Measurable (G1 a) := by
  apply meas_param (fun t u => Complex.exp ((2 * Real.pi * (t * u) : ℝ) * Complex.I) * a u)
  apply Measurable.mul
  · fun_prop
  · exact ha.comp measurable_snd

lemma w1_meas (s : ℝ) : Measurable (w1 s) := by unfold w1; fun_prop

/-- Lemma 1 of PROOF.md (tensor part): the Sobolev norm of a tensor symbol is the product of the
one-dimensional Sobolev norms. -/
theorem sobolev_tensor (a b : ℝ → ℂ) (ha : Measurable a) (hb : Measurable b) (F : W 2 1 → ℂ)
    (hF : ∀ p, F (Le p) = a p.1 * b p.2) (s : Fin 2 → ℝ) {r : ℝ} (hr : 0 < r) :
    sobolev F r s =
      eLpNorm (G1 (fun t => (w1 (s 0) t : ℂ) * F1 a t)) (ENNReal.ofReal r) volume *
      eLpNorm (G1 (fun t => (w1 (s 1) t : ℂ) * F1 b t)) (ENNReal.ofReal r) volume := by
  set g₁ := G1 (fun t => (w1 (s 0) t : ℂ) * F1 a t)
  set g₂ := G1 (fun t => (w1 (s 1) t : ℂ) * F1 b t)
  have hg₁ : Measurable g₁ :=
    G1_meas _ ((Complex.measurable_ofReal.comp (w1_meas _)).mul (F1_meas a ha))
  have hg₂ : Measurable g₂ :=
    G1_meas _ ((Complex.measurable_ofReal.comp (w1_meas _)).mul (F1_meas b hb))
  set H := fourierInv (fun ξ => (weight s ξ : ℂ) * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier F ξ)
  have hHL : H ∘ Le = fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2 := by
    funext p; exact sobolev_integrand_tensor a b F hF s p
  have hm : Measurable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) :=
    (hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)
  have hH : H = (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) ∘ Le.symm := by
    rw [← hHL]; funext ξ; simp
  have hHm : Measurable H := by rw [hH]; exact hm.comp Le.symm.measurable
  show eLpNorm H (ENNReal.ofReal r) volume = _
  rw [← eLpNorm_comp_measurePreserving hHm.aestronglyMeasurable Le_mp, hHL]
  exact eLpNorm_tensor g₁ g₂ hg₁ hg₂ hr

/-- The tensor symbol `σ(ξ₁, ξ₂) = a(ξ₁) b(ξ₂)` on `(ℝ¹)²`. -/
noncomputable def tens (a b : ℝ → ℂ) : W 2 1 → ℂ :=
  fun ξ => a (WithLp.ofLp ξ (0, 0)) * b (WithLp.ofLp ξ (1, 0))

lemma tens_Le (a b : ℝ → ℂ) (p : ℝ × ℝ) : tens a b (Le p) = a p.1 * b p.2 := by
  simp [tens, Le_apply]

lemma tens_symbol (a b : ℝ → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (Ma Mb : ℝ) (hMa : ∀ t, ‖a t‖ ≤ Ma) (hMb : ∀ t, ‖b t‖ ≤ Mb) : Symbol (tens a b) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (tens a b) := by
    unfold tens
    exact (ha.comp (EuclideanSpace.proj ((0, 0) : Fin 2 × Fin 1)).contDiff).mul
      (hb.comp (EuclideanSpace.proj ((1, 0) : Fin 2 × Fin 1)).contDiff)
  refine ⟨hc.continuous.measurable, ⟨Ma * Mb, fun ξ => ?_⟩, hc.contDiffOn⟩
  unfold tens
  rw [norm_mul]
  exact mul_le_mul (hMa _) (hMb _) (norm_nonneg _) (le_trans (norm_nonneg _) (hMa 0))

lemma norm_sq_W21 (ξ : W 2 1) :
    ‖ξ‖ ^ 2 = (WithLp.ofLp ξ (0, 0)) ^ 2 + (WithLp.ofLp ξ (1, 0)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [sq_abs]

lemma tens_support (a b : ℝ → ℂ) (ha : ∀ t, a t ≠ 0 → 9 / 10 ≤ t ∧ t ≤ 11 / 10)
    (hb : ∀ t, b t ≠ 0 → |t| ≤ 1 / 10) (ξ : W 2 1) (h : tens a b ξ ≠ 0) :
    8 / 10 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 12 / 10 := by
  unfold tens at h
  obtain ⟨h1, h2⟩ := ha _ (left_ne_zero_of_mul h)
  have h3 := hb _ (right_ne_zero_of_mul h)
  have hsq := norm_sq_W21 ξ
  have h4 : (WithLp.ofLp ξ (1, 0)) ^ 2 ≤ 1 / 100 := by
    have := sq_abs (WithLp.ofLp ξ (1, 0))
    nlinarith [abs_nonneg (WithLp.ofLp ξ (1, 0))]
  have hn := norm_nonneg ξ
  constructor <;> nlinarith [sq_nonneg (WithLp.ofLp ξ (1, 0))]

/-- If `f̂ = 1` on the support of `A`, the one-dimensional factor of `T_tensor` is `A^∨(x)`. -/
lemma factor_eq_inv (A : ℝ → ℂ) (g : SchwartzMap (E 1) ℂ)
    (hg : ∀ t, A t ≠ 0 → Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (g : E 1 → ℂ) (blk t) = 1) (x : E 1) :
    (∫ a : ℝ, A a * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (g : E 1 → ℂ) (blk a) *
        Complex.exp ((2 * Real.pi * (inner ℝ x (blk a) : ℝ) : ℂ) * Complex.I)) =
      ∫ a : ℝ, A a * Complex.exp ((2 * Real.pi * (inner ℝ x (blk a) : ℝ) : ℂ) * Complex.I) := by
  congr 1; funext a
  by_cases h : A a = 0
  · simp [h]
  · rw [hg a h, mul_one]

/-- If moreover `B · ĝ₂ = ĝ₂` (i.e. `θ = 1` on the support of `ĝ₂`), then
`T σ (f₁, f₂) = A^∨ · T_θ f₂`, the reduction used in §4 of PROOF.md. -/
theorem T_reduction (A B : ℝ → ℂ) (σ : W 2 1 → ℂ) (hσ : ∀ p, σ (Le p) = A p.1 * B p.2)
    (f : Fin 2 → SchwartzMap (E 1) ℂ)
    (h0 : ∀ t, A t ≠ 0 → Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 0 : E 1 → ℂ) (blk t) = 1)
    (h1 : ∀ t, B t * Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk t) = Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk t))
    (x : E 1) :
    T σ f x =
      (∫ a : ℝ, A a * Complex.exp ((2 * Real.pi * (inner ℝ x (blk a) : ℝ) : ℂ) * Complex.I)) *
      (∫ b : ℝ, Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f 1 : E 1 → ℂ) (blk b) *
          Complex.exp ((2 * Real.pi * (inner ℝ x (blk b) : ℝ) : ℂ) * Complex.I)) := by
  rw [T_tensor A B σ hσ f x, factor_eq_inv A (f 0) h0 x]
  congr 2; funext b; rw [h1]

/-- Fixed cut-off `θ` in the second variable: `θ = 1` on `|t| ≤ 1/20`, `θ = 0` on `|t| ≥ 1/10`. -/
noncomputable def θ (t : ℝ) : ℂ :=
  ((Real.smoothTransition ((1 / 100 - t ^ 2) / (3 / 400)) : ℝ) : ℂ)

lemma θ_contDiff : ContDiff ℝ (⊤ : ℕ∞) θ := by
  unfold θ
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

lemma θ_bound (t : ℝ) : ‖θ t‖ ≤ 1 := by
  unfold θ
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma θ_one {t : ℝ} (ht : |t| ≤ 1 / 20) : θ t = 1 := by
  unfold θ
  rw [Real.smoothTransition.one_of_one_le]; · simp
  rw [le_div_iff₀ (by norm_num)]
  have : t ^ 2 ≤ 1 / 400 := by
    have h := sq_abs t
    nlinarith [abs_nonneg t]
  linarith

lemma θ_support (t : ℝ) (h : θ t ≠ 0) : |t| ≤ 1 / 10 := by
  by_contra hc
  rw [not_le] at hc
  apply h
  unfold θ
  rw [Real.smoothTransition.zero_of_nonpos]; · simp
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have : 1 / 100 < t ^ 2 := by
    have h := sq_abs t
    nlinarith [abs_nonneg t]
  linarith


/-- The statement's Fourier transform is Mathlib's `𝓕`. -/
lemma fourier_eq_mathlib_apply {n : ℕ} (f : E n → ℂ) (w : E n) :
    Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier f w = 𝓕 f w := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast; ring

lemma fourier_eq_mathlib {n : ℕ} (f : E n → ℂ) :
    Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier f = 𝓕 f :=
  funext (fourier_eq_mathlib_apply f)

noncomputable def Bk : ℝ ≃ᵐ E 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma Bk_mp : MeasurePreserving Bk volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm

lemma Bk_eq (v : ℝ) : Bk v = blk v := rfl

/-- Fourier inversion in the statement's normalisation, for Schwartz `f` on `ℝ¹`: the second
factor in `T_reduction` is `f` itself. -/
theorem inversion_blk (f : SchwartzMap (E 1) ℂ) (x : E 1) :
    (∫ v : ℝ, Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f : E 1 → ℂ) (blk v) *
        Complex.exp ((2 * Real.pi * (inner ℝ x (blk v) : ℝ) : ℂ) * Complex.I)) = f x := by
  have hinv : 𝓕⁻ (𝓕 (f : E 1 → ℂ)) x = f x := by
    rw [f.continuous.fourierInv_fourier_eq f.integrable]
    exact (SchwartzMap.fourier_coe f) ▸ (𝓕 f).integrable
  rw [← hinv, Real.fourierInv_eq', fourier_eq_mathlib]
  refine (Bk_mp.integral_comp' (g := fun w : E 1 => 𝓕 (f : E 1 → ℂ) w *
      Complex.exp ((2 * Real.pi * (inner ℝ x w : ℝ) : ℂ) * Complex.I))).trans ?_
  congr 1; funext w
  rw [smul_eq_mul, mul_comm, real_inner_comm]; push_cast; ring_nf


end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MHSLR

/-- `E 1 ≃ ℝ`. -/
noncomputable def eE : E 1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

lemma eE_blk (v : ℝ) : eE (blk v) = v := rfl

lemma norm_E1 (y : E 1) : ‖y‖ = |eE y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

lemma eE_sub (x : E 1) (v : ℝ) : eE (x - blk v) = eE x - v := by
  rw [map_sub, eE_blk]

section
variable (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hsupp : tsupport b ⊆ Set.Icc (4 / 5) (6 / 5))

/-- `b` as a Schwartz function. -/
noncomputable def bS : 𝓢(ℝ, ℂ) := (b_hcs hsupp).toSchwartzMap hb

/-- `f₁ = b^∨`, transported to `ℝ¹`. -/
noncomputable def f1S : SchwartzMap (E 1) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eE (𝓕⁻ (bS b hb hsupp))

lemma f1S_blk (v : ℝ) :
    f1S b hb hsupp (blk v) = ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * (ξ * v) : ℝ) * Complex.I) * b ξ := by
  unfold f1S
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, eE_blk,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1; funext ξ
  rw [smul_eq_mul]
  simp [bS, mul_comm]

/-- The heat convolution of `f₁` is the heat-damped Fourier integral of `b`. -/
lemma conv_f1 (t : ℝ) (ht : 0 < t) (x : E 1) :
    ∫ y, (heat 1 t (x - y) : ℂ) * f1S b hb hsupp y =
      ∫ ξ : ℝ, b ξ * Complex.exp ((2 * Real.pi * (eE x * ξ) : ℝ) * Complex.I -
        ((Real.pi * t ^ 2 * ξ ^ 2 : ℝ) : ℂ)) := by
  have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport (b_hcs hsupp)
  refine (Bk_mp.integral_comp' (fun y => (heat 1 t (x - y) : ℂ) * f1S b hb hsupp y)).symm.trans ?_
  refine Eq.trans ?_ (heat_conv_fourierInv b hbi t ht (eE x))
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hh : heat 1 t (x - blk v) = heat1 t (eE x - v) := by
    unfold heat heat1
    rw [norm_E1, eE_sub, pow_one, div_pow, sq_abs, ← div_pow]
  show (heat 1 t (x - Bk v) : ℂ) * f1S b hb hsupp (Bk v) = _
  rw [Bk_eq, hh, f1S_blk]

/-- Pointwise decay of the heat maximal function of `f₁`. -/
theorem maximal_f1_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E 1,
    maximal (f1S b hb hsupp) x ≤ K / (1 + ‖x‖ ^ 3) := by
  obtain ⟨K, hK⟩ := heat_decay hb hsupp
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 1 one_pos 0)
  refine ⟨K, hK0, fun x => ?_⟩
  unfold maximal
  apply Real.iSup_le _ (by positivity)
  intro t
  rw [conv_f1 b hb hsupp t t.2 x, norm_E1, le_div_iff₀ (by positivity)]
  exact hK t t.2 (eE x)

end

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MHSLR

lemma cube_le (a : ℝ) (ha : 0 ≤ a) : (1 + a) ^ 3 ≤ 4 * (1 + a ^ 3) := by
  rcases le_total a 1 with h | h
  · nlinarith [mul_le_mul h h ha zero_le_one, pow_le_one₀ (n := 3) ha h]
  · nlinarith [mul_le_mul h h zero_le_one ha, sq_nonneg a, mul_nonneg ha (sq_nonneg (a - 1))]

/-- `eLpNorm` of `K/(1+‖x‖³)` on `ℝ¹` is finite for the exponent `3/8`. -/
lemma eLpNorm_decay_lt_top (K : ℝ) (hK : 0 ≤ K) :
    eLpNorm (fun x : E 1 => K / (1 + ‖x‖ ^ 3)) (ENNReal.ofReal (3 / 8)) volume < ⊤ := by
  have hcont : Continuous (fun x : E 1 => K / (1 + ‖x‖ ^ 3)) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 3))
      (fun x => (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 3).ne')
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
    hcont.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
  apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
  apply ne_of_lt
  have hI : Integrable (fun x : E 1 => (4 * K) ^ (3 / 8 : ℝ) * (1 + ‖x‖) ^ (-(9 / 8 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have hpt : ∀ x : E 1, (K / (1 + ‖x‖ ^ 3)) ^ (3 / 8 : ℝ) ≤
      (4 * K) ^ (3 / 8 : ℝ) * (1 + ‖x‖) ^ (-(9 / 8 : ℝ)) := by
    intro x
    have ha := norm_nonneg x
    have h1 : K / (1 + ‖x‖ ^ 3) ≤ 4 * K * ((1 + ‖x‖) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [cube_le ‖x‖ ha]
    calc (K / (1 + ‖x‖ ^ 3)) ^ (3 / 8 : ℝ) ≤ (4 * K * ((1 + ‖x‖) ^ 3)⁻¹) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (4 * K) ^ (3 / 8 : ℝ) * (1 + ‖x‖) ^ (-(9 / 8 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
          norm_num
  calc (∫⁻ x : E 1, ‖K / (1 + ‖x‖ ^ 3)‖ₑ ^ (3 / 8 : ℝ)) =
        ∫⁻ x : E 1, ENNReal.ofReal ((K / (1 + ‖x‖ ^ 3)) ^ (3 / 8 : ℝ)) := by
        congr 1; funext x
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
          (by norm_num)]
    _ ≤ ∫⁻ x : E 1, ENNReal.ofReal ((4 * K) ^ (3 / 8 : ℝ) * (1 + ‖x‖) ^ (-(9 / 8 : ℝ))) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ < ⊤ := hI.lintegral_lt_top

/-- **R2.** The Hardy quasi-norm of `f₁` with exponent `3/8` is finite. -/
theorem hardy_f1_lt_top (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hsupp : tsupport b ⊆ Set.Icc (4 / 5) (6 / 5)) :
    hardy (f1S b hb hsupp) (ENNReal.ofReal (3 / 8)) < ⊤ := by
  obtain ⟨K, hK0, hK⟩ := maximal_f1_le b hb hsupp
  set f := f1S b hb hsupp
  have hM : ∀ y, ‖f y‖ ≤ (SchwartzMap.seminorm ℂ 0 0) f := fun y =>
    SchwartzMap.norm_le_seminorm ℂ f y
  have hmeas := maximal_measurable f _ hM
  unfold hardy
  refine lt_of_le_of_lt (eLpNorm_mono_real hmeas.aestronglyMeasurable (fun x => ?_))
    (eLpNorm_decay_lt_top K hK0)
  have h0 : 0 ≤ maximal f x := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact hK x

end MHSLR

end

section
open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace MHSLR

noncomputable def st := Real.smoothTransition

/-- Real bump on `[lo, hi]`, equal to `1` on `[lo + 1/20, hi − 1/20]`. -/
noncomputable def bumpR (lo hi u : ℝ) : ℝ := st (20 * (u - lo)) * st (20 * (hi - u))

lemma bumpR_contDiff (lo hi : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpR lo hi) := by
  unfold bumpR st
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id))))

lemma bumpR_nonneg (lo hi u : ℝ) : 0 ≤ bumpR lo hi u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bumpR_le_one (lo hi u : ℝ) : bumpR lo hi u ≤ 1 := by
  unfold bumpR st
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma bumpR_support (lo hi : ℝ) : Function.support (bumpR lo hi) ⊆ Set.Icc lo hi := by
  intro u hu
  by_contra h
  apply hu
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  unfold bumpR st
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 20 * (hi - u) ≤ 0), mul_zero]

lemma bumpR_one (lo hi u : ℝ) (h1 : lo + 1 / 20 ≤ u) (h2 : u ≤ hi - 1 / 20) : bumpR lo hi u = 1 := by
  unfold bumpR st
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le
    (by linarith), one_mul]

lemma bumpR_tsupport (lo hi : ℝ) : tsupport (bumpR lo hi) ⊆ Set.Icc lo hi :=
  closure_minimal (bumpR_support lo hi) isClosed_Icc

/-- Complex bumps `ψ` (on `[0.9,1.1]`) and `b` (on `[0.8,1.2]`, `= 1` on `[0.85,1.15]`). -/
noncomputable def psiF (u : ℝ) : ℂ := (bumpR (9 / 10) (11 / 10) u : ℂ)
noncomputable def bF (u : ℝ) : ℂ := (bumpR (4 / 5) (6 / 5) u : ℂ)

lemma psiF_contDiff : ContDiff ℝ (⊤ : ℕ∞) psiF :=
  Complex.ofRealCLM.contDiff.comp (bumpR_contDiff _ _)
lemma bF_contDiff : ContDiff ℝ (⊤ : ℕ∞) bF :=
  Complex.ofRealCLM.contDiff.comp (bumpR_contDiff _ _)

lemma ofReal_tsupport {f : ℝ → ℝ} : tsupport (fun u => (f u : ℂ)) = tsupport f := by
  unfold tsupport; congr 1; ext u; simp

lemma psiF_tsupport : tsupport psiF ⊆ Set.Icc (9 / 10) (11 / 10) := by
  unfold psiF; rw [ofReal_tsupport]; exact bumpR_tsupport _ _
lemma bF_tsupport : tsupport bF ⊆ Set.Icc (4 / 5) (6 / 5) := by
  unfold bF; rw [ofReal_tsupport]; exact bumpR_tsupport _ _

lemma bF_one {u : ℝ} (h : psiF u ≠ 0) : bF u = 1 := by
  have hu : u ∈ Set.Icc (9 / 10 : ℝ) (11 / 10) :=
    bumpR_support _ _ (by intro h0; apply h; simp [psiF, h0])
  unfold bF; rw [bumpR_one _ _ _ (by linarith [hu.1]) (by linarith [hu.2])]; simp

/-- The kernel `κ = ψ^∨`. -/
noncomputable def kap (y : ℝ) : ℂ := G1 psiF y

lemma kap_eq : kap = 𝓕⁻ psiF := by funext y; rw [kap, G1_eq]

lemma kap_decay : ∃ K : ℝ, ∀ y, ‖kap y‖ * (1 + |y| ^ 3) ≤ K := by
  have hcs := psi_hcs psiF_tsupport
  refine ⟨(∫ v, ‖psiF v‖) + ((2 * Real.pi) ^ 3)⁻¹ * ∫ v, ‖iteratedDeriv 3 psiF v‖, fun y => ?_⟩
  have := Real.one_add_pow_mul_norm_fourier_le (n := 3) (psiF_contDiff.of_le (by simp))
    (fun k _ => integrable_iteratedDeriv psiF_contDiff hcs k) (-y)
  rw [abs_neg] at this
  rw [kap_eq, Real.fourierInv_eq_fourier_neg, mul_comm]
  exact this

lemma kap_continuous : Continuous kap := by
  have hcs := psi_hcs psiF_tsupport
  have e : kap = ⇑(𝓕⁻ (hcs.toSchwartzMap psiF_contDiff) : 𝓢(ℝ, ℂ)) := by
    rw [kap_eq, SchwartzMap.fourierInv_coe]; rfl
  rw [e]; exact SchwartzMap.continuous _

lemma kap_zero : (1 / 10 : ℝ) ≤ ‖kap 0‖ := by
  have h0 : kap 0 = ((∫ u, bumpR (9 / 10) (11 / 10) u : ℝ) : ℂ) := by
    unfold kap G1 psiF
    rw [← integral_complex_ofReal]
    congr 1; funext u; simp
  have hint : Integrable (bumpR (9 / 10) (11 / 10)) :=
    (bumpR_contDiff _ _).continuous.integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (bumpR_tsupport _ _))
  have hlow : (1 / 10 : ℝ) ≤ ∫ u, bumpR (9 / 10) (11 / 10) u := by
    calc (1 / 10 : ℝ) = ∫ u, (Set.Icc (19 / 20 : ℝ) (21 / 20)).indicator (fun _ => (1 : ℝ)) u := by
          rw [integral_indicator_const _ measurableSet_Icc]
          simp only [measureReal_def, Real.volume_Icc, smul_eq_mul, mul_one]
          rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
      _ ≤ _ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) hint
            (Filter.Eventually.of_forall fun u => ?_)
          · by_cases hu : u ∈ Set.Icc (19 / 20 : ℝ) (21 / 20)
            · rw [Set.indicator_of_mem hu]; norm_num
            · rw [Set.indicator_of_notMem hu]; simp
          · by_cases hu : u ∈ Set.Icc (19 / 20 : ℝ) (21 / 20)
            · rw [Set.indicator_of_mem hu, bumpR_one _ _ _ (by linarith [hu.1]) (by linarith [hu.2])]
            · rw [Set.indicator_of_notMem hu]; exact bumpR_nonneg _ _ _
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact hlow

/-- `|κ| ≥ 1/20` near `0`. -/
lemma kap_near_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y| < δ → (1 / 20 : ℝ) ≤ ‖kap y‖ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp kap_continuous 0 (1 / 20) (by norm_num)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have h1 := h y (by rw [Real.dist_eq, sub_zero]; exact hy)
  rw [dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (kap 0) (kap y)
  rw [norm_sub_rev] at h1
  have := kap_zero
  linarith

end MHSLR

end

section
namespace MHSLR

/-- Lemma 3, pointwise step of the L¹ lower bound: on the cell of the `k₀`-th translate,
`|Σ c_k v_k| ≥ |v_{k₀}| − Σ_{j ≠ k₀} |v_j|` when `|c_k| = 1`. -/
theorem norm_sum_ge {N : ℕ} (c v : Fin N → ℂ) (hc : ∀ k, ‖c k‖ = 1) (k₀ : Fin N) :
    ‖v k₀‖ - ∑ j ∈ Finset.univ.erase k₀, ‖v j‖ ≤ ‖∑ k, c k * v k‖ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have h1 : ‖∑ j ∈ Finset.univ.erase k₀, c j * v j‖ ≤ ∑ j ∈ Finset.univ.erase k₀, ‖v j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, hc, one_mul]
  have h2 : ‖c k₀ * v k₀‖ = ‖v k₀‖ := by rw [norm_mul, hc, one_mul]
  set S := ∑ j ∈ Finset.univ.erase k₀, c j * v j
  have h4 : ‖v k₀‖ ≤ ‖c k₀ * v k₀ + S‖ + ‖S‖ := by
    rw [← h2]
    calc ‖c k₀ * v k₀‖ = ‖(c k₀ * v k₀ + S) - S‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖c k₀ * v k₀ + S‖ + ‖S‖ := norm_sub_le _ _
  linarith


open MeasureTheory

/-- The cells `I_k = (ℓk − ℓ/2, ℓk + ℓ/2]`. -/
noncomputable def cell (ℓ : ℝ) {N : ℕ} (k : Fin N) : Set ℝ := Set.Ioc (ℓ * k - ℓ / 2) (ℓ * k + ℓ / 2)

lemma cell_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} :
    Set.Pairwise ((Finset.univ : Finset (Fin N)) : Set (Fin N)) (Function.onFun Disjoint (cell ℓ)) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  simp only [cell, Set.mem_Ioc] at hy hy'
  rcases lt_or_gt_of_ne hjk with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith

lemma sum_cells_le {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (h : ℝ → ℝ) (hh : Integrable h) (h0 : ∀ y, 0 ≤ h y) :
    ∑ k : Fin N, ∫ y in cell ℓ k, h y ≤ ∫ y, h y := by
  rw [← integral_biUnion_finset (s := cell ℓ) Finset.univ (fun k _ => by unfold cell; exact measurableSet_Ioc) (cell_disjoint hℓ)
    (fun _ _ => hh.integrableOn)]
  exact setIntegral_le_integral hh (Filter.Eventually.of_forall h0)

lemma cell_translate (ℓ : ℝ) (hℓ : 0 < ℓ) {N : ℕ} (k : Fin N) (G : ℝ → ℝ) :
    ∫ y in cell ℓ k, G (y - ℓ * k) = ∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), G z := by
  have h1 : ℓ * k - ℓ / 2 ≤ ℓ * k + ℓ / 2 := by linarith
  have h2 : -(ℓ / 2) ≤ ℓ / 2 := by linarith
  rw [cell, ← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_comp_sub_right G]
  congr 1 <;> ring


/-- Generic cell lower bound. -/
theorem cells_lower (G : ℝ → ℝ) (hG : Integrable G) (hG0 : ∀ y, 0 ≤ G y) {N : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (Φ : ℝ → ℝ) (hΦ : ∀ k : Fin N, IntegrableOn Φ (cell ℓ k))
    (hpt : ∀ (k : Fin N) (y : ℝ), G (y - ℓ * k) - ∑ j ∈ Finset.univ.erase k, G (y - ℓ * j) ≤ Φ y) :
    (N : ℝ) * ((∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), G z) -
      ((∫ z, G z) - ∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), G z)) ≤
      ∑ k : Fin N, ∫ y in cell ℓ k, Φ y := by
  set a := ∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), G z
  set b := ∫ z, G z
  have hGj : ∀ j : Fin N, Integrable (fun y => G (y - ℓ * j)) := fun j => hG.comp_sub_right _
  set X : Fin N → Fin N → ℝ := fun k j => ∫ y in cell ℓ k, G (y - ℓ * j)
  have hdiag : ∀ k, X k k = a := fun k => cell_translate ℓ hℓ k G
  have hcol : ∀ j, ∑ k, X k j ≤ b := by
    intro j
    have := sum_cells_le hℓ (N := N) _ (hGj j) (fun _ => hG0 _)
    simpa [X, integral_sub_right_eq_self G (ℓ * j)] using this
  have hcell : ∀ k, X k k - ∑ j ∈ Finset.univ.erase k, X k j ≤ ∫ y in cell ℓ k, Φ y := by
    intro k
    have hint : IntegrableOn (fun y => G (y - ℓ * k) -
        ∑ j ∈ Finset.univ.erase k, G (y - ℓ * j)) (cell ℓ k) :=
      ((hGj k).sub (integrable_finsetSum _ fun j _ => hGj j)).integrableOn
    calc X k k - ∑ j ∈ Finset.univ.erase k, X k j
        = ∫ y in cell ℓ k, (G (y - ℓ * k) - ∑ j ∈ Finset.univ.erase k, G (y - ℓ * j)) := by
          rw [integral_sub (hGj k).integrableOn
            (integrable_finsetSum _ fun j _ => hGj j).integrableOn,
            integral_finsetSum _ (fun j _ => (hGj j).integrableOn)]
      _ ≤ _ := setIntegral_mono hint (hΦ k) (fun y => hpt k y)
  have herase : ∀ k, ∑ j ∈ Finset.univ.erase k, X k j = ∑ j, X k j - X k k := by
    intro k; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]; ring
  have htot : ∑ k : Fin N, ∑ j, X k j ≤ N * b := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin N, ∑ k, X k j ≤ ∑ _j : Fin N, b := Finset.sum_le_sum fun j _ => hcol j
      _ = N * b := by simp
  have hlow : ∑ k : Fin N, (X k k - ∑ j ∈ Finset.univ.erase k, X k j) ≥ N * a - (N * b - N * a) := by
    simp_rw [herase, hdiag]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ k : Fin N, (∑ j, X k j - a) = ∑ k : Fin N, ∑ j, X k j - N * a := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]; linarith
  calc (N : ℝ) * (a - (b - a)) = N * a - (N * b - N * a) := by ring
    _ ≤ ∑ k : Fin N, (X k k - ∑ j ∈ Finset.univ.erase k, X k j) := hlow
    _ ≤ _ := Finset.sum_le_sum fun k _ => hcell k

/-- Finite subadditivity of `t ↦ t^q`, `0 < q ≤ 1`. -/
lemma rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [Real.zero_rpow hq0.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc (f i + ∑ j ∈ s, f j) ^ q ≤ f i ^ q + (∑ j ∈ s, f j) ^ q :=
          Real.rpow_add_le_add_rpow (hf i) (Finset.sum_nonneg fun j _ => hf j) hq0.le hq1
      _ ≤ _ := by gcongr

/-- Pointwise step with `q`-th powers. -/
lemma rpow_sum_ge {N : ℕ} (c v : Fin N → ℂ) (hc : ∀ k, ‖c k‖ = 1) (k₀ : Fin N) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ‖v k₀‖ ^ q - ∑ j ∈ Finset.univ.erase k₀, ‖v j‖ ^ q ≤ ‖∑ k, c k * v k‖ ^ q := by
  have h := norm_sum_ge c v hc k₀
  have h1 : ‖v k₀‖ ^ q ≤ (‖∑ k, c k * v k‖ + ∑ j ∈ Finset.univ.erase k₀, ‖v j‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith) hq0.le
  have h2 := Real.rpow_add_le_add_rpow (norm_nonneg (∑ k, c k * v k))
    (Finset.sum_nonneg (s := Finset.univ.erase k₀) fun j _ => norm_nonneg (v j)) hq0.le hq1
  have h3 := rpow_sum_le (Finset.univ.erase k₀) (fun j => ‖v j‖) (fun j => norm_nonneg _) hq0 hq1
  linarith

end MHSLR

end

section
open MeasureTheory

namespace MHSLR

/-- `G = |κ|^{3/8}`. -/
noncomputable def GG (y : ℝ) : ℝ := ‖kap y‖ ^ (3 / 8 : ℝ)

lemma GG_nonneg (y : ℝ) : 0 ≤ GG y := Real.rpow_nonneg (norm_nonneg _) _

lemma GG_continuous : Continuous GG :=
  kap_continuous.norm.rpow_const (fun _ => Or.inr (by norm_num))

lemma GG_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, GG y ≤ C * (1 + |y|) ^ (-(9 / 8 : ℝ)) := by
  obtain ⟨K, hK⟩ := kap_decay
  have hK0 : 0 ≤ K := le_trans (by positivity) (hK 0)
  refine ⟨(4 * K) ^ (3 / 8 : ℝ), by positivity, fun y => ?_⟩
  have ha := abs_nonneg y
  have h1 : ‖kap y‖ ≤ 4 * K * ((1 + |y|) ^ 3)⁻¹ := by
    have hk := hK y
    have hc := cube_le |y| ha
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have : ‖kap y‖ * (1 + |y|) ^ 3 ≤ ‖kap y‖ * (4 * (1 + |y| ^ 3)) :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    nlinarith
  unfold GG
  calc ‖kap y‖ ^ (3 / 8 : ℝ) ≤ (4 * K * ((1 + |y|) ^ 3)⁻¹) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    _ = (4 * K) ^ (3 / 8 : ℝ) * (1 + |y|) ^ (-(9 / 8 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
        norm_num

lemma integrable_decay (r : ℝ) (hr : 1 < r) : Integrable (fun y : ℝ => (1 + |y|) ^ (-r)) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using this

lemma GG_integrable : Integrable GG := by
  obtain ⟨C, hC0, hC⟩ := GG_bound
  refine ((integrable_decay (9 / 8) (by norm_num)).const_mul C).mono'
    GG_continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (GG_nonneg y)]
  exact hC y

/-- Choice of the spacing `ℓ`. -/
theorem ell_choice : ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ m : ℝ, 0 < m ∧
    m ≤ (∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), GG z) - ((∫ z, GG z) - ∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), GG z) := by
  obtain ⟨δ, hδ, hnear⟩ := kap_near_zero
  obtain ⟨C, hC0, hC⟩ := GG_bound
  set c : ℝ := (1 / 20 : ℝ) ^ (3 / 8 : ℝ)
  have hc : 0 < c := by positivity
  set δ' := δ / 2
  have hδ' : 0 < δ' := by positivity
  set m := δ' * c
  have hm : 0 < m := by positivity
  set I17 := ∫ y : ℝ, (1 + |y|) ^ (-(17 / 16 : ℝ))
  have hI17 : 0 ≤ I17 := integral_nonneg fun y => by positivity
  set T := C * I17 / m + 1
  have hT : 1 ≤ T := by have : 0 ≤ C * I17 / m := by positivity
                        linarith
  set ℓ := max (2 * δ') (2 * T ^ 16)
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ℓ, hℓ, m, hm, ?_⟩
  set s := Set.Ioc (-(ℓ / 2)) (ℓ / 2)
  -- lower bound for the central part
  have hlow : 2 * m ≤ ∫ z in s, GG z := by
    have hsub : Set.Ioc (-δ') δ' ⊆ s := by
      intro y hy
      have : δ' ≤ ℓ / 2 := by have := le_max_left (2 * δ') (2 * T ^ 16); linarith
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc 2 * m = ∫ z in Set.Ioc (-δ') δ', c := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]; simp only [m]; ring
      _ ≤ ∫ z in Set.Ioc (-δ') δ', GG z := by
          apply setIntegral_mono_on (integrableOn_const (by simp)) GG_integrable.integrableOn
            measurableSet_Ioc
          intro y hy
          have hy' : |y| < δ := by
            have h1 := hy.1; have h2 := hy.2
            have : δ' < δ := by simp only [δ']; linarith
            rw [abs_lt]; constructor <;> linarith
          exact Real.rpow_le_rpow (by norm_num) (hnear y hy') (by norm_num)
      _ ≤ ∫ z in s, GG z := setIntegral_mono_set GG_integrable.integrableOn
          (Filter.Eventually.of_forall GG_nonneg) (Filter.Eventually.of_forall hsub)
  -- tail
  have htail : (∫ z, GG z) - ∫ z in s, GG z ≤ m := by
    have hsplit := integral_add_compl (s := s) measurableSet_Ioc GG_integrable
    have hT16 : T ≤ (1 + ℓ / 2) ^ (1 / 16 : ℝ) := by
      have h1 : T ^ 16 ≤ 1 + ℓ / 2 := by
        have := le_max_right (2 * δ') (2 * T ^ 16); linarith
      calc T = (T ^ 16) ^ ((16 : ℕ)⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast (by linarith) (by norm_num)).symm
        _ ≤ (1 + ℓ / 2) ^ ((16 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = _ := by norm_num
    have hpt : ∀ y ∈ sᶜ, GG y ≤ C * ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * (1 + |y|) ^ (-(17 / 16 : ℝ)) := by
      intro y hy
      have hy' : ℓ / 2 ≤ |y| := by
        simp only [s, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have e : (1 + |y|) ^ (-(9 / 8 : ℝ)) =
          (1 + |y|) ^ (-(1 / 16 : ℝ)) * (1 + |y|) ^ (-(17 / 16 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h2 : (1 + |y|) ^ (-(1 / 16 : ℝ)) ≤ ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      calc GG y ≤ C * (1 + |y|) ^ (-(9 / 8 : ℝ)) := hC y
        _ = C * ((1 + |y|) ^ (-(1 / 16 : ℝ)) * (1 + |y|) ^ (-(17 / 16 : ℝ))) := by rw [e]
        _ ≤ C * (((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * (1 + |y|) ^ (-(17 / 16 : ℝ))) := by gcongr
        _ = _ := by ring
    have hI := integrable_decay (17 / 16) (by norm_num)
    have hcomp : ∫ z in sᶜ, GG z ≤ C * ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * I17 := by
      calc ∫ z in sᶜ, GG z ≤ ∫ z in sᶜ, C * ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * (1 + |z|) ^ (-(17 / 16 : ℝ)) :=
            setIntegral_mono_on GG_integrable.integrableOn (hI.const_mul _).integrableOn
              measurableSet_Ioc.compl hpt
        _ ≤ ∫ z, C * ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * (1 + |z|) ^ (-(17 / 16 : ℝ)) :=
            setIntegral_le_integral (hI.const_mul _) (Filter.Eventually.of_forall fun z => by positivity)
        _ = _ := by rw [integral_const_mul]
    have hfin : C * ((1 + ℓ / 2) ^ (1 / 16 : ℝ))⁻¹ * I17 ≤ m := by
      have hpos : 0 < (1 + ℓ / 2) ^ (1 / 16 : ℝ) := by positivity
      rw [mul_comm C, mul_assoc, inv_mul_le_iff₀ hpos]
      calc C * I17 = m * (C * I17 / m) := by field_simp
        _ ≤ m * T := by gcongr; linarith
        _ ≤ (1 + ℓ / 2) ^ (1 / 16 : ℝ) * m := by rw [mul_comm]; gcongr
    linarith
  linarith

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MHSLR

lemma inner_blk (v t : ℝ) : inner ℝ (blk v) (blk t) = v * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [blk, mul_comm]

/-- The statement's Fourier transform of a transported Schwartz function. -/
lemma fourier_transfer (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eE g : E 1 → ℂ) (blk t) = 𝓕 (g : ℝ → ℂ) t := by
  unfold Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier
  refine (Bk_mp.integral_comp' (fun y : E 1 =>
    Complex.exp (-(2 * Real.pi * (inner ℝ y (blk t) : ℝ) : ℂ) * Complex.I) *
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eE g : E 1 → ℂ) y)).symm.trans ?_
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show Complex.exp (-(2 * Real.pi * (inner ℝ (blk v) (blk t) : ℝ) : ℂ) * Complex.I) *
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eE g : E 1 → ℂ) (blk v) = _
  rw [inner_blk, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, eE_blk]
  show _ = Complex.exp (↑(-2 * Real.pi * v * t) * Complex.I) * g v
  congr 2; push_cast; ring

lemma fourier_fourierInv_coe (S : 𝓢(ℝ, ℂ)) : 𝓕 ((𝓕⁻ S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = S := by
  rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq]

/-- `fourier f₁ (blk t) = b t`. -/
lemma fourier_f1 (b : ℝ → ℂ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hsupp : tsupport b ⊆ Set.Icc (4 / 5) (6 / 5)) (t : ℝ) :
    Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier
      (f1S b hb hsupp : E 1 → ℂ) (blk t) = b t := by
  unfold f1S
  rw [fourier_transfer, fourier_fourierInv_coe]; rfl

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MHSLR

lemma blk_eE (y : E 1) : blk (eE y) = y := by
  ext i; fin_cases i; rfl

lemma θ_tsupport : tsupport θ ⊆ Set.Icc (-(1 / 10)) (1 / 10) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have := θ_support t ht
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

lemma θ_hcs : HasCompactSupport θ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) θ_tsupport

/-- `h_R(t) = R θ(R t)`. -/
noncomputable def hR (R : ℝ) (t : ℝ) : ℂ := (R : ℂ) * θ (R * t)

lemma hR_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (hR R) :=
  contDiff_const.mul (θ_contDiff.comp (contDiff_const.mul contDiff_id))

lemma hR_support {R : ℝ} (hR2 : 2 ≤ R) (t : ℝ) (h : hR R t ≠ 0) : |t| ≤ 1 / 20 := by
  have h1 : θ (R * t) ≠ 0 := fun h0 => h (by simp [hR, h0])
  have h2 := θ_support _ h1
  rw [abs_mul, abs_of_pos (by linarith)] at h2
  have : 2 * |t| ≤ R * |t| := mul_le_mul_of_nonneg_right hR2 (abs_nonneg t)
  linarith

lemma hR_hcs {R : ℝ} (hR2 : 2 ≤ R) : HasCompactSupport (hR R) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -(1 / 20 : ℝ)) (b := 1 / 20))
    (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have := hR_support hR2 t ht
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- `g₀ = θ^∨`. -/
noncomputable def g0 (w : ℝ) : ℂ := ∫ u : ℝ, Complex.exp ((2 * Real.pi * (u * w) : ℝ) * Complex.I) * θ u

lemma g0_eq : g0 = ⇑(𝓕⁻ (θ_hcs.toSchwartzMap θ_contDiff) : 𝓢(ℝ, ℂ)) := by
  funext w
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold g0
  congr 1; funext u
  rw [smul_eq_mul]
  simp [mul_comm]

lemma g0_continuous : Continuous g0 := by rw [g0_eq]; exact SchwartzMap.continuous _

noncomputable def A0 : ℝ := ∫ u : ℝ, Real.smoothTransition ((1 / 100 - u ^ 2) / (3 / 400))

lemma θ_real (u : ℝ) : θ u = ((Real.smoothTransition ((1 / 100 - u ^ 2) / (3 / 400)) : ℝ) : ℂ) := rfl

lemma integrable_θr : Integrable (fun u : ℝ => Real.smoothTransition ((1 / 100 - u ^ 2) / (3 / 400))) := by
  have h : Integrable θ := θ_contDiff.continuous.integrable_of_hasCompactSupport θ_hcs
  have := h.norm
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [θ_real, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (Real.smoothTransition.nonneg _)

lemma g0_zero : g0 0 = (A0 : ℂ) := by
  unfold g0 A0
  rw [← integral_complex_ofReal]
  congr 1; funext u; simp [θ_real]

lemma A0_pos : (1 / 20 : ℝ) ≤ A0 := by
  unfold A0
  calc (1 / 20 : ℝ) = ∫ u, (Set.Icc (-(1 / 40) : ℝ) (1 / 40)).indicator (fun _ => (1 : ℝ)) u := by
        rw [integral_indicator_const _ measurableSet_Icc]
        simp only [measureReal_def, Real.volume_Icc, smul_eq_mul, mul_one]
        rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    _ ≤ _ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) integrable_θr
          (Filter.Eventually.of_forall fun u => ?_)
        · by_cases hu : u ∈ Set.Icc (-(1 / 40) : ℝ) (1 / 40)
          · rw [Set.indicator_of_mem hu]; norm_num
          · rw [Set.indicator_of_notMem hu]; simp
        · by_cases hu : u ∈ Set.Icc (-(1 / 40) : ℝ) (1 / 40)
          · rw [Set.indicator_of_mem hu]
            have h1 : |u| ≤ 1 / 20 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
            have := θ_one h1
            rw [θ_real] at this
            exact le_of_eq (by exact_mod_cast this.symm)
          · rw [Set.indicator_of_notMem hu]; exact Real.smoothTransition.nonneg _

lemma g0_bound (w : ℝ) : ‖g0 w‖ ≤ A0 := by
  unfold g0
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold A0
  congr 1; funext u
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, θ_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]

/-- The family `f₂`. -/
noncomputable def f2S {R : ℝ} (hR2 : 2 ≤ R) : SchwartzMap (E 1) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eE (𝓕⁻ ((hR_hcs hR2).toSchwartzMap (hR_contDiff R)))

lemma f2S_apply {R : ℝ} (hR2 : 2 ≤ R) (y : E 1) : f2S hR2 y = g0 (eE y / R) := by
  have hR0 : R ≠ 0 := by linarith
  unfold f2S
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  set v := eE y
  have := Measure.integral_comp_mul_left (fun u : ℝ => Complex.exp ((2 * Real.pi * (u * (v / R)) : ℝ) *
    Complex.I) * θ u) R
  unfold g0
  have e : (∫ s : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ s v) * Complex.I) •
      ((hR_hcs hR2).toSchwartzMap (hR_contDiff R)) s) =
      (R : ℂ) * ∫ s : ℝ, Complex.exp ((2 * Real.pi * ((R * s) * (v / R)) : ℝ) * Complex.I) * θ (R * s) := by
    rw [← integral_const_mul]
    congr 1; funext s
    have hval : ((hR_hcs hR2).toSchwartzMap (hR_contDiff R)) s = hR R s := rfl
    rw [hval, smul_eq_mul]; unfold hR
    rw [show (R * s) * (v / R) = inner ℝ s v by field_simp; simp [mul_comm]]
    ring
  rw [e, this, abs_inv, Complex.real_smul, abs_of_pos (by linarith : (0 : ℝ) < R)]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hR0), one_mul]

theorem f2_family : ∀ X : ℝ, 0 ≤ X → ∃ f₂ : SchwartzMap (E 1) ℂ,
    (∀ t, Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f₂ : E 1 → ℂ) (blk t) ≠ 0 →
      |t| ≤ 1 / 20) ∧ (∀ y, ‖f₂ y‖ ≤ A0) ∧ (∀ y, |eE y| ≤ X → A0 / 2 ≤ ‖f₂ y‖) := by
  intro X hX
  have hA := A0_pos
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.mp g0_continuous 0 (A0 / 2) (by linarith)
  set R := max 2 (2 * X / δ + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  refine ⟨f2S hR2, fun t ht => ?_, fun y => ?_, fun y hy => ?_⟩
  · apply hR_support hR2 t
    unfold f2S at ht
    rwa [fourier_transfer, fourier_fourierInv_coe] at ht
  · rw [f2S_apply]; exact g0_bound _
  · rw [f2S_apply]
    have hsmall : dist (eE y / R) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRpos, div_lt_iff₀ hRpos]
      have h1 : 2 * X / δ + 2 ≤ R := le_max_right _ _
      have h2 : X < δ * (2 * X / δ + 2) := by
        rw [mul_add, mul_div_cancel₀ _ hδ.ne']; nlinarith
      nlinarith
    have h := hc _ hsmall
    rw [dist_eq_norm, g0_zero] at h
    have h2 := norm_sub_norm_le (A0 : ℂ) (g0 (eE y / R))
    rw [norm_sub_rev] at h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
    linarith

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal

namespace MHSLR

lemma cell_bound {ℓ : ℝ} (hℓ : 0 < ℓ) {N : ℕ} (k : Fin N) {v : ℝ} (hv : v ∈ cell ℓ k) :
    |v| ≤ ℓ * N + ℓ := by
  simp only [cell, Set.mem_Ioc] at hv
  have hk : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ k := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- Lower bound for the `L^{3/8}` quasi-norm of the multiplier output. -/
theorem lower_bound {ℓ m A : ℝ} (hℓ : 0 < ℓ) (hA : 0 < A)
    (hm : m ≤ (∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), GG z) - ((∫ z, GG z) - ∫ z in Set.Ioc (-(ℓ / 2)) (ℓ / 2), GG z))
    {N : ℕ} (ε : Fin N → ℂ) (hε : ∀ j, ‖ε j‖ = 1) (f₂ : E 1 → ℂ) (hf₂c : Continuous f₂)
    (hf₂ : ∀ v : ℝ, |v| ≤ ℓ * N + ℓ → A / 2 ≤ ‖f₂ (blk v)‖) (hNm : 0 ≤ (N : ℝ) * m) :
    ENNReal.ofReal (((A / 2) ^ (3 / 8 : ℝ) * (N * m)) ^ (8 / 3 : ℝ)) ≤
      eLpNorm (fun x : E 1 => (∑ j, ε j * kap (eE x - ℓ * j)) * f₂ x) (ENNReal.ofReal (3 / 8)) volume := by
  set F : ℝ → ℂ := fun v => ∑ j, ε j * kap (v - ℓ * j)
  have hFc : Continuous F := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (kap_continuous.comp (continuous_id.sub continuous_const))
  have hgc : Continuous (fun x : E 1 => F (eE x) * f₂ x) :=
    (hFc.comp eE.continuous).mul hf₂c
  rw [← eLpNorm_comp_measurePreserving hgc.aestronglyMeasurable Bk_mp]
  have hBk : (Bk : ℝ → E 1) = eE.symm := by
    funext v; apply eE.injective; rw [Bk_eq, eE_blk, ContinuousLinearEquiv.apply_symm_apply]
  have hhc : Continuous ((fun x : E 1 => F (eE x) * f₂ x) ∘ Bk) := by
    rw [hBk]; exact hgc.comp eE.symm.continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
    hhc.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
  set Φ : ℝ → ℝ := fun y => ‖F y‖ ^ (3 / 8 : ℝ)
  have hΦc : Continuous Φ := hFc.norm.rpow_const (fun _ => Or.inr (by norm_num))
  set c := (A / 2) ^ (3 / 8 : ℝ)
  have hc : 0 ≤ c := by positivity
  -- cell lower bound
  have hcells := cells_lower GG GG_integrable GG_nonneg hℓ Φ
    (fun k => hΦc.integrableOn_Ioc) (fun k y => rpow_sum_ge ε (fun j => kap (y - ℓ * j)) hε k
      (by norm_num) (by norm_num))
  have hmain : ENNReal.ofReal (c * (N * m)) ≤
      ∫⁻ v, ‖((fun x : E 1 => F (eE x) * f₂ x) ∘ Bk) v‖ₑ ^ (3 / 8 : ℝ) := by
    have hdisj := cell_disjoint hℓ (N := N)
    calc ENNReal.ofReal (c * (N * m)) ≤ ENNReal.ofReal (c * ∑ k : Fin N, ∫ y in cell ℓ k, Φ y) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) hcells) hc
      _ = ∑ k : Fin N, ENNReal.ofReal (∫ y in cell ℓ k, c * Φ y) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          · congr 1; funext k; rw [integral_const_mul]
          · intro k _
            exact mul_nonneg hc (setIntegral_nonneg measurableSet_Ioc fun y _ => by positivity)
      _ = ∑ k : Fin N, ∫⁻ y in cell ℓ k, ENNReal.ofReal (c * Φ y) := by
          congr 1; funext k
          have hci : IntegrableOn (fun y => c * Φ y) (cell ℓ k) := by
            unfold cell; exact (hΦc.integrableOn_Ioc).const_mul c
          rw [ofReal_integral_eq_lintegral_ofReal hci
            (Filter.Eventually.of_forall fun y => by positivity)]
      _ ≤ ∑ k : Fin N, ∫⁻ y in cell ℓ k, ‖((fun x : E 1 => F (eE x) * f₂ x) ∘ Bk) y‖ₑ ^ (3 / 8 : ℝ) := by
          apply Finset.sum_le_sum; intro k _
          apply setLIntegral_mono' measurableSet_Ioc
          intro y hy
          have hb := hf₂ y (cell_bound hℓ k hy)
          simp only [Function.comp_apply, Bk_eq, eE_blk]
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm c]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hb (by norm_num)) (by positivity)
      _ = ∫⁻ y in ⋃ k ∈ (Finset.univ : Finset (Fin N)), cell ℓ k,
            ‖((fun x : E 1 => F (eE x) * f₂ x) ∘ Bk) y‖ₑ ^ (3 / 8 : ℝ) := by
          rw [lintegral_biUnion_finset₀ (fun i hi j hj hij => (hdisj hi hj hij).aedisjoint)
            (fun k _ => measurableSet_Ioc.nullMeasurableSet)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h83 : (1 / (3 / 8 : ℝ)) = 8 / 3 := by norm_num
  rw [h83]
  calc ENNReal.ofReal ((c * (N * m)) ^ (8 / 3 : ℝ)) = ENNReal.ofReal (c * (N * m)) ^ (8 / 3 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)).symm
    _ ≤ _ := ENNReal.rpow_le_rpow hmain (by norm_num)

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal

namespace MHSLR

lemma inner_x_blk (x : E 1) (u : ℝ) : inner ℝ x (blk u) = eE x * u := by
  conv_lhs => rw [← blk_eE x]
  exact inner_blk _ _

lemma zz_pow (ℓ u : ℝ) (j : ℕ) :
    zz ℓ u ^ j = Complex.exp ((-(2 * Real.pi * (ℓ * j * u)) : ℝ) * Complex.I) := by
  unfold zz cc
  have hpow : ∀ (z : ℂ) (n : ℕ), Complex.exp z ^ n = Complex.exp ((n : ℂ) * z) := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpow]
  congr 1; push_cast; ring

lemma psiF_integrable : Integrable psiF :=
  psiF_contDiff.continuous.integrable_of_hasCompactSupport (psi_hcs psiF_tsupport)

/-- The first factor of the multiplier output is a signed sum of translates of `κ`. -/
lemma factor_sum (ℓ : ℝ) (k : ℕ) (ε : ℕ → ℂ)
    (hε : ∀ z : ℂ, (rs z k).1 = ∑ j ∈ Finset.range (2 ^ k), ε j * z ^ j) (x : E 1) :
    (∫ u : ℝ, aa psiF ℓ k u * Complex.exp ((2 * Real.pi * (inner ℝ x (blk u) : ℝ) : ℂ) * Complex.I)) =
      ∑ j : Fin (2 ^ k), ε j * kap (eE x - ℓ * (j : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ε j * kap (eE x - ℓ * j))]
  have hpt : ∀ u : ℝ, aa psiF ℓ k u * Complex.exp ((2 * Real.pi * (inner ℝ x (blk u) : ℝ) : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (2 ^ k), ε j *
        (Complex.exp ((2 * Real.pi * ((eE x - ℓ * j) * u) : ℝ) * Complex.I) * psiF u) := by
    intro u
    unfold aa pp
    rw [hε, inner_x_blk, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    have : Complex.exp ((-(2 * Real.pi * (ℓ * j * u)) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * (eE x * u : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((2 * Real.pi * ((eE x - ℓ * j) * u) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [zz_pow, ← this]
    generalize Complex.exp ((-(2 * Real.pi * (ℓ * j * u)) : ℝ) * Complex.I) = A
    generalize Complex.exp ((2 * Real.pi * (eE x * u : ℝ) : ℂ) * Complex.I) = B
    ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j _
    rw [integral_const_mul]; rfl
  · intro j _
    refine Integrable.const_mul ?_ _
    refine psiF_integrable.bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun u => le_of_eq (Complex.norm_exp_ofReal_mul_I _))

end MHSLR

end

section
open Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR MeasureTheory
open scoped ENNReal

namespace MHSLR

lemma conds : Conditions 1 2 4 (fun _ => 2) ![ENNReal.ofReal (3 / 8), ⊤] := by
  refine ⟨fun k => by norm_num, fun J _ => ?_⟩
  have hJ : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by revert J; decide
  rcases hJ with h | h | h | h
  · subst h; simp_all
  · subst h; simp; norm_num
  · subst h; simp; norm_num
  · subst h; simp [Fin.sum_univ_two]; norm_num

lemma theta_S_lt_top :
    eLpNorm (G1 (fun t => (w1 2 t : ℂ) * F1 θ t)) (ENNReal.ofReal 4) volume < ⊤ := by
  rw [sobolev2_eq θ_contDiff θ_hcs]
  exact ((contDiff_sub_d2 θ_contDiff).continuous.memLp_of_hasCompactSupport
    (hcs_sub_d2 θ_hcs)).eLpNorm_lt_top

lemma psiF_norm_le (u : ℝ) : ‖psiF u‖ ≤ 1 := by
  unfold psiF
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpR_nonneg _ _ _)]
  exact bumpR_le_one _ _ _

lemma A0_pos' : 0 < A0 := lt_of_lt_of_le (by norm_num) A0_pos

theorem not_goal : ¬ Goal := by
  intro hG
  have hq0 : (0 : ℝ≥0∞) < ENNReal.ofReal (3 / 8) := by rw [ENNReal.ofReal_pos]; norm_num
  obtain ⟨C, hC, hbound⟩ := hG 1 2 le_rfl le_rfl 4 (by norm_num) (fun _ => 2)
    ![ENNReal.ofReal (3 / 8), ⊤] (ENNReal.ofReal (3 / 8))
    (by intro k; fin_cases k
        · exact hq0
        · simp)
    hq0 ENNReal.ofReal_lt_top (by simp [Fin.sum_univ_two]) conds Ψ
    ⟨Ψ_contDiff, Ψ_support, Ψ_partition⟩
  obtain ⟨ℓ, hℓ, m, hm0, hm⟩ := ell_choice
  obtain ⟨Kup, hKup0, hKup⟩ := aa_sobolev_bound psiF_contDiff psiF_tsupport ℓ
  set Sθ := eLpNorm (G1 (fun t => (w1 2 t : ℂ) * F1 θ t)) (ENNReal.ofReal 4) volume
  have hSθ : Sθ ≠ ⊤ := theta_S_lt_top.ne
  set f1 := f1S bF bF_contDiff bF_tsupport
  set H1 := hardy f1 (ENNReal.ofReal (3 / 8))
  have hH1 : H1 ≠ ⊤ := (hardy_f1_lt_top bF bF_contDiff bF_tsupport).ne
  set W := C * Sθ * H1 * ENNReal.ofReal A0
  have hW : W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne hSθ) hH1)
    ENNReal.ofReal_ne_top
  have hA0 := A0_pos'
  set L := ((A0 / 2) ^ (3 / 8 : ℝ) * m) ^ (8 / 3 : ℝ)
  have hL : 0 < L := by positivity
  set B := Kup * W.toReal / L + 1
  have hB1 : 1 ≤ B := by have : 0 ≤ Kup * W.toReal / L := by positivity
                         linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B ^ 6) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨ε, δ, hε1, -, hεrs⟩ := rs_coeffs k
  have hεn : ∀ j : Fin (2 ^ k), ‖ε j‖ = 1 := by
    intro j; rcases hε1 j with h | h <;> simp [h]
  obtain ⟨f₂, hf₂F, hf₂b, hf₂l⟩ := f2_family (ℓ * ((2 ^ k : ℕ) : ℝ) + ℓ) (by positivity)
  set a := aa psiF ℓ k
  set Y := √(((2 : ℝ) ^ k) ^ 5)
  have ha_bd : ∀ u, ‖a u‖ ≤ 2 * Y := by
    intro u
    have := (pp_bounds ℓ k u).1
    simp only [a, aa, norm_mul]
    calc ‖psiF u‖ * ‖pp ℓ k u‖ ≤ 1 * (2 * Y) :=
          mul_le_mul (psiF_norm_le u) this (norm_nonneg _) zero_le_one
      _ = 2 * Y := one_mul _
  have hsupp_a : ∀ t, a t ≠ 0 → 9 / 10 ≤ t ∧ t ≤ 11 / 10 := by
    intro t ht
    have h1 : psiF t ≠ 0 := left_ne_zero_of_mul ht
    exact bumpR_support _ _ (fun h0 => h1 (by simp [psiF, h0]))
  have hσ : Symbol (tens a θ) :=
    tens_symbol a θ (aa_contDiff psiF_contDiff ℓ k) θ_contDiff _ 1 ha_bd θ_bound
  have hb := hbound (tens a θ) hσ ![f1, f₂]
  have hT : T (tens a θ) ![f1, f₂] =
      fun x => (∑ j : Fin (2 ^ k), ε j * kap (eE x - ℓ * (j : ℕ))) * f₂ x := by
    funext x
    rw [T_reduction a θ (tens a θ) (tens_Le a θ) ![f1, f₂] ?_ ?_ x]
    · rw [factor_sum ℓ k ε (fun z => (hεrs z).1) x]
      congr 1
      exact inversion_blk f₂ x
    · intro t ht
      show Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier (f1 : E 1 → ℂ) (blk t) = 1
      rw [fourier_f1]
      exact bF_one (left_ne_zero_of_mul ht)
    · intro t
      by_cases hz : Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.fourier
          ((![f1, f₂] : Fin 2 → SchwartzMap (E 1) ℂ) 1 : E 1 → ℂ) (blk t) = 0
      · rw [hz, mul_zero]
      · rw [θ_one (hf₂F t hz), one_mul]
  have hS : symbolNorm (tens a θ) Ψ 4 (fun _ => 2) =
      eLpNorm (G1 (fun t => (w1 2 t : ℂ) * F1 a t)) (ENNReal.ofReal 4) volume * Sθ := by
    rw [symbolNorm_eq_sobolev (tens a θ) (tens_support a θ hsupp_a (fun t ht => θ_support t ht))]
    exact sobolev_tensor a θ (aa_contDiff psiF_contDiff ℓ k).continuous.measurable
      θ_contDiff.continuous.measurable (tens a θ) (tens_Le a θ) (fun _ => 2) (by norm_num)
  have hH : ∏ i, hardy ((![f1, f₂] : Fin 2 → SchwartzMap (E 1) ℂ) i)
      ((![ENNReal.ofReal (3 / 8), ⊤] : Fin 2 → ℝ≥0∞) i) ≤ H1 * ENNReal.ofReal A0 := by
    rw [Fin.prod_univ_two]
    exact mul_le_mul' le_rfl (hardy_top_le f₂ A0 hf₂b)
  have hlow := lower_bound hℓ hA0 hm (fun j : Fin (2 ^ k) => ε j) hεn f₂ f₂.continuous
    (fun v hv => hf₂l (blk v) (by rw [eE_blk]; exact hv)) (by positivity)
  rw [hT, hS] at hb
  have key : ENNReal.ofReal (((A0 / 2) ^ (3 / 8 : ℝ) * (((2 ^ k : ℕ) : ℝ) * m)) ^ (8 / 3 : ℝ)) ≤
      ENNReal.ofReal (Kup * Y) * W := by
    refine hlow.trans (hb.trans ?_)
    calc C * (eLpNorm (G1 (fun t => (w1 2 t : ℂ) * F1 a t)) (ENNReal.ofReal 4) volume * Sθ) *
          ∏ i, hardy ((![f1, f₂] : Fin 2 → SchwartzMap (E 1) ℂ) i)
            ((![ENNReal.ofReal (3 / 8), ⊤] : Fin 2 → ℝ≥0∞) i)
        ≤ C * (ENNReal.ofReal (Kup * Y) * Sθ) * (H1 * ENNReal.ofReal A0) := by
          gcongr
          exact hKup k
      _ = ENNReal.ofReal (Kup * Y) * W := by simp only [W]; ring
  -- real arithmetic
  have hY0 : 0 ≤ Kup * Y := by positivity
  have key2 : ((A0 / 2) ^ (3 / 8 : ℝ) * (((2 ^ k : ℕ) : ℝ) * m)) ^ (8 / 3 : ℝ) ≤ Kup * Y * W.toReal := by
    rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_mul hY0] at key
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  set Nr : ℝ := (2 : ℝ) ^ k
  have hNr : 0 < Nr := by positivity
  have hcast : ((2 ^ k : ℕ) : ℝ) = Nr := by simp [Nr]
  rw [hcast] at key2
  have e1 : ((A0 / 2) ^ (3 / 8 : ℝ) * (Nr * m)) ^ (8 / 3 : ℝ) = L * Nr ^ (8 / 3 : ℝ) := by
    rw [show (A0 / 2) ^ (3 / 8 : ℝ) * (Nr * m) = ((A0 / 2) ^ (3 / 8 : ℝ) * m) * Nr by ring,
      Real.mul_rpow (by positivity) hNr.le]
  have e2 : Y = Nr ^ (5 / 2 : ℝ) := by
    simp only [Y, Nr]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e3 : Nr ^ (8 / 3 : ℝ) = Nr ^ (5 / 2 : ℝ) * Nr ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hNr]; norm_num
  rw [e1, e2, e3] at key2
  have hN52 : 0 < Nr ^ (5 / 2 : ℝ) := by positivity
  have key3 : L * Nr ^ (1 / 6 : ℝ) ≤ Kup * W.toReal := by
    have : Nr ^ (5 / 2 : ℝ) * (L * Nr ^ (1 / 6 : ℝ)) ≤ Nr ^ (5 / 2 : ℝ) * (Kup * W.toReal) := by
      nlinarith
    exact le_of_mul_le_mul_left this hN52
  have hbig : B < Nr ^ (1 / 6 : ℝ) := by
    have h6 : (B ^ 6) ^ ((6 : ℕ)⁻¹ : ℝ) = B := Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
    calc B = (B ^ 6) ^ ((6 : ℕ)⁻¹ : ℝ) := h6.symm
      _ < Nr ^ ((6 : ℕ)⁻¹ : ℝ) := Real.rpow_lt_rpow (by positivity) hk (by norm_num)
      _ = Nr ^ (1 / 6 : ℝ) := by norm_num
  have : L * B < L * Nr ^ (1 / 6 : ℝ) := mul_lt_mul_of_pos_left hbig hL
  have hLB : L * B = Kup * W.toReal + L := by
    simp only [B]; field_simp
  linarith

end MHSLR

end

theorem BR.solution : ¬ Boundless.Problems.Curated.MultilinearHormanderSobolevLargeR.Goal :=
  MHSLR.not_goal
