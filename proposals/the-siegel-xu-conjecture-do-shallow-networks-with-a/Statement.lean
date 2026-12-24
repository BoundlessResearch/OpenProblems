/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148ai-AS1227): the
Siegel–Xu conjecture that shallow networks with a general bounded activation approximate spectral
Barron functions in `L²` at rate `n^{-1/2}`.

Source: J. W. Siegel, J. Xu, "Approximation rates for neural networks with general activation
functions", Neural Networks 128 (2020), arXiv:1904.02311. Theorem 4: if `σ ∈ L^∞(ℝ)` and on some
open interval `I` the distributional Fourier transform `σ̂` is a non-zero bounded function, then
`inf_{f_n ∈ Σ_d^n(σ)} ‖f - f_n‖_{L²(Ω)} ≤ |Ω|^{1/2} C(diam(Ω), σ) n^{-1/4} ‖f‖_{B¹}` for every
bounded domain `Ω`, where `Σ_d^n(σ) = {∑_{i ≤ n} β_i σ(ω_i·x + b_i) : ω_i ∈ ℝ^d, b_i, β_i ∈ ℝ}`,
`f : ℝ^d → ℝ` and `‖f‖_{B¹} = ∫ (1 + |ω|) |f̂(ω)| dω`. Conclusion: "we conjecture that Theorem 4 can
be further improved to provide an approximation rate of n^{-1/2}". Restated as open (Question 1)
by J. Lu, X. Huang, arXiv:2510.18388 (2025), who settle only exponential-type activations.

What `Goal` states: for every measurable, bounded `σ : ℝ → ℝ` whose distributional Fourier
transform is a non-zero bounded function on some open interval, and every `D`, there is `C` such
that for every dimension `d ≥ 1`, every bounded measurable `Ω ⊆ ℝ^d` of diameter `≤ D`, every
real-valued integrable `f` on `ℝ^d` with `∫ (1 + ‖ξ‖) |f̂(ξ)| dξ < ∞`, and every `n ≥ 1`, some
network with `n` neurons and real parameters has
`∫_Ω |f - f_n|² ≤ |Ω| · C² · ‖f‖_{B¹}² / n`.

Modelling choices:
* `f` and the outer weights are real, exactly as in Siegel–Xu (the supplied formalization used a
  complex `f` with real outer weights, which is false for `f = i·φ`). A complex `f` defined only
  on `Ω` reduces to this case by taking real and imaginary parts of an extension.
* `C` depends only on `σ` and the diameter bound, not on the dimension, as in `C(diam(Ω), σ)`.
* Fourier transforms use the convention `f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx`; other conventions change
  `‖f‖_{B¹}` and the interval `I` only by constant factors, absorbed by `C` and `∃ I`.
* "`σ̂` is a non-zero bounded function on `I`": there is a bounded measurable `g` on `I = (a, b)`
  with `∫ σ φ̂ = ∫_I g φ` for every smooth `φ` compactly supported in `I`, and the pairing is
  non-zero for some such `φ`. `σ` is bounded pointwise (its values enter the network directly).
* The error uses the lower Lebesgue integral, so a non-square-integrable error cannot pass.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace Boundless.Problems.Curated.SiegelXuBarronRateGeneralActivation

open MeasureTheory

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The dot product on `ℝ^d`. -/
noncomputable def dot {d : ℕ} (x y : Rd d) : ℝ := ∑ i, x i * y i

/-- Fourier transform `f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx` of a real function on `ℝ^d`. -/
noncomputable def fourier {d : ℕ} (f : Rd d → ℝ) (ξ : Rd d) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * dot x ξ : ℝ) * Complex.I) * (f x : ℂ)

/-- Fourier transform of a test function on `ℝ`. -/
noncomputable def fourier1 (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (-(2 * Real.pi * (ξ * t) : ℝ) * Complex.I) * φ ξ

/-- `f` is integrable with finite spectral Barron norm `∫ (1 + ‖ξ‖) |f̂(ξ)| dξ`. -/
def InBarron {d : ℕ} (f : Rd d → ℝ) : Prop :=
  Integrable f ∧ Integrable (fun ξ : Rd d => (1 + ‖ξ‖) * ‖fourier f ξ‖)

/-- The spectral Barron norm `‖f‖_{B¹}`. -/
noncomputable def barronNorm {d : ℕ} (f : Rd d → ℝ) : ℝ :=
  ∫ ξ : Rd d, (1 + ‖ξ‖) * ‖fourier f ξ‖

/-- On some open interval, the distributional Fourier transform of `σ` is a non-zero bounded
function. -/
def FourierNonzeroBoundedOnInterval (σ : ℝ → ℝ) : Prop :=
  ∃ (a b B : ℝ) (g : ℝ → ℂ), a < b ∧ Measurable g ∧ (∀ ξ ∈ Set.Ioo a b, ‖g ξ‖ ≤ B) ∧
    (∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ t, (σ t : ℂ) * fourier1 φ t = ∫ ξ in Set.Ioo a b, g ξ * φ ξ) ∧
    ∃ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo a b ∧
      ∫ ξ in Set.Ioo a b, g ξ * φ ξ ≠ 0

/-- The shallow network `x ↦ ∑_j a_j σ(ω_j · x + b_j)`. -/
noncomputable def net {d n : ℕ} (σ : ℝ → ℝ) (a b : Fin n → ℝ) (ω : Fin n → Rd d) (x : Rd d) : ℝ :=
  ∑ j, a j * σ (dot (ω j) x + b j)

/-- The Siegel–Xu conjecture: rate `n^{-1/2}` in Theorem 4 of arXiv:1904.02311. -/
def Goal : Prop :=
  ∀ σ : ℝ → ℝ, Measurable σ → (∃ M : ℝ, ∀ t, |σ t| ≤ M) → FourierNonzeroBoundedOnInterval σ →
    ∀ D : ℝ, ∃ C : ℝ, ∀ (d : ℕ), 1 ≤ d →
      ∀ Ω : Set (Rd d), MeasurableSet Ω → Bornology.IsBounded Ω → Metric.diam Ω ≤ D →
        ∀ f : Rd d → ℝ, InBarron f → ∀ n : ℕ, 1 ≤ n →
          ∃ (a b : Fin n → ℝ) (ω : Fin n → Rd d),
            ∫⁻ x in Ω, ENNReal.ofReal ((f x - net σ a b ω x) ^ 2) ≤
              ENNReal.ofReal ((volume Ω).toReal * C ^ 2 * barronNorm f ^ 2 / n)

end Boundless.Problems.Curated.SiegelXuBarronRateGeneralActivation
