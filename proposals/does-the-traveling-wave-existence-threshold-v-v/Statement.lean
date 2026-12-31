import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# SE975: Traveling Wave Existence Threshold for General Jump-Size Distributions

Source: Yuliy Baryshnikov and Alexander L. Stolyar,
"A large-scale particle system with independent jumps and distributed synchronization",
arXiv:2311.17052v3 [math.PR] (Advances in Applied Probability 57(2), 2025, 677–707),
Abstract, Equation (10), and Section 11.1 (Conjecture 15(i)).

Consider a mean-field limit (MFL) of particles on `ℝ` executing independent forward
jumps at Poisson rate `λ > 0` with jump-size distribution `μ` (supported on `(0, ∞)`
with CDF `J(u) = μ((-∞, u])`) and unit-rate pairwise forward synchronization jumps.

A *traveling wave shape (TWS)* of speed `v > 0` is a continuously differentiable
probability CDF `φ : ℝ → ℝ` satisfying Equation (10):
  `v * φ'(x) = λ * ∫_{-∞}^{x} φ'(y) * (1 - J(x - y)) dy + φ(x) * (1 - φ(x))`.

When `μ` has a finite exponential moment on some `(0, α)` (`α > 0`), let
  `v(ζ) = (λ * ∫ e^{ζ u} dμ(u) - λ + 1) / ζ`   for `ζ > 0` with `∫ e^{ζ u} dμ < ∞`,
and define the critical minimum speed `v_{**} = inf_{ζ > 0} v(ζ)`.

Baryshnikov and Stolyar proved for exponentially distributed jumps that a unique
(up to horizontal translation) TWS exists iff `v ≥ v_{**}`, and conjectured
(Conjecture 15(i)) that this threshold extends to all positive jump-size distributions
with `α > 0`.
-/

namespace DriveCurated.Batch228.SE975

open MeasureTheory Filter Topology

/-- Cumulative distribution function `J(u) = μ((-∞, u])` of a probability measure `μ` on `ℝ`. -/
noncomputable def jumpCDF (μ : Measure ℝ) (u : ℝ) : ℝ :=
  (μ (Set.Iic u)).toReal

/-- `μ` has a finite exponential moment of order `ζ` (`L(-ζ) = ∫ e^{ζ u} dμ(u) < ∞`). -/
def HasExpMoment (μ : Measure ℝ) (ζ : ℝ) : Prop :=
  Integrable (fun u : ℝ => Real.exp (ζ * u)) μ

/-- The moment generating function `L(-ζ) = ∫ e^{ζ u} dμ(u)`. -/
noncomputable def jumpMGF (μ : Measure ℝ) (ζ : ℝ) : ℝ :=
  ∫ u : ℝ, Real.exp (ζ * u) ∂μ

/-- Rate-function speed curve `v(ζ) = (λ * L(-ζ) - λ + 1) / ζ`. -/
noncomputable def speedCurve (lam : ℝ) (μ : Measure ℝ) (ζ : ℝ) : ℝ :=
  (lam * jumpMGF μ ζ - lam + 1) / ζ

/-- Critical speed `v_{**} = inf { v(ζ) | ζ > 0, L(-ζ) < ∞ }`. -/
noncomputable def criticalSpeed (lam : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf {w : ℝ | ∃ ζ : ℝ, 0 < ζ ∧ HasExpMoment μ ζ ∧ w = speedCurve lam μ ζ}

/-- A continuously differentiable probability CDF `φ : ℝ → ℝ` is a traveling wave shape
    (TWS) of speed `v > 0` for jump rate `λ` and jump-size law `μ` iff it satisfies
    Baryshnikov–Stolyar Equation (10) everywhere on `ℝ`. -/
def IsTravelingWaveShape (lam : ℝ) (μ : Measure ℝ) (v : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < v ∧
  Monotone φ ∧
  Tendsto φ atBot (nhds 0) ∧
  Tendsto φ atTop (nhds 1) ∧
  ∃ φ' : ℝ → ℝ,
    Continuous φ' ∧
    (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧
    (∀ x : ℝ,
      IntegrableOn (fun y : ℝ => φ' y * (1 - jumpCDF μ (x - y))) (Set.Iic x) volume ∧
      v * φ' x =
        lam * (∫ y in Set.Iic x, φ' y * (1 - jumpCDF μ (x - y))) + φ x * (1 - φ x))

/-- **Open Problem SE975** (Baryshnikov & Stolyar `arXiv:2311.17052v3`, Conjecture 15(i)):
    For every jump rate `λ > 0` and every probability distribution `μ` on `(0, ∞)` having
    a finite exponential moment (`∃ ζ > 0, HasExpMoment μ ζ`), a traveling wave shape
    exists for speed `v > 0` if and only if `v ≥ v_{**}`, and when `v ≥ v_{**}` the TWS
    is unique up to horizontal translation. -/
def TravelingWaveGeneralJumpThreshold : Prop :=
  ∀ (lam : ℝ) (μ : Measure ℝ),
    0 < lam →
    IsProbabilityMeasure μ →
    μ (Set.Iic (0 : ℝ)) = 0 →
    (∃ ζ : ℝ, 0 < ζ ∧ HasExpMoment μ ζ) →
    ∀ v : ℝ, 0 < v →
      (criticalSpeed lam μ ≤ v →
        (∃ φ : ℝ → ℝ, IsTravelingWaveShape lam μ v φ) ∧
        (∀ φ₁ φ₂ : ℝ → ℝ,
          IsTravelingWaveShape lam μ v φ₁ →
          IsTravelingWaveShape lam μ v φ₂ →
          ∃ c : ℝ, ∀ x : ℝ, φ₂ x = φ₁ (x + c))) ∧
      (v < criticalSpeed lam μ →
        ¬ ∃ φ : ℝ → ℝ, IsTravelingWaveShape lam μ v φ)

/-- Sanity check: Every `IsTravelingWaveShape` is bounded in `[0, 1]` on `ℝ`. -/
theorem sanity_tws_bounds {lam : ℝ} {μ : Measure ℝ} {v : ℝ} {φ : ℝ → ℝ}
    (h : IsTravelingWaveShape lam μ v φ) (x : ℝ) :
    0 ≤ φ x ∧ φ x ≤ 1 := by
  rcases h with ⟨_, hmono, hbot, htop, _⟩
  constructor
  · by_contra hlt
    push Not at hlt
    have hmem : Set.Ioi (φ x) ∈ nhds (0 : ℝ) := isOpen_Ioi.mem_nhds hlt
    have hev := hbot.eventually hmem
    rw [Filter.eventually_atBot] at hev
    rcases hev with ⟨M, hM⟩
    have hle := hmono (min_le_right M x)
    have hgt : φ x < φ (min M x) := hM (min M x) (min_le_left M x)
    linarith
  · by_contra hgt
    push Not at hgt
    have hmem : Set.Iio (φ x) ∈ nhds (1 : ℝ) := isOpen_Iio.mem_nhds hgt
    have hev := htop.eventually hmem
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    have hle := hmono (le_max_right M x)
    have hlt2 : φ (max M x) < φ x := hM (max M x) (le_max_left M x)
    linarith

end DriveCurated.Batch228.SE975
