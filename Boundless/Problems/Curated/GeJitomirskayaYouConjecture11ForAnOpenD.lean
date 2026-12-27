/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170ai-AS1422): Ge–Jitomirskaya–
You Conjecture 1(1): for an open dense set of analytic potentials, are the Type I energies of the
quasiperiodic Schrödinger operator open and dense in its spectrum?

Question: for an irrational frequency `α` and a 1-periodic real-analytic potential `v` extending
holomorphically to the strip `|Im z| < h`, consider `(Hψ)_n = ψ_{n+1} + ψ_{n-1} + v(x + nα) ψ_n`
with transfer matrices `A^{E-v}(z) = [[E - v(z), -1], [1, 0]]` and complexified Lyapunov exponent
`L(E, η) = lim (1/n) ∫₀¹ log ‖A_n^{E-v}(x + iη)‖ dx`. By Avila's global theory `η ↦ L(E, η)` is
convex and piecewise affine with slopes in `2πℤ`. An energy `E` in the spectrum `Σ` is Type I if
the slope (acceleration, in units of `2π`) just after the first turning point `η₁(E)` is `1`.
Ge, Jitomirskaya and You ("The Robust Ten Martini Problem", arXiv:2609.15812, Sept 2026),
Conjecture 1(1): for every irrational `α` and every `h > 0`, for an open and dense set of
`v ∈ C^ω_h`, the set of Type I energies is open and dense in `Σ`. The answer may be negative;
`Goal` states the conjectured (positive) answer, and `¬ Goal` would be a counterexample.

Source for open status: X. Li, arXiv:2611.35528v1 (26 Nov 2026), Section 1.2, which disproves
parts 1(2)–(3) of the conjecture and says that a weaker density question remains open: "Our results
do not settle this assertion."

What `Goal` states: for every `r > 0` and irrational `α` there is a set `U` of strip-analytic
potentials, open and dense for the sup norm on the strip `|Im z| < r`, such that for every `v ∈ U`
the set `T` of Type I energies in the spectrum `S` is relatively open in `S` and dense in `S`.

Modelling choices:
* `C^ω_r` is modelled as functions `v : ℂ → ℂ` that are 1-periodic, real on `ℝ`, holomorphic on the
  open strip `|Im z| < r` and bounded there, with the sup-norm distance on the strip; values off
  the strip play no role.
* `L(E, η)` is the `limsup` over `n` of `(1/n) ∫₀¹ log ‖A_n(x + iη)‖_F dx` (the limit exists; the
  Frobenius norm gives the same exponent as the operator norm).
* Type I: there is `η₁ ∈ [0, r)` with `L(E, ·)` constant on `[0, η₁]` and right derivative of
  `L(E, ·)/(2π)` at `η₁` equal to `1`; so `η₁` is the first turning point and the acceleration
  there is `1`.
* The spectrum is described by Johnson's theorem: `E ∈ Σ` iff the cocycle `(α, A^{E-v})` is not
  uniformly hyperbolic, and uniform hyperbolicity of `SL(2)` cocycles is expressed as uniform
  exponential growth `‖A_n(x)‖ ≥ C e^{γ n}` for all real `x` and all `n`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.LiminfLimsup

namespace Boundless.Problems.Curated.TypeIEnergiesOpenDense

open MeasureTheory Filter Topology

/-- The open strip `|Im z| < r`. -/
def strip (r : ℝ) : Set ℂ := {z : ℂ | |z.im| < r}

/-- `v` is a 1-periodic potential, real on `ℝ`, holomorphic and bounded on the strip `|Im z| < r`. -/
def IsStripAnalytic (r : ℝ) (v : ℂ → ℂ) : Prop :=
  0 < r ∧
  (∀ z : ℂ, v (z + 1) = v z) ∧
  (∀ x : ℝ, (v (x : ℂ)).im = 0) ∧
  DifferentiableOn ℂ v (strip r) ∧
  ∃ M : ℝ, ∀ z ∈ strip r, ‖v z‖ ≤ M

/-- `‖v z - w z‖ < ε` at every point of the strip (same neighbourhoods as the sup norm). -/
def StripClose (r ε : ℝ) (v w : ℂ → ℂ) : Prop :=
  ∀ z ∈ strip r, ‖v z - w z‖ < ε

/-- The Schrödinger transfer matrix `A^{E-v}(z)`. -/
def transfer (v : ℂ → ℂ) (E : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(E : ℂ) - v z, -1; 1, 0]

/-- The cocycle product `A_n(z) = A(z + (n-1)α) ⋯ A(z)`. -/
def cocycle (v : ℂ → ℂ) (α E : ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, z => transfer v E (z + ((n : ℝ) * α : ℂ)) * cocycle v α E n z

/-- Frobenius norm of a `2 × 2` complex matrix. -/
noncomputable def frob (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2)

/-- Complexified Lyapunov exponent `L(E, η)`. -/
noncomputable def lyapunov (v : ℂ → ℂ) (α E η : ℝ) : ℝ :=
  limsup (fun n : ℕ =>
    if n = 0 then (0 : ℝ)
    else (1 / (n : ℝ)) * ∫ x in Set.Icc (0 : ℝ) 1,
      Real.log (frob (cocycle v α E n ((x : ℂ) + (η : ℂ) * Complex.I)))) atTop

/-- The right derivative of `η ↦ L(E, η) / (2π)` at `η₀` equals `ω`. -/
def HasAcceleration (v : ℂ → ℂ) (α E η₀ ω : ℝ) : Prop :=
  Tendsto (fun δ : ℝ => (lyapunov v α E (η₀ + δ) - lyapunov v α E η₀) / (2 * Real.pi * δ))
    (𝓝[>] 0) (𝓝 ω)

/-- Uniform hyperbolicity of `(α, A^{E-v})`, as uniform exponential growth on the real line. -/
def IsUniformlyHyperbolic (v : ℂ → ℂ) (α E : ℝ) : Prop :=
  ∃ C > 0, ∃ γ > 0, ∀ n : ℕ, ∀ x : ℝ,
    C * Real.exp (γ * (n : ℝ)) ≤ frob (cocycle v α E n (x : ℂ))

/-- The spectrum (Johnson's theorem): energies at which the cocycle is not uniformly hyperbolic. -/
def spectrum (v : ℂ → ℂ) (α : ℝ) : Set ℝ :=
  {E : ℝ | ¬ IsUniformlyHyperbolic v α E}

/-- `E` is Type I: `L(E, ·)` is constant on `[0, η₁]` and has acceleration `1` just after `η₁`. -/
def IsTypeI (r : ℝ) (v : ℂ → ℂ) (α E : ℝ) : Prop :=
  ∃ η₁ : ℝ, 0 ≤ η₁ ∧ η₁ < r ∧
    (∀ η, 0 ≤ η → η ≤ η₁ → lyapunov v α E η = lyapunov v α E 0) ∧
    HasAcceleration v α E η₁ 1

/-- Ge–Jitomirskaya–You Conjecture 1(1). -/
def Goal : Prop :=
  ∀ r : ℝ, 0 < r → ∀ α : ℝ, Irrational α →
  ∃ U : Set (ℂ → ℂ),
    (∀ v ∈ U, IsStripAnalytic r v) ∧
    (∀ v ∈ U, ∃ ε > 0, ∀ w, IsStripAnalytic r w → StripClose r ε v w → w ∈ U) ∧
    (∀ v, IsStripAnalytic r v → ∀ ε > 0, ∃ w ∈ U, StripClose r ε v w) ∧
    (∀ v ∈ U,
      (∀ E ∈ spectrum v α, IsTypeI r v α E →
        ∃ δ > 0, ∀ E' ∈ spectrum v α, |E' - E| < δ → IsTypeI r v α E') ∧
      (∀ E ∈ spectrum v α, ∀ δ > 0,
        ∃ E' ∈ spectrum v α, IsTypeI r v α E' ∧ |E' - E| < δ))

end Boundless.Problems.Curated.TypeIEnergiesOpenDense
