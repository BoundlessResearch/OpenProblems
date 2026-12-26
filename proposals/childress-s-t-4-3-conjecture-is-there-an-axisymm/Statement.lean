/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B172ai-AS1441): Childress's
`t^{4/3}` conjecture for axisymmetric Euler flows without swirl. Is there a global smooth
finite-energy axisymmetric no-swirl Euler flow on `ℝ³` whose vorticity maximum attains the rate
`t^{4/3}`?

Sources: S. Childress, "Growth of anti-parallel vorticity in Euler flows", Physica D 237 (2008),
1921–1925, proposed `t^{4/3}` as the natural scale of `‖Ω(t)‖_{L^∞}`. The upper bound
`‖Ω(t)‖_{L^∞} ≲ t^{4/3}` was proved by Lim–Jeong (arXiv:2409.19497) for compactly supported
initial vorticity, and by Shao–Wei–Zhang and Egamberganov–Yao in other classes. D. Cao, J. Fan and
G. Qin, "Linear Growth of the Vorticity Maximum for Axisymmetric Euler Flows Without Swirl",
arXiv:2511.03171v4, §1: "A rigorous construction of an Euler solution attaining the predicted
`t^{4/3}` growth remains open", and "Childress's `t^{4/3}` conjecture remains open".

What `Goal` states: there are a velocity `u` and a pressure `p` on `[0, ∞) × ℝ³` such that
* `u` and `p` are jointly `C^∞` in `(t, x)` on `[0, ∞) × ℝ³`;
* `(u, p)` solves the incompressible Euler equations `∂ₜu + (u·∇)u + ∇p = 0`, `∇·u = 0`;
* for every `t ≥ 0`, `u(t) ∈ L²(ℝ³)` (finite energy), the vorticity `Ω(t) = ∇ × u(t)` has
  compact support, and `u(t)` is axisymmetric without swirl;
* the velocity gradient is bounded on `[0, t'] × ℝ³` for every `t'`;
and some `c > 0` satisfies `‖Ω(t)‖_{L^∞} ≥ c t^{4/3}` for arbitrarily large `t`, i.e.
`limsup_{t→∞} ‖Ω(t)‖_{L^∞} / t^{4/3} > 0`.

Why this is the faithful class (the defects of the supplied statement were the missing energy and
Biot–Savart conditions and the missing regularity across the axis):
* Finite energy pins down the velocity: a divergence-free, curl-free `L²` field on `ℝ³` is `0`,
  so `u(t)` is the Biot–Savart velocity of `Ω(t)`. Infinite-energy backgrounds such as the strain
  `(a r, −2a z)`, which stretch vortex rings exponentially, are excluded.
* `u` is smooth as a map on `ℝ³` in Cartesian coordinates, so it is automatically regular across
  the symmetry axis (`u_r` odd in `r`).
* Smooth axisymmetric no-swirl data with compactly supported vorticity have a unique global
  smooth solution (Ukhovskii–Yudovich), which has compactly supported vorticity and bounded
  velocity gradient on bounded time intervals; the conditions above hold for it and select it.
* The growth form: Cao–Fan–Qin ask for a solution attaining the `t^{4/3}` rate. `Goal` uses the
  weakest such form (along a sequence of times). Requiring `‖Ω(t)‖_{L^∞} ≥ c t^{4/3}` for all
  large `t` would be a stronger variant. Since the vorticity is continuous and compactly
  supported, `‖Ω(t)‖_{L^∞}` is a maximum, written as `∃ x` below.
* Data class: Goal asks for smooth data. The source's own results use the wider class of
  compactly supported `ω₀` with `ω₀, ω₀/r ∈ L¹ ∩ L^∞`; a smooth example is in particular an example
  in that class.
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)`; axial symmetry is equivariance under the rotations `R_θ`
  about the `x₃`-axis, and "no swirl" means `x₁ u₂ − x₂ u₁ = 0` (no `e_θ` component).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Trace

namespace Boundless.Problems.Curated.ChildressVorticityGrowth

open scoped ContDiff

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Rotation by angle `θ` about the `x₃`-axis. -/
noncomputable def rot (θ : ℝ) (x : E3) : E3 :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- `v` is axisymmetric (equivariant under rotations about the `x₃`-axis) and has no swirl. -/
def IsAxisymmetricNoSwirl (v : E3 → E3) : Prop :=
  (∀ (θ : ℝ) (x : E3), v (rot θ x) = rot θ (v x)) ∧
  ∀ x : E3, x 0 * v x 1 - x 1 * v x 0 = 0

/-- Partial derivative `∂ⱼ vᵢ` at `x`. -/
noncomputable def pd (v : E3 → E3) (x : E3) (i j : Fin 3) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single j 1) i

/-- Vorticity `∇ × v` at `x`. -/
noncomputable def curl (v : E3 → E3) (x : E3) : E3 :=
  !₂[pd v x 2 1 - pd v x 1 2, pd v x 0 2 - pd v x 2 0, pd v x 1 0 - pd v x 0 1]

/-- Divergence of `v` at `x`. -/
noncomputable def divergence (v : E3 → E3) (x : E3) : ℝ :=
  LinearMap.trace ℝ E3 (fderiv ℝ v x : E3 →ₗ[ℝ] E3)

/-- `(u, p)` is a global smooth finite-energy axisymmetric no-swirl Euler flow on `[0, ∞) × ℝ³`
with compactly supported vorticity and locally bounded velocity gradient. -/
def IsGlobalNoSwirlEulerFlow (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × E3 => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × E3 => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t : ℝ, 0 < t → ∀ x : E3,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) + gradient (p t) x = 0) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ x : E3, divergence (u t) x = 0) ∧
  (∀ t : ℝ, 0 ≤ t → MeasureTheory.MemLp (u t) 2) ∧
  (∀ t : ℝ, 0 ≤ t → HasCompactSupport (curl (u t))) ∧
  (∀ t : ℝ, 0 ≤ t → IsAxisymmetricNoSwirl (u t)) ∧
  (∀ t' : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc 0 t', ∀ x : E3, ‖fderiv ℝ (u t) x‖ ≤ C)

/-- Childress's `t^{4/3}` growth is attained: `limsup_{t→∞} ‖Ω(t)‖_{L^∞} / t^{4/3} > 0` for some
global smooth finite-energy axisymmetric no-swirl Euler flow. -/
def Goal : Prop :=
  ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ), IsGlobalNoSwirlEulerFlow u p ∧
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ 0 < t ∧ ∃ x : E3,
      c * t ^ ((4 : ℝ) / 3) ≤ ‖curl (u t) x‖

end Boundless.Problems.Curated.ChildressVorticityGrowth
