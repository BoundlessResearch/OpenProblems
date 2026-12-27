/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B172ai-AS1447): Arnold's
strong gradient conjecture. Does the unit tangent `ẋ(t)/|ẋ(t)|` of a convergent gradient
trajectory of a real-analytic function have a limit?

Source: B. Choi and P.-K. Hung, "Thom's gradient conjecture for nonlinear evolution equations",
arXiv:2405.17510v3, §1: "Kurdyka-Mostowski-Parusiński [KMP00] settled this conjecture [Thom's:
the secants `(x(t) − x_∞)/|x(t) − x_∞|` converge] by showing a stronger result that the secant has
a finite length on the unit sphere. However, a stronger conjecture by Arnold [Arn04], concerning
the convergence of the gradient `ẋ(t)/|ẋ(t)|`, remains open." [Arn04] is Arnold's Problems
(Springer/PHASIS, 2004).

What `Goal` states: for every `n ≥ 2`, every real-analytic `f : ℝⁿ → ℝ` and every trajectory
`x` of `ẋ = −∇f(x)` on `t > 0` with `∇f(x(t)) ≠ 0` and `x(t) → x_∞`, the unit vector
`−∇f(x(t)) / |∇f(x(t))| = ẋ(t)/|ẋ(t)|` converges to some unit vector as `t → ∞`.

Modelling choices and caveats:
* `f` is required to be analytic on all of `ℝⁿ` (`AnalyticOnNhd ℝ f univ`). Arnold's conjecture
  is local (`f` analytic near the limit point), so `Goal` is the special case of entire
  real-analytic potentials. It is still open: it contains all polynomials, and a local
  counterexample does not obviously extend to an entire one.
* `n ≥ 2`: for `n = 1` the statement is trivial. The plane `n = 2` is included; we did not find
  a source settling the planar case of Arnold's (tangent) version, so no claim about it is made
  here.
* The nonstationarity hypothesis `∇f(x(t)) ≠ 0` excludes the constant trajectory at a critical
  point (for which the unit tangent is undefined); by uniqueness of solutions it is the same as
  `x(t) ≠ x_∞` for all `t`.
* `∇f` is Mathlib's `gradient` on `EuclideanSpace ℝ (Fin n)`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Boundless.Problems.Curated.ArnoldGradientDirectionConjecture

open Filter Topology

/-- `x` is a nonstationary trajectory of `ẋ = −∇f(x)` on `t > 0` converging to `xInf`. -/
def IsConvergentGradientTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (xInf : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t : ℝ, 0 < t → HasDerivAt x (-gradient f (x t)) t) ∧
  (∀ t : ℝ, 0 < t → gradient f (x t) ≠ 0) ∧
  Tendsto x atTop (𝓝 xInf)

/-- Arnold's strong gradient conjecture for entire real-analytic potentials on `ℝⁿ`, `n ≥ 2`. -/
def Goal : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, AnalyticOnNhd ℝ f Set.univ →
  ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (xInf : EuclideanSpace ℝ (Fin n)),
    IsConvergentGradientTrajectory f x xInf →
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      Tendsto (fun t => ‖gradient f (x t)‖⁻¹ • (-gradient f (x t))) atTop (𝓝 v)

end Boundless.Problems.Curated.ArnoldGradientDirectionConjecture
