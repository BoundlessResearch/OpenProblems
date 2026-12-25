/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B168fm-FM532): the
Guo–Wang–Zhang conjecture that Hörmander-type oscillatory integral operators satisfying
Bourgain's condition obey the Fourier restriction bounds.

Let `n ≥ 3`, `φ` a smooth phase on `ℝⁿ × ℝⁿ⁻¹` and `a` a smooth amplitude supported in
`Bⁿ × Bⁿ⁻¹`, with (H1) `rank ∇ₓ∇_ξ φ = n - 1` and (H2) the curvature condition
`det ∇²_ξ ⟨∇ₓφ(x; ξ), G₀(x; ξ₀)⟩|_{ξ = ξ₀} ≠ 0` on `supp a`, where `G₀ = ⋀_j ∂_{ξ_j} ∇ₓ φ`.
Put `T_N f(x) = ∫ e^{iNφ(x; ξ)} f(ξ) a(x; ξ) dξ`. Guo, Wang and Zhang (arXiv:2210.05851,
Invent. Math. 2024) conjecture that if Bourgain's condition holds at every point of `supp a`,
then `‖T_N f‖_{L^q} ≲ N^{-n/q} ‖f‖_∞` for every `q > 2n/(n-1)` (their (1.4)). The phase of the
paraboloid extension operator satisfies all hypotheses, so the conjecture contains the Fourier
restriction conjecture; for `n = 2` the bound holds for every Hörmander phase
(Carleson–Sjölin, Hörmander), so `Goal` takes `n ≥ 3`.

Formalisation choices:
* `n = m + 1` with `x ∈ ℝ^{m+1}` and `ξ ∈ ℝ^m` (`EuclideanSpace`); `φ`, `a` are real `C^∞`
  functions on all of `ℝ^{m+1} × ℝ^m` (only their values near `supp a` matter, so this loses no
  generality); `a` has compact support inside the product of the open unit balls.
* Partial derivatives are coordinate directional derivatives via `fderiv`.
* `G₀` is represented by the cofactor vector `V` of the `(m+1) × m` matrix `∇ₓ∇_ξ φ`
  (`V_i = det [e_i | ∂_{ξ_1}∇ₓφ | … | ∂_{ξ_m}∇ₓφ]`), which equals `G₀` up to a global sign.
* With `D_V g = ∑ᵢ Vᵢ(x; ξ) ∂_{xᵢ} g` acting in `x` only, (H2) is `det (D_V ∇²_ξ φ) ≠ 0`
  (equal to the source matrix since mixed partials of smooth functions commute) and
  Bourgain's condition is GWZ's equivalent form (Theorem 2.1): `D_V(D_V ∇²_ξ φ)` is a scalar
  multiple of `D_V ∇²_ξ φ` at the point.
* `‖f‖_∞ ≤ 1` is imposed pointwise on a measurable `f` (by linearity this is the general case);
  the constant `C` may depend on `φ, a, q`, as in (1.4).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped ContDiff

namespace Boundless.Problems.Curated.HormanderBourgainConditionRestriction

variable {m : ℕ}

/-- Space variable `x ∈ ℝ^{m+1}`. -/
abbrev X (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))
/-- Frequency variable `ξ ∈ ℝ^m`. -/
abbrev Ξ (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Partial derivative `∂_{xᵢ}`. -/
noncomputable def dx (i : Fin (m + 1)) (g : X m → Ξ m → ℝ) : X m → Ξ m → ℝ :=
  fun x ξ => fderiv ℝ (fun y => g y ξ) x (EuclideanSpace.single i 1)

/-- Partial derivative `∂_{ξⱼ}`. -/
noncomputable def dξ (j : Fin m) (g : X m → Ξ m → ℝ) : X m → Ξ m → ℝ :=
  fun x ξ => fderiv ℝ (fun η => g x η) ξ (EuclideanSpace.single j 1)

/-- The mixed Hessian `∇ₓ∇_ξ φ`, an `(m+1) × m` matrix. -/
noncomputable def mixedHessian (φ : X m → Ξ m → ℝ) (x : X m) (ξ : Ξ m) :
    Matrix (Fin (m + 1)) (Fin m) ℝ :=
  Matrix.of fun i j => dx i (dξ j φ) x ξ

/-- Cofactor normal vector `V(x; ξ)` of the columns `∂_{ξⱼ}∇ₓφ` (equal to `G₀` up to sign). -/
noncomputable def normalVec (φ : X m → Ξ m → ℝ) (x : X m) (ξ : Ξ m) (i : Fin (m + 1)) : ℝ :=
  (Matrix.of fun (r c : Fin (m + 1)) =>
    (Fin.cases (if r = i then (1 : ℝ) else 0) (fun j => mixedHessian φ x ξ r j) c : ℝ)).det

/-- The vector field `D_V g = ∑ᵢ Vᵢ ∂_{xᵢ} g`, differentiating in `x` only. -/
noncomputable def dV (φ : X m → Ξ m → ℝ) (g : X m → Ξ m → ℝ) : X m → Ξ m → ℝ :=
  fun x ξ => ∑ i, normalVec φ x ξ i * dx i g x ξ

/-- Entries of the frequency Hessian `∇²_ξ φ`. -/
noncomputable def hessξ (φ : X m → Ξ m → ℝ) (j k : Fin m) : X m → Ξ m → ℝ :=
  dξ j (dξ k φ)

/-- (H1): `rank ∇ₓ∇_ξ φ = m` at `(x, ξ)`. -/
def H1 (φ : X m → Ξ m → ℝ) (x : X m) (ξ : Ξ m) : Prop :=
  (mixedHessian φ x ξ).rank = m

/-- (H2): `det (D_V ∇²_ξ φ)(x; ξ) ≠ 0`. -/
def H2 (φ : X m → Ξ m → ℝ) (x : X m) (ξ : Ξ m) : Prop :=
  (Matrix.of fun j k => dV φ (hessξ φ j k) x ξ).det ≠ 0

/-- Bourgain's condition at `(x; ξ)` (GWZ Theorem 2.1): `(V·∇ₓ)²∇²_ξ φ` is a multiple of
`(V·∇ₓ)∇²_ξ φ`. -/
def BourgainCondition (φ : X m → Ξ m → ℝ) (x : X m) (ξ : Ξ m) : Prop :=
  ∃ c : ℝ, ∀ j k : Fin m, dV φ (dV φ (hessξ φ j k)) x ξ = c * dV φ (hessξ φ j k) x ξ

/-- The oscillatory integral operator `T_N f(x) = ∫ e^{iNφ(x;ξ)} f(ξ) a(x;ξ) dξ`. -/
noncomputable def oscOp (φ a : X m → Ξ m → ℝ) (N : ℝ) (f : Ξ m → ℂ) (x : X m) : ℂ :=
  ∫ ξ, Complex.exp (Complex.I * (N * φ x ξ)) * f ξ * (a x ξ : ℂ)

/-- Hypotheses of the conjecture on the phase `φ` and amplitude `a`. -/
def Admissible (φ a : X m → Ξ m → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧ ContDiff ℝ ∞ (Function.uncurry a) ∧
    HasCompactSupport (Function.uncurry a) ∧
    tsupport (Function.uncurry a) ⊆ Metric.ball 0 1 ×ˢ Metric.ball 0 1 ∧
    (∀ x ∈ Metric.ball (0 : X m) 1, ∀ ξ ∈ Metric.ball (0 : Ξ m) 1, H1 φ x ξ) ∧
    (∀ p ∈ tsupport (Function.uncurry a), H2 φ p.1 p.2 ∧ BourgainCondition φ p.1 p.2)

/-- Guo–Wang–Zhang conjecture: for `n = m + 1 ≥ 3`, under (H1), (H2) and Bourgain's condition
on `supp a`, `‖T_N f‖_{L^q} ≤ C N^{-n/q}` for all `q > 2n/(n-1)`, `N ≥ 1`, `‖f‖_∞ ≤ 1`. -/
def Goal : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ φ a : X m → Ξ m → ℝ, Admissible φ a →
    ∀ q : ℝ, 2 * ((m : ℝ) + 1) / m < q → ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N →
      ∀ f : Ξ m → ℂ, Measurable f → (∀ ξ, ‖f ξ‖ ≤ 1) →
        eLpNorm (oscOp φ a N f) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (C * N ^ (-((m : ℝ) + 1) / q))

end Boundless.Problems.Curated.HormanderBourgainConditionRestriction
