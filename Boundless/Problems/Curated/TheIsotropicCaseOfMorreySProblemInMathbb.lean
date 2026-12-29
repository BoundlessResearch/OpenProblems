/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B176ai-AS1482): the isotropic
case of Morrey's problem in `ℝ^{3×3}` — does rank-one convexity imply quasiconvexity for isotropic
integrands?

Source: S. Conti, G. Dolzmann and P. Dondl, "A non-isotropic rank-one convex function that is not
quasiconvex" (arXiv:2610.31886v1, 22 Oct 2026). After constructing a rank-one convex, non-quasiconvex
function on `ℝ^{3×3}`, the introduction notes: "The function is not isotropic (i.e. not invariant
under `F ↦ FQ`); the isotropic case remains open", pointing to [8, Conjecture 1] for a homogeneous
version. For `n ≥ 3` no isotropic example is known.

Quasiconvexity (their definition): a continuous `f` is quasiconvex if
`f(F) ≤ ⨍_{(0,1)ⁿ} f(F + ∇ψ) dx` for all `F` and all `ψ ∈ C_c^∞((0,1)ⁿ; ℝᵐ)`. Rank-one convexity:
`t ↦ f(F + t·a⊗b)` is convex for all `F`, `a`, `b`. Isotropy is characterised by invariance under
`F ↦ FQ`; together with frame indifference `f(QF) = f(F)` for `Q ∈ SO(3)` this gives
`f(QFR) = f(F)` for `Q, R ∈ SO(3)`.

What `Goal` states: the positive answer in the isotropic `3 × 3` case — every continuous, isotropic,
rank-one convex `f : Matrix (Fin 3) (Fin 3) ℝ → ℝ` is quasiconvex. An isotropic counterexample would
disprove `Goal`; this is the open yes/no question the source records.

Formalisation choices.
* Test domain: the open unit cube `(0,1)³`, which has measure 1, so the average is the integral.
* Test maps: `φ : ℝ³ → ℝ³` that are `C^∞`, compactly supported, with support inside the cube — i.e.
  `C_c^∞((0,1)³; ℝ³)`. (The defective supplied statement required only `Differentiable φ` vanishing
  off the closed cube; a differentiable `φ` with non-integrable `|∇φ|²` then makes the integral
  junk and falsifies the inequality for genuinely quasiconvex `f`. Compact support plus smoothness
  makes `∇φ` continuous and bounded, so the integrand is continuous and integrable.)
* `Dφ(x)` is the matrix with entries `∂_j φ_i (x)`, read off from `fderiv`.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

namespace Boundless.Problems.Curated.MorreyIsotropicThreeByThree

open MeasureTheory

/-- The open unit cube in `ℝ³`. -/
def unitCube : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1

/-- `Q` is a rotation: `QᵀQ = I` and `det Q = 1`. -/
def IsRotation (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Q.transpose * Q = 1 ∧ Q.det = 1

/-- Isotropy together with frame indifference: `f(QFR) = f(F)` for all rotations `Q`, `R`. -/
def Isotropic (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ (Q R F : Matrix (Fin 3) (Fin 3) ℝ), IsRotation Q → IsRotation R → f (Q * F * R) = f F

/-- Convex along every rank-one line. -/
def RankOneConvex (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
    ConvexOn ℝ Set.univ fun t : ℝ => f (A + t • Matrix.vecMulVec a b)

/-- The Jacobian matrix `(∂_j φ_i)(x)`. -/
noncomputable def jac (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i

/-- Morrey quasiconvexity, tested on the unit cube with `C_c^∞` maps. -/
def Quasiconvex (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ unitCube →
      f A ≤ ∫ x in unitCube, f (A + jac φ x)

/-- The isotropic case of Morrey's problem in `ℝ^{3×3}` has a positive answer. -/
def Goal : Prop :=
  ∀ f : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
    Continuous f → Isotropic f → RankOneConvex f → Quasiconvex f

end Boundless.Problems.Curated.MorreyIsotropicThreeByThree
