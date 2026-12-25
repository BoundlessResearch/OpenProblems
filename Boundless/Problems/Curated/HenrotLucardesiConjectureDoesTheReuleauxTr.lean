/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B162fm-CG520): does the
Reuleaux triangle maximise the first Dirichlet eigenvalue of the `p`-Laplacian among planar
bodies of constant width (Henrot–Lucardesi)?

Henrot and Lucardesi (arXiv:2011.07244) proved that the Reuleaux triangle maximises the Cheeger
constant (`p = 1`) among planar bodies of a given constant width and conjectured the same for the
first eigenvalue of the `p`-Laplacian for every `p ∈ (1, ∞)`. The case `p = ∞` (inverse inradius)
is classical and `p = 2` was proved by Bogosel (arXiv:2610.36382); `p ∈ (1, 2) ∪ (2, ∞)` is open.

Formalisation choices:
* A body of constant width `1` is a compact convex `K ⊆ ℝ²` with nonempty interior whose width
  `sup_K ⟪x, u⟫ - inf_K ⟪x, u⟫` equals `1` for every unit vector `u`.
* The Reuleaux triangle is the intersection of the three closed unit disks centred at the vertices
  of the unit equilateral triangle `(0,0), (1,0), (1/2, √3/2)`; the eigenvalue is invariant under
  rigid motions, so this choice is harmless.
* `λ_p(Ω)` is the variational first Dirichlet eigenvalue: the infimum of the Rayleigh quotient
  `∫ |∇φ|^p / ∫ |φ|^p` over nonzero `C^1` functions with compact support inside `Ω` (dense in
  `W_0^{1,p}(Ω)`, so the infimum is the same). Integrals are lower Lebesgue integrals in `ℝ≥0∞`,
  avoiding junk values.
* `Goal` states the conjecture for all `p > 1` (it includes the settled case `p = 2`).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal

namespace Boundless.Problems.Curated.ReuleauxPLaplacianMaximizer

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Width of `K` in the unit direction `u`. -/
noncomputable def width (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ x u) '' K) - sInf ((fun x => inner ℝ x u) '' K)

def IsConstantWidthOne (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∀ u : Plane, ‖u‖ = 1 → width K u = 1

noncomputable def reuleauxTriangle : Set Plane :=
  Metric.closedBall !₂[0, 0] 1 ∩ Metric.closedBall !₂[1, 0] 1 ∩
    Metric.closedBall !₂[1 / 2, Real.sqrt 3 / 2] 1

noncomputable def rayleighQuotient (p : ℝ) (φ : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ φ x‖ ^ p)) / ∫⁻ x, ENNReal.ofReal (|φ x| ^ p)

noncomputable def firstEigenvalue (p : ℝ) (Ω : Set Plane) : ℝ≥0∞ :=
  ⨅ (φ : Plane → ℝ) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
    (_ : φ ≠ 0), rayleighQuotient p φ

def Goal : Prop :=
  ∀ p : ℝ, 1 < p → ∀ K : Set Plane, IsConstantWidthOne K →
    firstEigenvalue p (interior K) ≤ firstEigenvalue p (interior reuleauxTriangle)

end Boundless.Problems.Curated.ReuleauxPLaplacianMaximizer
