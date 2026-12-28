/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B173ai-AS1452): the
higher-genus embedded constant-mean-curvature (CMC) spherical-cap conjecture — must every compact
embedded surface in `ℝ³` of nonzero constant mean curvature with boundary the unit circle be a
spherical cap, for surfaces of arbitrary genus?

Source: José M. Espinar, "The spherical cap conjecture for immersed disks" (arXiv:2609.24766v1,
2026-09-21). The paper proves the conjecture for immersed topological disks and states, of the
general case: "The conjecture for compact embedded surfaces of arbitrary genus, also stated in [18],
remains open." It is Conjecture 1 of the survey by Rafael López (arXiv:2505.01143; Contemp. Math.
821, 2025). No 2026 resolution found.

What `Goal` states: for every `C²` function `φ : ℝ³ → ℝ`, every set `Sset` and every nonzero `H`,
if `Sset` is a compact connected subset of the regular level set `{φ = 0}` (gradient nonzero on
`Sset`), has constant level-set mean curvature `H`, contains the unit circle `Γ` as boundary with
`Γ ⊆ closure (Sset \ Γ)` (ensuring `Sset` is a genuine 2-dimensional surface with boundary `Γ`
rather than degenerating to `Γ` itself) and is relatively open in `{φ = 0}` away from `Γ`, then
`Sset` is contained in a sphere of radius `1/|H|` centred on the `z`-axis.

Formalisation / modelling choices:
* The embedded surface is modelled as a compact subset `Sset` of a single regular `C²` level set
  `{φ = 0}` with `∇φ ≠ 0` on `Sset` (`grad3`); its genus is implicit (not an explicit parameter) —
  the single global regular level set stands in for the embeddedness hypothesis. This is the stated
  modelling caveat: genus is not explicitly constrained.
* `levelSetMeanCurv φ p = ½ ∇·(∇φ/‖∇φ‖)` is the mean curvature of the level set at `p`; constant
  mean curvature `H` is imposed pointwise on `Sset`.
* `boundaryCircle3D` is the unit circle `Γ = {x² + y² = 1, z = 0}`, required to lie in `Sset` and
  in `closure (Sset \ boundaryCircle3D)` (ruling out the degenerate 1D case `Sset = Γ`), with
  `Sset` relatively open in `{φ = 0}` at every interior (non-boundary) point.
* Conclusion: `Sset` lies on a sphere `x² + y² + (z - z₀)² = (1/|H|)²` (a spherical cap). `H ≠ 0`
  is required (for `H = 0` the flat disk, not a cap, is the minimal surface).
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace Boundless.Problems.Curated.EmbeddedCMCSphericalCap

/-- Euclidean 3-space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean gradient `∇φ(p) ∈ ℝ³`. -/
noncomputable def grad3 (φ : Vec3 → ℝ) (p : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i =>
    fderiv ℝ φ p (EuclideanSpace.single i (1 : ℝ)))

/-- Unit normal field `N_φ(p) = ∇φ(p) / ‖∇φ(p)‖` of a regular level set. -/
noncomputable def levelSetNormal (φ : Vec3 → ℝ) (p : Vec3) : Vec3 :=
  (‖grad3 φ p‖⁻¹) • grad3 φ p

/-- Mean curvature `H_φ(p) = ½ ∇·N_φ(p)` of the level set `{φ = 0}`. -/
noncomputable def levelSetMeanCurv (φ : Vec3 → ℝ) (p : Vec3) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin 3,
    (fderiv ℝ (levelSetNormal φ) p (EuclideanSpace.single i (1 : ℝ))) i

/-- The unit circle `Γ = {(x, y, 0) : x² + y² = 1}` in `ℝ³`. -/
def boundaryCircle3D : Set Vec3 :=
  { p : Vec3 | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0 }

/-- **Higher-genus embedded CMC spherical-cap conjecture**: every compact connected embedded surface
    in `ℝ³` (modelled as a compact connected subset of a regular `C²` level set `{φ = 0}`, with
    boundary the unit circle `Γ ⊆ closure (Sset \ Γ)` and relatively open away from `Γ`) of nonzero
    constant mean curvature `H` is a spherical cap — contained in a sphere of radius `1/|H|` centred
    on the `z`-axis. -/
def Goal : Prop :=
  ∀ (φ : Vec3 → ℝ) (Sset : Set Vec3) (H : ℝ),
    ContDiff ℝ 2 φ →
    H ≠ 0 →
    IsCompact Sset →
    IsConnected Sset →
    (∀ p ∈ Sset, φ p = 0 ∧ grad3 φ p ≠ 0 ∧ levelSetMeanCurv φ p = H) →
    boundaryCircle3D ⊆ Sset →
    boundaryCircle3D ⊆ closure (Sset \ boundaryCircle3D) →
    (∀ p ∈ Sset \ boundaryCircle3D,
      ∃ ε > 0, ∀ q : Vec3, φ q = 0 → ‖q - p‖ < ε → q ∈ Sset) →
    ∃ z0 : ℝ, ∀ p ∈ Sset,
      p 0 ^ 2 + p 1 ^ 2 + (p 2 - z0) ^ 2 = (1 / |H|) ^ 2

end Boundless.Problems.Curated.EmbeddedCMCSphericalCap
