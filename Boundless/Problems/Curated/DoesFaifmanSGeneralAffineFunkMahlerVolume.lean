/-
Boundless Curated MATH-GE-DG-0135: Faifman's conjectured general affine Funk-Mahler volume
inequality (ellipsoids are the volume maximizers).

Source: Dmitry Faifman, "A Funk perspective on billiards, projective geometry and Mahler volume"
(arXiv:2012.12159; J. Differential Geom. 127 (2024), no. 1). The paper introduces the Funk-Mahler
volume -- the (GL(n)-invariant) normalized Holmes-Thompson volume of outward Funk balls -- and
conjectures a general affine inequality identifying its maximizers. It proves the inequality for
unconditional convex bodies and conjectures it for all convex bodies with centroid at the origin.

Faifman's "Theorem D" (the affine inequality, proved for unconditional `K`, conjectured in general)
has the following polar-body reformulation, which is manifestly GL(n)-invariant: for every
`0 < rho < 1`,
  INTEGRAL over z in (rho . K) of vol(K^z)  <=  n * omega_n^2 * INTEGRAL_0^rho t^(n-1) (1-t^2)^(-(n+1)/2) dt,
with equality exactly for ellipsoids. Here `K^z = {y | <y, x - z> <= 1 for all x in K}` is the polar
body of `K` with respect to the interior point `z`, `vol` is Lebesgue volume, and `omega_n` is the
volume of the Euclidean unit ball. The left-hand functional is affine-invariant: a linear map `T`
scales `vol(K^z)` by `|det T|^{-1}` and the integration domain `rho . K` by `|det T|`, so the two
Jacobians cancel; the right-hand side is exactly the (constant) value attained by any ellipsoid. As
`rho -> 0` the inequality recovers the Blaschke-Santalo inequality and as `rho -> 1` the centro-affine
isoperimetric inequality.

`Goal` states this affine inequality for origin-symmetric convex bodies (centroid automatically at
the origin, the Funk-Mahler case where the infimum over centers is attained at `0`). This is the
genuine affine-invariant statement, NOT the earlier non-affine-invariant target `vol(K) * vol((1-t)
K^circ + t B_2)` (a fixed Euclidean ball breaks GL(n)-invariance).

Open in general (as of December 2026): proved only for unconditional bodies (Faifman 2012.12159); a
related minimization conjecture for Funk balls is studied in arXiv:2306.09268, again only for
unconditional domains.

Formalisation choices:
* Ambient space is `Fin n -> R` with the standard inner product `innerR`; `volume` is the pushforward
  Lebesgue (product) measure, so no free-field stand-in for "volume" is introduced.
* `polarBody K z` is the honest polar body with respect to `z`; `vol(K^z) = (volume (polarBody K z)).toReal`.
* The right-hand constant is the exact sharp constant from the paper (the ellipsoid value); it is
  NOT a guessed or improvement target.
* `K` is an origin-symmetric convex body: compact, convex, `0` in its interior, and symmetric.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

namespace Boundless.Problems.Curated.FunkMahlerAffineInequality

open scoped BigOperators Pointwise
open MeasureTheory

/-- Standard inner product on `Fin n → ℝ`. -/
def innerR {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

/-- Polar body of `K` with respect to the point `z`:
`K^z = {y | ⟪y, x - z⟫ ≤ 1 for all x ∈ K}`. -/
def polarBody {n : ℕ} (K : Set (Fin n → ℝ)) (z : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ K, innerR y (x - z) ≤ 1}

/-- Euclidean unit ball `{x | ⟪x, x⟫ ≤ 1}`. -/
def unitBall (n : ℕ) : Set (Fin n → ℝ) := {x | innerR x x ≤ 1}

/-- Volume `ω_n` of the Euclidean unit ball. -/
noncomputable def omegaN (n : ℕ) : ℝ := (volume (unitBall n)).toReal

/-- `K` is an origin-symmetric convex body: compact, convex, with `0` in its interior and symmetric
about the origin. -/
def IsSymConvexBody (n : ℕ) (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (0 : Fin n → ℝ) ∈ interior K ∧ ∀ x ∈ K, (-x) ∈ K

/-- Faifman's affine Funk-Mahler volume functional `∫_{ρ·K} vol(K^z) dz`. -/
noncomputable def funkMahlerIntegral {n : ℕ} (ρ : ℝ) (K : Set (Fin n → ℝ)) : ℝ :=
  ∫ z in (ρ • K), (volume (polarBody K z)).toReal

/-- The sharp right-hand constant `n · ω_n² · ∫₀^ρ t^{n-1} (1-t²)^{-(n+1)/2} dt`, the value attained
by any ellipsoid. -/
noncomputable def ellipsoidBound (n : ℕ) (ρ : ℝ) : ℝ :=
  (n : ℝ) * (omegaN n) ^ 2 *
    ∫ t in (0 : ℝ)..ρ, t ^ (n - 1) / (1 - t ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- Faifman's conjectured general affine Funk-Mahler inequality: for every dimension `n ≥ 2`, every
scale `0 < ρ < 1`, and every origin-symmetric convex body `K`, the affine Funk-Mahler volume is at
most the ellipsoid value (ellipsoids are the maximizers). -/
def Goal : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (K : Set (Fin n → ℝ)), IsSymConvexBody n K →
      funkMahlerIntegral ρ K ≤ ellipsoidBound n ρ

end Boundless.Problems.Curated.FunkMahlerAffineInequality
