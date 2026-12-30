/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1463): the maximal
packing of seven congruent regular spherical triangles, `θ*(7) = 90°`.

Source: Joel Hass and Roger Schlafly, "Maximal Polygonal Packings on the Sphere" (arXiv:2612.01131v1,
December 1, 2026), Section 5.5, Conjecture 5.12. Eight regular spherical triangles of edge-arc `π/2` tile the sphere
as the regular octahedron, so deleting one face packs 7 triangles at interior angle `θ = 90°` (edge-arc `a = π/2`, where
`cos a = cos θ / (1 - cos θ)` and `a < 2π/3`); the first part of Conjecture 5.12 asserts this is
optimal, i.e. no packing of 7 congruent regular spherical triangles exists for edge-arc
`a ∈ (π/2, 2π/3)`. The authors state "Neither part of Conjecture 5.12 is proved, and neither is a
Lean theorem"; the problem is open.

What `Goal` states: the first (extremal-value) part of Conjecture 5.12, namely the conjunction of
(i) 7 congruent regular spherical triangles of edge-arc `a = π/2` (`θ = 90°`) pack `S^2`, and
(ii) no such packing exists for any edge-arc `a ∈ (π/2, 2π/3)`. The second structural-uniqueness
clause of Conjecture 5.12 (up to motions in the incomplete hemisphere) is intentionally omitted.

Modelling choices and caveats:
* The Lean parameter `theta` encodes the edge-arc `a ∈ (0, 2π/3)` (related to Hass–Schlafly's
  interior angle `θ` by `cos a = cos θ / (1 - cos θ)`, with `θ = 90° ↔ a = π/2`), via the
  pairwise inner product `⟨v_i, v_j⟩ = cos a`
  of its three unit vertices; positive orientation fixes the interior unambiguously.
* The first conjunct is the ESTABLISHED octahedron-minus-face lower bound; it is bundled here with
  the genuinely open non-existence clause (ii) for `a ∈ (π/2, 2π/3)`, matching the extremal-value part of Conjecture 5.12.
* A packing is `N` triangles with pairwise-disjoint open spherical interiors; the interior uses the
  three bounding great circles via cross products.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Boundless.Problems.Curated.SevenSphericalTrianglesPacking

/-- 3D Euclidean vectors (points on the unit sphere `S^2`). -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Explicit 3D cross product. -/
noncomputable def cross3 (u v : Vec3) : Vec3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm fun i =>
    match i with
    | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
    | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
    | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Standard dot product in `ℝ^3`. -/
noncomputable def dot3 (u v : Vec3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- A positively oriented regular spherical triangle of edge-arc `θ`: three unit vertices with
pairwise inner product `cos θ` and positive orientation. -/
structure RegularSphericalTriangle (theta : ℝ) where
  v0 : Vec3
  v1 : Vec3
  v2 : Vec3
  h0 : dot3 v0 v0 = 1
  h1 : dot3 v1 v1 = 1
  h2 : dot3 v2 v2 = 1
  d01 : dot3 v0 v1 = Real.cos theta
  d12 : dot3 v1 v2 = Real.cos theta
  d20 : dot3 v2 v0 = Real.cos theta
  pos_orient : 0 < dot3 (cross3 v0 v1) v2

/-- Open spherical interior of a positively oriented regular spherical triangle. -/
def RegularSphericalTriangle.interior {theta : ℝ} (T : RegularSphericalTriangle theta) (x : Vec3) :
    Prop :=
  dot3 x x = 1 ∧
  0 < dot3 (cross3 T.v0 T.v1) x ∧
  0 < dot3 (cross3 T.v1 T.v2) x ∧
  0 < dot3 (cross3 T.v2 T.v0) x

/-- A packing of `N` congruent regular spherical triangles of edge-arc `a` (Lean parameter `theta`): pairwise-disjoint interiors. -/
def HasSphericalTrianglePacking (N : ℕ) (theta : ℝ) : Prop :=
  ∃ T : Fin N → RegularSphericalTriangle theta,
    ∀ i j : Fin N, i ≠ j → ∀ x : Vec3, ¬ ((T i).interior x ∧ (T j).interior x)

/-- Hass-Schlafly Conjecture 5.12: `θ*(7) = 90°`. -/
def Goal : Prop :=
  HasSphericalTrianglePacking 7 (Real.pi / 2) ∧
  ∀ theta : ℝ, Real.pi / 2 < theta → theta < 2 * Real.pi / 3 →
    ¬ HasSphericalTrianglePacking 7 theta

end Boundless.Problems.Curated.SevenSphericalTrianglesPacking
