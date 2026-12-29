import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sets.Opens

/-!
# MATH-GE-DG-0002: Conway's thrackle conjecture

A thrackle is a drawing of a finite simple graph in the plane (vertices as distinct points,
edges as simple arcs not passing through other vertices) in which every pair of distinct
edges meets exactly once, either at a common endpoint or at a proper (transverse) crossing
in their open interiors. Conway's thrackle conjecture asserts that every thrackle on `n`
vertices has at most `n` edges.

Reference:
- J. H. Conway (1969); D. G. Simon, "Conway's thrackle conjecture: a new upper bound of 4/3 n",
  arXiv:2610.31589 (October 2026); arXiv:2612.01414 (December 2026).
-/

namespace Boundless.Curated.MATH_GE_DG_0002

/-- The planar Euclidean space `ℝ²`. -/
abbrev Plane := ℝ × ℝ

/-- The closed unit interval `[0, 1]` as a subtype of `ℝ`. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

/-- The open unit interval `(0, 1)` as a subset of `[0, 1]`. -/
def openInterior : Set UnitInterval :=
  { t | 0 < (t : ℝ) ∧ (t : ℝ) < 1 }

/-- Two subsets `A, B ⊆ ℝ²` cross properly (transversally) at `q ∈ ℝ²` if there is an open
neighborhood `U` of `q` and a homeomorphism `φ : U ≃ₜ ℝ²` sending `q` to `(0, 0)`,
`A ∩ U` onto the horizontal axis `{(x, 0)}`, and `B ∩ U` onto the vertical axis `{(0, y)}`.
This topological local-cross condition rules out tangential touching while admitting all
smooth, piecewise-linear, and general topological proper crossings. -/
def ProperlyCrosses (A B : Set Plane) (q : Plane) : Prop :=
  ∃ (U : TopologicalSpace.Opens Plane) (hq : q ∈ U) (φ : U ≃ₜ Plane),
    φ ⟨q, hq⟩ = (0, 0) ∧
    (∀ x : U, (x : Plane) ∈ A ↔ (φ x).2 = 0) ∧
    (∀ x : U, (x : Plane) ∈ B ↔ (φ x).1 = 0)

/-- The image (closed arc) of a curve `γ : [0, 1] → ℝ²`. -/
def arcImage (γ : UnitInterval → Plane) : Set Plane :=
  Set.range γ

/-- The open interior image `γ((0, 1))` of a curve `γ : [0, 1] → ℝ²`. -/
def arcInterior (γ : UnitInterval → Plane) : Set Plane :=
  γ '' openInterior

/-- A thrackle drawing of a finite simple graph `G` on `Fin n` in the plane `ℝ²`:
- `pos` places the `n` vertices at pairwise distinct points in `ℝ²`;
- each edge `e ∈ G.edgeSet` is drawn as a simple (continuous, injective) arc `arc e`
  joining the positions of its two endpoints without passing through any other vertex;
- any two distinct edges sharing a common endpoint `v` intersect only at `pos v`;
- any two vertex-disjoint edges intersect in a single point `q` lying in both open
  interiors, where the two arcs cross properly. -/
structure ThrackleDrawing {n : Nat} (G : SimpleGraph (Fin n)) where
  pos : Fin n → Plane
  pos_inj : Function.Injective pos
  arc : G.edgeSet → UnitInterval → Plane
  arc_cont : ∀ e, Continuous (arc e)
  arc_inj : ∀ e, Function.Injective (arc e)
  arc_endpoints :
    ∀ e : G.edgeSet,
      ∃ (u v : Fin n),
        e.val = s(u, v) ∧
        arc e ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = pos u ∧
        arc e ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = pos v
  arc_no_interior_vertex :
    ∀ (e : G.edgeSet) (w : Fin n), pos w ∉ arcInterior (arc e)
  adjacent_edges_meet_only_at_shared :
    ∀ (e1 e2 : G.edgeSet) (v : Fin n),
      e1 ≠ e2 →
      v ∈ e1.val →
      v ∈ e2.val →
      arcImage (arc e1) ∩ arcImage (arc e2) = {pos v}
  disjoint_edges_cross_once :
    ∀ (e1 e2 : G.edgeSet),
      (∀ v : Fin n, ¬(v ∈ e1.val ∧ v ∈ e2.val)) →
      ∃ q : Plane,
        arcImage (arc e1) ∩ arcImage (arc e2) = {q} ∧
        q ∈ arcInterior (arc e1) ∧
        q ∈ arcInterior (arc e2) ∧
        ProperlyCrosses (arcImage (arc e1)) (arcImage (arc e2)) q

/-- **MATH-GE-DG-0002 (Conway's thrackle conjecture)**:
Every finite simple graph on `n` vertices that admits a thrackle drawing in the plane
has at most `n` edges. -/
def OpenProblem : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Nonempty (ThrackleDrawing G) → G.edgeFinset.card ≤ n

end Boundless.Curated.MATH_GE_DG_0002
