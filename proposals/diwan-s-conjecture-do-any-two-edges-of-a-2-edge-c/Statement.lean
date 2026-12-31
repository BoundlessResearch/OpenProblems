/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B156fm-FM508): Diwan's
conjecture that any two edges of a 2-edge-connected planar cubic graph lie on a common cycle of
some 2-factor.

Source: A. A. Diwan, Chords of 2-factors in planar cubic bridgeless graphs (arXiv:2110.12584).
Diwan proves that for any two edges on a common facial cycle of a 2-edge-connected planar cubic
graph there is a 2-factor with both edges in the same cycle, and writes: "We conjecture that this
property holds for any two edges in the graph." He proves the conjecture for planar cubic
bipartite graphs.

What `Goal` states: for every finite simple graph `G` that is cubic, 2-edge-connected and planar,
and for any two edges `u₁v₁` and `u₂v₂` of `G`, there is a 2-factor `H` of `G` (a spanning subgraph
in which every vertex has degree 2, i.e. a disjoint union of cycles covering all vertices) that
contains both edges, with `u₁` and `u₂` in the same component of `H` (the same cycle).

Formalisation choices and caveat:
* Only simple graphs are covered. Diwan's setting allows parallel edges (his abstract excludes the
  triple edge `K₂³`), so `Goal` is the simple-graph case of the conjecture and is weaker than the
  multigraph statement.
* Cubic: every vertex has exactly three neighbours. 2-edge-connected: `G` is connected and stays
  connected after deleting any single edge.
* Planar: `G` has a plane straight-line drawing (by Fáry's theorem equivalent to planarity for
  simple graphs); the drawing definition is the one used in `PlanarUntanglingExponent`.
* The two edges may coincide; that case is the known fact that every edge of a bridgeless cubic
  graph lies in a 2-factor.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card

namespace Boundless.Problems.Curated.PlanarCubicTwoEdgesSameTwoFactorCycle

/-- `q` is a plane straight-line drawing of `G`: injective on vertices, no vertex lies on an edge
it is not an end of, and two different edges meet only in a common endpoint. -/
def IsPlane {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective q ∧
  (∀ a b w, G.Adj a b → w ≠ a → w ≠ b → q w ∉ segment ℝ (q a) (q b)) ∧
  (∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ z ∈ segment ℝ (q a) (q b) ∩ segment ℝ (q c) (q d),
      ∃ x, (x = a ∨ x = b) ∧ (x = c ∨ x = d) ∧ z = q x)

/-- `G` is planar: it has a plane straight-line drawing. -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∃ q, IsPlane G q

/-- Every vertex of `G` has exactly three neighbours. -/
def IsCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 3

/-- `G` is 2-edge-connected: connected, and connected after deleting any one edge. -/
def IsTwoEdgeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Connected

/-- `H` is a 2-factor of `G`: a spanning subgraph of `G` in which every vertex has degree 2. -/
def IsTwoFactor {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = 2

/-- Diwan's conjecture (simple-graph case): any two edges of a 2-edge-connected planar cubic
graph lie in the same cycle of some 2-factor. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → IsTwoEdgeConnected G → IsPlanar G →
    ∀ u₁ v₁ u₂ v₂ : Fin n, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      ∃ H : SimpleGraph (Fin n), IsTwoFactor G H ∧ H.Adj u₁ v₁ ∧ H.Adj u₂ v₂ ∧
        H.Reachable u₁ u₂

end Boundless.Problems.Curated.PlanarCubicTwoEdgesSameTwoFactorCycle
