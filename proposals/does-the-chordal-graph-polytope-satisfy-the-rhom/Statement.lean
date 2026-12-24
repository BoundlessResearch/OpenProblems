/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B152fm-CG500): does the chordal graph
polytope satisfy the rhombus criterion, that is, is every pair of its vertices either an edge of the
polytope or the sum of two other vertices?

Source: S. Linusson and P. Restadh, "Rhombus Criterion and the Chordal Graph Polytope",
arXiv:2305.05275 (2023), Conjecture 3.4 ("The chordal graph polytope, CGP_n, fulfills the rhombus
criterion"; abstract: "We conjecture it to hold for all pairs of vertices"). Lemma 1.1 of the paper
shows that two vertices with witnesses are never an edge, so the conjecture is equivalent to
"conv(alpha, beta) is an edge iff alpha and beta have no witnesses". The authors verified it by
computer for n <= 6 (their Section 5) and prove that asymptotically almost all pairs satisfy it.

What `Goal` states: for every `n` and every two distinct chordal graphs `G`, `H` on `Fin n`, with
characteristic imsets `c_G`, `c_H`, either `conv(c_G, c_H)` is an edge (a one-dimensional exposed
face) of the chordal graph polytope `CGP_n = conv {c_K : K chordal}`, or there are chordal graphs
`G'`, `H'` whose imsets differ from `c_G` and `c_H` with `c_G + c_H = c_{G'} + c_{H'}`.

Modelling choices:
* The vertex of a chordal graph is its characteristic imset: `c_G(S) = 1` if `|S| >= 2` and the induced
  graph `G|S` is complete, else `0` (coordinates with `|S| <= 1` are the constant `0` and play no role),
  living in `Finset (Fin n) -> R`. This is NOT the edge-indicator vector.
* Chordality is the standard definition: every cycle of length at least `4` has a chord (Mathlib's
  `Walk.IsChord`); it is not a free field.
* An edge is an exposed face: the segment is the set of maximizers over the polytope of a continuous
  linear functional (Mathlib `IsExposed`). Faces of polytopes are exactly the exposed ones. The edge
  property is geometric and is independent of the witness condition, so the statement is not a
  tautology.
* Numerical sanity check (scratch LP script, not part of this file): for `n = 3, 4` all pairs and for
  `n = 5` all pairs without witnesses plus a sample of those with witnesses agree with the criterion
  (n = 4: 61 chordal graphs, 1830 pairs, 679 edges, 0 mismatches).
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

namespace Boundless.Problems.Curated.ChordalGraphPolytopeRhombus

/-- A graph is chordal if every cycle of length at least `4` has a chord. -/
def IsChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (v : Fin n) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length → ∃ e : Sym2 (Fin n), c.IsChord e

/-- The characteristic imset of a graph: the indicator of the vertex subsets `S` with `|S| ≥ 2` that
induce a complete subgraph. -/
noncomputable def imset {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) → ℝ := fun S =>
  open Classical in
  if 2 ≤ S.card ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b then 1 else 0

/-- The chordal graph polytope: the convex hull of the characteristic imsets of chordal graphs. -/
def chordalPolytope (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  convexHull ℝ {v | ∃ G : SimpleGraph (Fin n), IsChordal G ∧ v = imset G}

/-- `conv(α, β)` is an edge of the polytope `P`: it is an exposed face of `P`. -/
def IsEdge {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (α β : E) : Prop :=
  IsExposed ℝ P (convexHull ℝ {α, β})

/-- `α` and `β` have witnesses of the rhombus criterion: `α + β = α' + β'` for two vertices `α'`, `β'`
of the polytope different from `α` and `β`. -/
def HasWitnesses {n : ℕ} (α β : Finset (Fin n) → ℝ) : Prop :=
  ∃ G' H' : SimpleGraph (Fin n), IsChordal G' ∧ IsChordal H' ∧
    imset G' ≠ α ∧ imset G' ≠ β ∧ imset H' ≠ α ∧ imset H' ≠ β ∧
    α + β = imset G' + imset H'

/-- Linusson–Restadh Conjecture 3.4: the chordal graph polytope fulfills the rhombus criterion, that is,
every pair of distinct vertices is an edge of the polytope or has witnesses. -/
def Goal : Prop :=
  ∀ n : ℕ, ∀ G H : SimpleGraph (Fin n), IsChordal G → IsChordal H → G ≠ H →
    IsEdge (chordalPolytope n) (imset G) (imset H) ∨ HasWitnesses (imset G) (imset H)

end Boundless.Problems.Curated.ChordalGraphPolytopeRhombus
