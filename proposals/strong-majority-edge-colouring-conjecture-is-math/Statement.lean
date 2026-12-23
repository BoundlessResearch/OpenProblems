/-
Boundless Curated CS-F-GRPH-0607 (Drive B141fm-FM479): the strong majority edge-colouring
conjecture, `Maj'(G) ≤ 4`.

Source: R. Kalinowski, S. Kamyczura, M. Pilśniak and M. Woźniak, "Strong majority colorings of
graphs" (arXiv:2605.23828, 2026). A strong majority edge-colouring of a graph `G` is a colouring of
`E(G)` such that for every edge `e` and every colour `α`, at most half of the edges adjacent to `e`
have colour `α`. Such a colouring exists exactly for admissible graphs (no edge is adjacent to fewer
than two edges, i.e. no pendant path of length two). The strong majority index `Maj'(G)` is the
least number of colours in such a colouring. The authors show `Maj'(G)` is bounded by a universal
constant over all admissible graphs and conjecture: "We conjecture that this constant is as small
as 4 and confirm this conjecture for numerous graph classes."

What `Goal` states: every finite admissible simple graph `G` admits a strong majority edge-colouring
with at most `4` colours, i.e. `Maj'(G) ≤ 4`.

Formalisation choices.
* Finite simple graphs on `Fin n`, edges as `Sym2 (Fin n)` ranging over `G.edgeFinset`; two distinct
  edges are adjacent (`edgesAdjacent`) when they share an endpoint.
* Admissibility: every edge of `G` is adjacent to at least two other edges.
* The strong-majority condition `2 · #{adjacent edges of colour α} ≤ #{adjacent edges}` is the "at
  most half" requirement without division; it must hold for every edge and every colour.
* The colour palette is `Fin 4` (`k = 4`), matching the conjectured bound.
* `Goal` asserts the bound for all admissible graphs, which includes the graph classes already
  verified in the source (a harmless weaker-included part); the open content is the general case.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.StrongMajorityEdgeIndex

open Classical

/-- Two distinct edges of a simple graph on `Fin n` are adjacent when they share an endpoint. -/
def edgesAdjacent {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  e₁ ≠ e₂ ∧ ∃ v : Fin n, v ∈ e₁ ∧ v ∈ e₂

/-- The edges of `G` adjacent to a given edge `e`. -/
noncomputable def adjacentEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e' => edgesAdjacent e e')

/-- `G` is admissible for strong majority edge-colouring: every edge is adjacent to at least two
other edges. -/
def IsAdmissible {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ e ∈ G.edgeFinset, 2 ≤ (adjacentEdges G e).card

/-- `c` is a strong majority edge-colouring of `G`: for every edge `e` and colour `α`, at most half
of the edges adjacent to `e` receive colour `α`. -/
def IsStrongMajorityEdgeColouring {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ e ∈ G.edgeFinset, ∀ α : Fin k,
    2 * ((adjacentEdges G e).filter (fun e' => c e' = α)).card ≤ (adjacentEdges G e).card

/-- Strong majority edge-colouring conjecture (Kalinowski–Kamyczura–Pilśniak–Woźniak,
arXiv:2605.23828): every finite admissible simple graph has strong majority index at most `4`. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsAdmissible G →
    ∃ c : Sym2 (Fin n) → Fin 4, IsStrongMajorityEdgeColouring G c

end Boundless.Problems.Curated.StrongMajorityEdgeIndex
