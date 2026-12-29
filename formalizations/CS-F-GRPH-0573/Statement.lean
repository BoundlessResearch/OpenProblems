import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# CS-F-GRPH-0573: The Itai–Rodeh Edge-Independent Tree Conjecture (k ≥ 5)

Two spanning trees `T₁, T₂` of a finite multigraph `G` are edge-independent with root `r`
if for every vertex `v ∈ V(G)`, the unique path in `T₁` between `r` and `v` is edge-disjoint
from the unique path in `T₂` between `r` and `v`. The Itai–Rodeh Edge-Independent Tree
Conjecture asks whether, for every `k ≥ 5`, every `k`-edge-connected finite multigraph `G`
and every root `r ∈ V(G)`, there exist `k` pairwise edge-independent spanning trees of `G`
rooted at `r`. (Cases `k ≤ 4` are known: `k = 2` by Itai–Rodeh 1988, `k = 3` by
Gopalan–Ramasubramanian / Schlipf–Schmidt 2016, `k = 4` by Hoyer–Thomas 2018.)

References:
- A. Itai and M. Rodeh, "The multi-tree approach to reliability in distributed networks",
  FOCS 1984; Information and Computation 79(1):43–59, 1988.
- A. Hoyer and R. Thomas, "Four edge-independent spanning trees",
  SIAM J. Discrete Math. 32(3):1995–2016, 2018 (arXiv:1705.01199).
-/

namespace Boundless.Curated.CS_F_GRPH_0573

/-- A finite undirected multigraph with vertex set `Fin n` and edge set `Fin m`, where each
edge `e : Fin m` connects endpoints `u e` and `v e`. -/
structure Multigraph (n m : Nat) where
  u : Fin m → Fin n
  v : Fin m → Fin n

/-- The cut of edges with one endpoint in `S` and the other outside `S`. -/
def cutEdges {n m : Nat} (G : Multigraph n m) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => (G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.v e ∈ S ∧ G.u e ∉ S))

/-- `G` is `k`-edge-connected: every nonempty proper vertex subset `S` has cut size at least `k`. -/
def IsKEdgeConnected {n m : Nat} (G : Multigraph n m) (k : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → k ≤ (cutEdges G S).card

/-- `IsEdgeWalk G p a b` asserts that the edge list `p` forms a valid undirected walk in `G`
from vertex `a` to vertex `b`. -/
def IsEdgeWalk {n m : Nat} (G : Multigraph n m) : List (Fin m) → Fin n → Fin n → Prop
  | [], a, b => a = b
  | e :: es, a, b =>
      (G.u e = a ∧ IsEdgeWalk G es (G.v e) b) ∨
      (G.v e = a ∧ IsEdgeWalk G es (G.u e) b)

/-- `IsTreePath G T r v p` asserts that `p` is an edge-simple (`Nodup`) walk from `r` to `v`
using only edges in `T`. When `T` is a spanning tree, this characterizes the unique path
between `r` and `v` in `T`. -/
def IsTreePath {n m : Nat} (G : Multigraph n m) (T : Finset (Fin m))
    (r v : Fin n) (p : List (Fin m)) : Prop :=
  p.Nodup ∧ (∀ e ∈ p, e ∈ T) ∧ IsEdgeWalk G p r v

/-- `T : Finset (Fin m)` is a spanning tree of `G` (on `n ≥ 1` vertices): `T` has `n - 1`
edges (`T.card + 1 = n`) and connects `r` to every vertex `v : Fin n`. -/
def IsSpanningTree {n m : Nat} (G : Multigraph n m) (r : Fin n) (T : Finset (Fin m)) : Prop :=
  T.card + 1 = n ∧ ∀ v : Fin n, ∃ p : List (Fin m), IsTreePath G T r v p

/-- **CS-F-GRPH-0573 (Itai–Rodeh Edge-Independent Tree Conjecture for `k ≥ 5`)**: For every
`k ≥ 5`, every `k`-edge-connected finite multigraph `G` on `n ≥ 1` vertices, and every root
`r : Fin n`, do there exist `k` spanning trees of `G` such that for any two distinct trees
and any vertex `v`, their root-to-`v` paths are edge-disjoint? -/
def OpenProblem : Prop :=
  ∀ (k : Nat), 5 ≤ k →
    ∀ (n m : Nat), 1 ≤ n →
      ∀ (G : Multigraph n m), IsKEdgeConnected G k →
        ∀ (r : Fin n),
          ∃ trees : Fin k → Finset (Fin m),
            (∀ i : Fin k, IsSpanningTree G r (trees i)) ∧
            (∀ i j : Fin k, i ≠ j →
              ∀ v : Fin n, ∀ p1 p2 : List (Fin m),
                IsTreePath G (trees i) r v p1 →
                IsTreePath G (trees j) r v p2 →
                ∀ e ∈ p1, e ∉ p2)

end Boundless.Curated.CS_F_GRPH_0573
