/-!
# Open Problem CS-F-GRPH-0042: Wegner's Conjecture for Planar Graphs of Maximum Degree Four

## Problem Statement
A square (distance-2) colouring of a finite simple graph `G` assigns colours to vertices
so that any two distinct vertices at graph distance `1` or `2` (i.e., adjacent or sharing
a common neighbour) receive different colours. Wegner (1977) conjectured that every planar
graph of maximum degree at most `4` has a distance-2 colouring with `9` colours
(`χ₂(G) ≤ 9`).

Using Wagner's theorem (1937), a finite simple graph is planar iff it has neither `K₅` nor
`K₃,₃` as a graph minor. Does every finite planar simple graph of maximum degree at most
`4` have a distance-2 colouring using `9` colours?

## References
- Gerd Wegner,
  *Graphs with given diameter and a coloring problem*,
  Technical Report, University of Dortmund (1977).
- Klaus Wagner,
  *Über eine Eigenschaft der ebenen Komplexe*,
  Mathematische Annalen 114 (1937), 570-590.
- Liu, Xu, and Zhang,
  *Between proper and square colorings of planar graphs with maximum degree at most four*,
  arXiv:2604.01126 (2026).
-/

namespace Boundless.Curated.CS_F_GRPH_0042

/-! ### Finite Simple Graphs, Graph Minors, and Planarity (Wagner) -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph : Type where
  n : Nat
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Reachability between `u` and `v` in `G` using only vertices in subset `S`. -/
inductive ReachableIn (G : FinGraph) (S : Fin G.n → Bool) : Fin G.n → Fin G.n → Prop where
  | refl {u : Fin G.n} : S u = true → ReachableIn G S u u
  | step {u v w : Fin G.n} :
      ReachableIn G S u v → G.adj v w = true → S w = true → ReachableIn G S u w

/-- Graph `H` is a minor of `G` iff there exist pairwise disjoint, non-empty, connected
branch sets `B : Fin H.n → (Fin G.n → Bool)` in `G` with an edge between `B a` and `B b`
whenever `H.adj a b = true`. -/
def hasMinor (G H : FinGraph) : Prop :=
  ∃ B : Fin H.n → (Fin G.n → Bool),
    (∀ a : Fin H.n, ∃ u : Fin G.n, B a u = true) ∧
    (∀ a b : Fin H.n, a ≠ b → ∀ u : Fin G.n, B a u = true → B b u = false) ∧
    (∀ a : Fin H.n, ∀ u v : Fin G.n,
      B a u = true → B a v = true → ReachableIn G (B a) u v) ∧
    (∀ a b : Fin H.n, H.adj a b = true →
      ∃ u v : Fin G.n, B a u = true ∧ B b v = true ∧ G.adj u v = true)

/-- The complete graph `K₅`. -/
def K5 : FinGraph where
  n := 5
  adj u v := u != v
  symm := by decide
  loopless := by decide

/-- The complete bipartite graph `K₃,₃` on `{0, 1, 2} ⊔ {3, 4, 5}`. -/
def K33 : FinGraph where
  n := 6
  adj u v := (u.val < 3 && 3 ≤ v.val) || (3 ≤ u.val && v.val < 3)
  symm := by decide
  loopless := by decide

/-- Planarity via Wagner's theorem: `G` is planar iff it has neither `K₅` nor `K₃,₃` as a
graph minor. -/
def isPlanar (G : FinGraph) : Prop :=
  ¬ hasMinor G K5 ∧ ¬ hasMinor G K33

/-! ### Maximum Degree and Distance-2 (Square) Colouring -/

/-- Every vertex of `G` has degree at most `4`. -/
def maxDegLe4 (G : FinGraph) : Prop :=
  ∀ u : Fin G.n, (List.finRange G.n).countP (fun v => G.adj u v) ≤ 4

/-- `c : Fin G.n → Fin k` is a proper distance-2 (square) `k`-colouring of `G`:
any two distinct vertices at distance `1` (adjacent) or distance `2` (sharing a common
neighbour) receive distinct colours. -/
def isDistance2Coloring (G : FinGraph) (k : Nat) (c : Fin G.n → Fin k) : Prop :=
  (∀ u v : Fin G.n, G.adj u v = true → c u ≠ c v) ∧
  (∀ u v w : Fin G.n, G.adj u w = true → G.adj w v = true → u ≠ v → c u ≠ c v)

/-! ### Open Problem Statement -/

/-- **Wegner's Conjecture for Planar Graphs of Maximum Degree Four**:
Every finite planar simple graph `G` with maximum degree at most `4` has a proper
distance-2 (square) colouring using `9` colours (`χ₂(G) ≤ 9`). -/
def OpenProblem : Prop :=
  ∀ G : FinGraph, isPlanar G → maxDegLe4 G →
    ∃ c : Fin G.n → Fin 9, isDistance2Coloring G 9 c

end Boundless.Curated.CS_F_GRPH_0042
