/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1469): connectivity-
keeping subtrees in `k`-connected bipartite graphs for `k ≥ 4`, Conjecture 1.6.

Source: Luo, Tian and Wu, Conjecture 1.6, as restated in Chu, Fujita, Park and Ryu
(arXiv:2511.06622, v2, October 2026): every `k`-connected bipartite graph `G` with
`δ(G) ≥ k + max(|X|, |Y|)` contains a subgraph `T'` isomorphic to any prescribed tree `T` with
bipartition `(X, Y)` such that `G − V(T')` remains `k`-connected. This is the bipartite analogue of
Mader's connectivity-keeping-tree conjecture. Hong, Wu and Liu proved the cases `k ≤ 3`; the source
states "The conjecture remains open for `k ≥ 4`" (the cited paper only handles the triangle-free case
with the weaker bound `2k + 3m − 4`). No 2026 proof for `k ≥ 4` is known.

What `Goal` states: for every `k ≥ 4` and every tree `T` on `m ≥ 1` vertices with a proper
bipartition, every `k`-connected bipartite graph `G` with `δ(G) ≥ k + max(|X|,|Y|)` admits an
injective adjacency-preserving copy of `T` whose deletion leaves `G` `k`-connected.

Modelling choices and caveats:
* A subtree copy is an injective adjacency-preserving map `Fin m → Fin n` (standard subgraph
  containment); `G − V(T')` is the induced subgraph on the complement of the image.
* `k`-connectivity: `|V| ≥ k+1` and removing any `< k` vertices leaves a connected induced graph.
* `4 ≤ k` isolates the open regime (`k ≤ 3` proved); `1 ≤ m` keeps `T` nonempty.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.BipartiteConnectivityKeepingTree

/-- `G` on `V` is `k`-vertex-connected: `|V| ≥ k+1` and removing `< k` vertices leaves it connected. -/
def IsKConnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧
  ∀ S : Finset V, S.card < k → (G.induce {v : V | v ∉ S}).Connected

/-- `T` on `Fin m` is a tree: connected with `m − 1` edges. -/
def IsTree {m : ℕ} (T : SimpleGraph (Fin m)) : Prop :=
  1 ≤ m ∧ T.Connected ∧
  (letI := Classical.decRel T.Adj
   (Finset.univ.filter fun p : Fin m × Fin m => p.1.val < p.2.val ∧ T.Adj p.1 p.2).card = m - 1)

/-- Proper bipartition of `H` given by a 2-colouring. -/
def IsProperBipartition {m : ℕ} (H : SimpleGraph (Fin m)) (c : Fin m → Bool) : Prop :=
  ∀ u v : Fin m, H.Adj u v → c u ≠ c v

/-- Larger part size `max(|X|, |Y|)` of a 2-colouring. -/
def maxPartSize {m : ℕ} (c : Fin m → Bool) : ℕ :=
  max (Finset.univ.filter fun v : Fin m => c v = false).card
      (Finset.univ.filter fun v : Fin m => c v = true).card

/-- Minimum degree of `G` is at least `d`. -/
def MinDegAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  letI := Classical.decRel G.Adj
  ∀ v : Fin n, d ≤ (Finset.univ.filter fun u : Fin n => G.Adj v u).card

/-- Luo-Tian-Wu Conjecture 1.6 for `k ≥ 4`. -/
def Goal : Prop :=
  ∀ (k m : ℕ), 4 ≤ k → 1 ≤ m →
    ∀ (T : SimpleGraph (Fin m)) (cT : Fin m → Bool),
      IsTree T → IsProperBipartition T cT →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∃ cG : Fin n → Bool, IsProperBipartition G cG) →
        IsKConnected G k →
        MinDegAtLeast G (k + maxPartSize cT) →
          ∃ f : Fin m → Fin n,
            Function.Injective f ∧
            (∀ u v : Fin m, T.Adj u v → G.Adj (f u) (f v)) ∧
            IsKConnected (G.induce {v : Fin n | v ∉ Finset.image f Finset.univ}) k

end Boundless.Problems.Curated.BipartiteConnectivityKeepingTree
