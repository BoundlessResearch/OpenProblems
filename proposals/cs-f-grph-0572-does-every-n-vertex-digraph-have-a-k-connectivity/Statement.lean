/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B123db-TC753): does every
`n`-vertex digraph have a `k`-connectivity preserver with `O(kn)` edges (Hoppenworth–Saranurak–Wang
Conjecture 7.1)?

Source (Gary Hoppenworth, Thatchaphol Saranurak and Benyu Wang, "Near-Optimal Fault-Tolerant Strong
Connectivity Preservers", FOCS 2025, arXiv:2510.02562, Conjecture 7.1): "For every positive integer
k, every n-vertex directed graph admits a k-connectivity preserver with O(kn) edges." Two vertices
are `i`-connected when there are `i` edge-disjoint paths in each direction between them; a
`k`-connectivity preserver of `G` is a subgraph `H` such that for all `i ≤ k` the `i`-connected
components of `G` and `H` agree. The paper proves `O(n√(nk))` and `O(k 4^k n log n)` upper bounds;
`Ω(kn)` is a lower bound.

What `Goal` states (the conjecture): there is a constant `C` such that for all `n, k ≥ 1`, every
loopless digraph `G` on `n` vertices has a spanning subgraph `H` with at most `C k n` arcs such that
for every pair `s, t` and every `i ≤ k`, `s` and `t` are `i`-connected in `H` iff they are in `G`.

Modelling choices and caveats:
* Simple loopless digraphs only (adjacency matrix, no parallel arcs). The multigraph version is
  stronger and is not covered.
* `i`-connectivity of `s, t` is witnessed by `i` pairwise arc-disjoint trails from `s` to `t` and
  `i` from `t` to `s` (by Menger, equivalent to `min(λ(s,t), λ(t,s)) ≥ i`). Agreement of the
  `i`-connected components for all `i ≤ k` is the same as agreement of this relation on all pairs.
* `C` is universal (independent of `n` and `k`).
-/
import Mathlib.Data.List.Nodup

namespace Boundless.Problems.Curated.DirectedKConnectivityPreserverLinear

/-- Digraphs on `n` vertices as adjacency matrices. -/
abbrev Digraph (n : Nat) := Fin n → Fin n → Bool

/-- No loops. -/
def IsLoopless {n : Nat} (G : Digraph n) : Prop := ∀ v : Fin n, G v v = false

/-- `H` is a spanning subgraph of `G`. -/
def IsSubDigraph {n : Nat} (H G : Digraph n) : Prop :=
  ∀ u v : Fin n, H u v = true → G u v = true

/-- Number of arcs. -/
def arcCount {n : Nat} (G : Digraph n) : Nat :=
  ((List.finRange n).flatMap fun u => (List.finRange n).filter fun v => G u v).length

/-- Arcs traversed by a vertex sequence. -/
def walkArcs {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: walkArcs (v :: rest)

/-- `p` is a trail (no repeated arc) from `s` to `t` in `G`. -/
def IsTrail {n : Nat} (G : Digraph n) (s t : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ (walkArcs p).Nodup ∧
  ∀ e ∈ walkArcs p, G e.1 e.2 = true

/-- `i` pairwise arc-disjoint trails from `s` to `t`. -/
def HasDisjointTrails {n : Nat} (G : Digraph n) (s t : Fin n) (i : Nat) : Prop :=
  ∃ paths : Fin i → List (Fin n),
    (∀ j : Fin i, IsTrail G s t (paths j)) ∧
    (∀ j l : Fin i, j ≠ l → ∀ e, e ∈ walkArcs (paths j) → e ∉ walkArcs (paths l))

/-- `s` and `t` are `i`-connected: `i` arc-disjoint trails in each direction. -/
def IConnected {n : Nat} (G : Digraph n) (s t : Fin n) (i : Nat) : Prop :=
  HasDisjointTrails G s t i ∧ HasDisjointTrails G t s i

/-- `H` is a `k`-connectivity preserver of `G`. -/
def IsKConnectivityPreserver {n : Nat} (G H : Digraph n) (k : Nat) : Prop :=
  IsSubDigraph H G ∧ ∀ s t : Fin n, ∀ i : Nat, i ≤ k → (IConnected H s t i ↔ IConnected G s t i)

/-- Conjecture 7.1: `O(kn)`-arc `k`-connectivity preservers exist. -/
def Goal : Prop :=
  ∃ C : Nat, ∀ n k : Nat, 1 ≤ n → 1 ≤ k →
    ∀ G : Digraph n, IsLoopless G →
      ∃ H : Digraph n, IsKConnectivityPreserver G H k ∧ arcCount H ≤ C * k * n

end Boundless.Problems.Curated.DirectedKConnectivityPreserverLinear
