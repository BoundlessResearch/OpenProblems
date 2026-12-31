/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B142fm-FM481): the sharp
Ore-type conjecture for Hamiltonian Berge cycles in [3]-graphs.

Question (Yupei Li, Linyuan Lu, Ruth Luo, "An Ore-type theorem for [3]-graphs", arXiv:2505.12035,
17 May 2025). Li, Lu and Luo prove an Ore-type theorem: there is a constant `d_0` such that, for
`n ≥ 6`, every `n`-vertex [3]-graph in which every non-adjacent pair `u, v` of the 2-shadow graph
has shadow-degree sum at least `n + d_0` contains a Hamiltonian Berge cycle. They conjecture the
sharp constant: "we conjecture that d_0=1 suffices."

What `Goal` states: the SHARP `d_0 = 1` conjecture, i.e. the degree-sum threshold `n + 1` already
forces a Hamiltonian Berge cycle (for `n ≥ 6`). This is the conjectured statement, strictly stronger
than the (larger, unspecified) constant `d_0` the paper actually proves.

Not resolved as of late 2026: later work (e.g. a fan-type theorem for Hamiltonian Berge cycles in
3-uniform hypergraphs, arXiv:2610.41577; a 2026 stability theorem under a minimum-degree condition)
cites this paper but does not settle `d_0 = 1`; co-degree results use a different condition.

Formalisation choices:
* A [3]-graph is a finite family of `E` hyperedges on `Fin n`, each of size 2 or 3
  (`ThreeHypergraph`).
* The 2-shadow adjacency `shadowAdj` holds for distinct `u, v` when some hyperedge contains both;
  `shadowDeg u` is the degree of `u` in the 2-shadow graph.
* A Hamiltonian Berge cycle is a cyclic ordering of the `n` vertices (`v : Equiv.Perm (Fin n)`)
  together with `n` distinct hyperedges (`e : Fin n → Fin E`, injective) such that `e i` contains
  both the `i`-th and the `(i+1)`-th vertex of the ordering.
* `Goal` is the `d_0 = 1` implication: non-adjacent shadow pairs with degree sum `≥ n + 1` force a
  Hamiltonian Berge cycle, for `n ≥ 6`.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Equiv.Defs

namespace Boundless.Problems.Curated.OreTypeBergeCycle

/-- A `[3]`-graph (hypergraph with edge sizes in `{2, 3}`) on `Fin n` vertices with `E` edges. -/
structure ThreeHypergraph (n E : ℕ) where
  edges : Fin E → Finset (Fin n)
  size_bound : ∀ e, 2 ≤ (edges e).card ∧ (edges e).card ≤ 3

/-- Two distinct vertices `u, v` are adjacent in the 2-shadow `sh(H)` if some edge of `H` contains
    both `u` and `v`. -/
def shadowAdj {n E : ℕ} (H : ThreeHypergraph n E) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ e : Fin E, u ∈ H.edges e ∧ v ∈ H.edges e

/-- Degree of vertex `u` in the 2-shadow graph `sh(H)`. -/
noncomputable def shadowDeg {n E : ℕ} (H : ThreeHypergraph n E) (u : Fin n) : ℕ :=
  letI := Classical.decPred (fun v : Fin n => shadowAdj H u v)
  (Finset.univ.filter (fun v : Fin n => shadowAdj H u v)).card

/-- A Hamiltonian Berge cycle in `H` on `Fin n`: a cyclic ordering `v : Fin n ≃ Fin n` and `n`
    distinct hyperedges `e : Fin n → Fin E` such that `e i` contains both `v i` and `v (i+1)`. -/
def HasHamiltonianBergeCycle {n E : ℕ} (_hn : 3 ≤ n) (H : ThreeHypergraph n E) : Prop :=
  ∃ (v : Equiv.Perm (Fin n)) (e : Fin n → Fin E),
    Function.Injective e ∧
    ∀ i : Fin n,
      let nxt : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      v i ∈ H.edges (e i) ∧ v nxt ∈ H.edges (e i)

/--
**Open Problem FM481** (Li, Lu, Luo, 2025, arXiv:2505.12035), the sharp `d_0 = 1` conjecture:
for every `n ≥ 6` and every `n`-vertex `[3]`-graph `H` such that every pair of non-adjacent
vertices `u, v` in the 2-shadow `sh(H)` satisfies `d_{sh(H)}(u) + d_{sh(H)}(v) ≥ n + 1`, the
hypergraph `H` contains a Hamiltonian Berge cycle (confirming `d_0 = 1` suffices).
-/
def Goal : Prop :=
  ∀ (n E : ℕ) (_hn : 6 ≤ n) (H : ThreeHypergraph n E),
    (∀ u v : Fin n, u ≠ v → ¬ shadowAdj H u v → n + 1 ≤ shadowDeg H u + shadowDeg H v) →
    HasHamiltonianBergeCycle (by omega) H

end Boundless.Problems.Curated.OreTypeBergeCycle
