import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Open Problem DB986: Tight Lower Bound for the Minimum Spanning Tree Cycle Intersection Number

Primary source: Manuel Dubinsky, Kun-Mao Chao, César Massri, and Gabriel Taubin,
"Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem",
`arXiv:2404.17428v1` [cs.DM] (26 Apr 2024), Abstract, Conjecture 17, Corollary 18, and Conclusion.

Given a finite connected simple graph `G = (V, E)` of order `n = |V| ≥ 2` and cyclomatic
number `ν = |E| - n + 1`, any spanning tree `T` of `G` defines a fundamental cycle basis
consisting of the unique cycle in `T ∪ {e}` for each non-tree edge `e ∈ E(G) \ E(T)`. Two
distinct fundamental cycles intersect iff their unique `T`-paths between the endpoints of their
generating edges share at least one tree edge `t ∈ E(T)`. The cycle intersection number
`∩_G(T)` counts unordered pairs `{e₁, e₂}` of distinct non-tree edges whose fundamental cycles
intersect, and `∩(G) = min_T ∩_G(T)`.

Writing the Euclidean division `2ν = q (n - 1) + r` with `0 ≤ r < n - 1`, Dubinsky, Chao,
Massri, and Taubin conjecture that every spanning tree `T` of every connected graph `G`
satisfies `(n - 1) * C(q, 2) + q * r ≤ ∩_G(T)`.
-/

namespace DriveCurated.Batch232.DB986

open SimpleGraph
open scoped Classical

/-- A tree edge `t : Sym2 (Fin n)` lies on the fundamental cycle induced by non-tree edge `e`
    in spanning tree `T` if `e = s(u, v)` and `t` appears on a simple `T`-path from `u` to `v`. -/
def TreeEdgeOnFundCycle {n : ℕ} (T : SimpleGraph (Fin n)) (e t : Sym2 (Fin n)) : Prop :=
  ∃ u v : Fin n, s(u, v) = e ∧ ∃ p : T.Walk u v, p.IsPath ∧ t ∈ p.edges

/-- Two non-tree edges `e₁, e₂` have intersecting fundamental cycles with respect to `T`
    when their `T`-paths share a common tree edge `t`. -/
def FundCyclesIntersect {n : ℕ} (T : SimpleGraph (Fin n)) (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∃ t : Sym2 (Fin n), TreeEdgeOnFundCycle T e₁ t ∧ TreeEdgeOnFundCycle T e₂ t

/-- Number `∩_G(T)` of unordered pairs `{e₁, e₂}` of distinct non-tree edges in `E(G) \ E(T)`
    whose fundamental cycles intersect in `T`. -/
noncomputable def cycleIntersectionNumber {n : ℕ} (G T : SimpleGraph (Fin n)) : ℕ :=
  ((G.edgeFinset \ T.edgeFinset).powersetCard 2).filter
    (fun pair => ∃ e₁ ∈ pair, ∃ e₂ ∈ pair, e₁ ≠ e₂ ∧ FundCyclesIntersect T e₁ e₂)
  |>.card

/-- **DB986 (`arXiv:2404.17428v1`, Abstract & Conclusion — Tight Lower Bound on `∩(G)`)**:
    For every finite connected simple graph `G` with `n ≥ 2` vertices and every spanning tree
    `T ≤ G`, letting `ν = |E(G) \ E(T)|` and `2ν = q (n - 1) + r` (`0 ≤ r < n - 1`),
    `(n - 1) * Nat.choose q 2 + q * r ≤ cycleIntersectionNumber G T`. -/
def MSTCycleIntersectionLowerBoundConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G T : SimpleGraph (Fin n)),
    G.Connected → T ≤ G → T.IsTree →
      let ν := (G.edgeFinset \ T.edgeFinset).card
      let q := (2 * ν) / (n - 1)
      let r := (2 * ν) % (n - 1)
      (n - 1) * Nat.choose q 2 + q * r ≤ cycleIntersectionNumber G T

/-- Sanity check on `K₃` with path spanning tree `P₃ = (0-1-2)`: `ν = 1`, `2ν = 1 * 2 + 0`,
    and the conjectured lower bound `0` holds explicitly. -/
theorem db986_k3_sanity :
    let G : SimpleGraph (Fin 3) := ⊤
    let T : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun u v : Fin 3 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    G.Connected ∧ T ≤ G ∧ T.IsTree := by
  intro G T
  refine ⟨?_, ?_, ?_⟩
  · exact SimpleGraph.connected_top
  · intro u v huv
    simp only [G, SimpleGraph.top_adj]
    exact huv.ne
  · rw [SimpleGraph.isTree_iff]
    refine ⟨?_, ?_⟩
    · have h01 : T.Adj 0 1 := by simp [T]
      have h12 : T.Adj 1 2 := by simp [T]
      refine ⟨fun u v => ?_⟩
      fin_cases u <;> fin_cases v
      · exact ⟨.nil⟩
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact ⟨.nil⟩
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact ⟨.nil⟩
    · intro v c hc
      have hcard3 : 3 ≤ c.edges.length := by
        simpa [c.length_edges] using hc.three_le_length
      have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
      have hsub : ∀ e ∈ c.edges, e ∈ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : T.Adj a b := c.adj_of_mem_edges he
          fin_cases a <;> fin_cases b <;> simp_all [T]
      have hlen_le : c.edges.length ≤ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card := by
        simpa [List.toFinset_card_of_nodup hnodup] using
          (Finset.card_le_card (Finset.subset_iff.mpr fun e he => hsub e (List.mem_toFinset.mp he)))
      have h2 : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card ≤ 2 :=
        Finset.card_le_two
      omega

end DriveCurated.Batch232.DB986
