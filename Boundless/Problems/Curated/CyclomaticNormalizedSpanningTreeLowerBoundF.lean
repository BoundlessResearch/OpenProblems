import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Robson's Cyclomatic-Normalized Spanning Tree Base Conjecture

Formalization of Conjecture 1 of Robson (*Generating spanning trees to improve exponential
algorithm bounds*, `arXiv:0902.2166`, 2009, Section 2): for every connected graph `G` on `n ≥ 1`
vertices of maximum degree at most `d > 3`, with cyclomatic number `μ(G) = |E| - n + 1`, the
spanning tree count `τ(G)` satisfies `τ(G)^d ≥ (d + 1)^(2 * (|E| - n + 1))` (equivalently
`τ(G)^(1 / μ(G)) ≥ (d + 1)^(2 / d)` whenever `μ(G) > 0`).

Note on re-formalization: the original batch submission inverted the inequality into an upper
bound `τ(G)^(d + 1) ≤ ((d + 1)^(d - 1))^n`, which is refuted by `K_{4,4}` (`4096^5 > 625^6`),
whereas Robson's cyclomatic-number lower bound holds on `K_{4,4}` (`4^24 > 5^18`).
-/

namespace DriveCurated.Batch204.TC1075

open Classical

/-- Degree of vertex `v` in a simple graph `G` on `Fin n`. -/
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

/-- Connectivity predicate for a simple graph on `Fin n`. -/
def IsGraphConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  Nonempty (Fin n) ∧ ∀ u v : Fin n, Relation.ReflTransGen G.Adj u v

/-- Canonical oriented representation `(u, v)` with `u < v` for each undirected edge of `G`. -/
noncomputable def unorderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)

/-- `T` is the edge set of a spanning tree of `G` if `T ⊆ E(G)`, `|T| + 1 = n`, and `T` spans
`Fin n` as a connected subgraph. -/
def IsSpanningTreeEdges {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n × Fin n)) : Prop :=
  T ⊆ unorderedEdges G ∧ T.card + 1 = n ∧ Nonempty (Fin n) ∧
    ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v

/-- Number of spanning trees `τ(G)` of a simple graph `G` on `Fin n`. -/
noncomputable def spanningTreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((unorderedEdges G).powerset.filter (IsSpanningTreeEdges G)).card

/-- Robson (2009) Section 2 Conjecture 1: for all `d > 3` and every connected graph `G` on
`n ≥ 1` vertices of maximum degree at most `d`, `(d + 1)^(2 * (|E| + 1 - n)) ≤ τ(G)^d`. -/
def RobsonSpanningTreeBaseConjecture : Prop :=
  ∀ (d n : ℕ) (G : SimpleGraph (Fin n)),
    3 < d → 1 ≤ n → IsGraphConnected G → (∀ v : Fin n, vertexDegree G v ≤ d) →
      (d + 1) ^ (2 * ((unorderedEdges G).card + 1 - n)) ≤ (spanningTreeCount G) ^ d

theorem robson_bound_tree {d n : ℕ} (G : SimpleGraph (Fin n))
    (hTree : IsSpanningTreeEdges G (unorderedEdges G)) :
    (d + 1) ^ (2 * ((unorderedEdges G).card + 1 - n)) ≤ (spanningTreeCount G) ^ d := by
  have hZero : (unorderedEdges G).card + 1 - n = 0 := by
    have hcard := hTree.2.1
    omega
  rw [hZero, Nat.mul_zero, Nat.pow_zero]
  have hMem :
      unorderedEdges G ∈ (unorderedEdges G).powerset.filter (IsSpanningTreeEdges G) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.rfl, hTree⟩
  have hPos : 0 < spanningTreeCount G := by
    rw [spanningTreeCount, Finset.card_pos]
    exact ⟨unorderedEdges G, hMem⟩
  exact Nat.one_le_pow d (spanningTreeCount G) hPos

theorem unorderedEdges_bot (n : ℕ) :
    unorderedEdges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext p
  simp [unorderedEdges]

theorem spanningTreeCount_one (G : SimpleGraph (Fin 1)) : spanningTreeCount G = 1 := by
  have hE : unorderedEdges G = ∅ := by
    rw [unorderedEdges, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hEq : p.1 = p.2 := Fin.ext (by omega)
    have hlt : p.1.val < p.2.val := hp.1
    rw [hEq] at hlt
    exact Nat.lt_irrefl p.2.val hlt
  have hEmptyTree : IsSpanningTreeEdges G (∅ : Finset (Fin 1 × Fin 1)) := by
    refine ⟨Finset.empty_subset _, by rw [Finset.card_empty], ⟨0⟩, ?_⟩
    intro u v
    have huv : u = v := Fin.ext (by omega)
    rw [huv]
  rw [spanningTreeCount, hE, Finset.powerset_empty]
  have hEq :
      (({∅} : Finset (Finset (Fin 1 × Fin 1))).filter (IsSpanningTreeEdges G)) =
        ({∅} : Finset (Finset (Fin 1 × Fin 1))) := by
    ext T
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩
      rfl
    · rintro rfl
      exact ⟨rfl, hEmptyTree⟩
  rw [hEq, Finset.card_singleton]

end DriveCurated.Batch204.TC1075
