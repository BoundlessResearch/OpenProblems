import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Open Problem TC1185: Zero-Sum Cycles in Abelian-Group-Weighted Graphs of Minimum Degree k + 1

Primary source: Ajit A. Diwan,
"Cycles of weight divisible by k",
`arXiv:2407.01198v1` [math.CO] (1 Jul 2024), Abstract, Section 1, and Section 4 (Question 2).
Also cited as still open in Varun Sivashankar, "Zero-Sum Cycles in Regular Digraphs",
`arXiv:2608.14515v1` [math.CO] (14 Aug 2026), Section 1.

Let `Γ` be a finite abelian group of order `k ≥ 2`, and let `G` be a finite simple undirected
graph equipped with vertex weights `wᵥ : V(G) → Γ` and edge weights `wₑ : E(G) → Γ`.
The weight of a simple cycle `C` in `G` is the group sum of the weights of all vertices and
edges belonging to `C`. Diwan proved that minimum degree `δ(G) ≥ 2k - 1` guarantees a cycle
of weight `0 ∈ Γ`, constructed weighted graphs with `δ(G) = k` containing no zero-sum cycle,
and conjectured that minimum degree `δ(G) ≥ k + 1` always suffices.
-/

namespace DriveCurated.Batch232.TC1185

open SimpleGraph
open scoped Classical

/-- Group weight of a closed walk `c : G.Walk v v` summing vertex weights over `c.support.tail`
    (which visits each cycle vertex once when `c.IsCycle`) and edge weights over `c.edges`. -/
def cycleWeight {n : ℕ} {G : SimpleGraph (Fin n)} {Γ : Type} [AddCommGroup Γ]
    (wv : Fin n → Γ) (we : Sym2 (Fin n) → Γ) {v : Fin n} (c : G.Walk v v) : Γ :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

/-- **TC1185 (`arXiv:2407.01198v1`, Abstract — Diwan's Zero-Sum Cycle Conjecture)**:
    For every finite abelian group `Γ` of order `k ≥ 2`, every finite simple undirected
    graph `G` with minimum degree at least `k + 1`, and any vertex-and-edge weight
    assignment `wv, we` in `Γ`, `G` contains a simple cycle of weight `0 ∈ Γ`. -/
def AbelianZeroSumCycleMinDegreeConjecture : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ],
    2 ≤ Fintype.card Γ →
    ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, Fintype.card Γ + 1 ≤ G.degree v) →
      ∀ (wv : Fin n → Γ) (we : Sym2 (Fin n) → Γ),
        ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ cycleWeight wv we c = 0

/-- Sanity check: on `K₄` (`⊤ : SimpleGraph (Fin 4)`) with `Γ = ZMod 2`, zero vertex weights,
    and unit edge weights, every vertex has degree `3 = |Γ| + 1`, and the 4-cycle
    `0 → 1 → 2 → 3 → 0` is a simple cycle of weight `0 : ZMod 2`. -/
theorem tc1185_k4_zmod2_sanity :
    let G : SimpleGraph (Fin 4) := ⊤
    let wv : Fin 4 → ZMod 2 := fun _ => 0
    let we : Sym2 (Fin 4) → ZMod 2 := fun _ => 1
    (∀ v : Fin 4, Fintype.card (ZMod 2) + 1 ≤ G.degree v) ∧
      ∃ (v : Fin 4) (c : G.Walk v v), c.IsCycle ∧ cycleWeight wv we c = 0 := by
  intro G wv we
  constructor
  · intro v
    have hdeg : G.degree v = 3 := by
      have hu : G.IsUniversal v := fun _ hne => hne
      have h := (SimpleGraph.degree_eq_card_sub_one (G := G) v).mpr hu
      simpa using h
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    omega
  · refine ⟨0,
      SimpleGraph.Walk.cons' 0 1 0 (by simp [G])
        (SimpleGraph.Walk.cons' 1 2 0 (by simp [G])
          (SimpleGraph.Walk.cons' 2 3 0 (by simp [G])
            (SimpleGraph.Walk.cons' 3 0 0 (by simp [G]) .nil))),
      ?_, ?_⟩
    · rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp⟩, by simp, by simp⟩
    · simp [cycleWeight, wv, we]
      decide

end DriveCurated.Batch232.TC1185
