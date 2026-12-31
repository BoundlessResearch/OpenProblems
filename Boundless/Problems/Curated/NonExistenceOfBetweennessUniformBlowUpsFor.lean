import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Defs

/-!
# TC1152: Non-Existence of Betweenness-Uniform Blow-Ups for Diameter-≥3 Graphs with a Cut-Vertex

Primary source:
  David Hartman and Aneta Pokorná,
  "Constructions of betweenness-uniform graphs from trees",
  arXiv:2105.06777v1 [math.CO] (14 May 2021), Sections 2–3 (Conjecture 12).
  URL: https://arxiv.org/abs/2105.06777

Distinct related work (different open questions, not duplicates):
  - `arXiv:2109.10594` (Hartman, Pokorná, Valtr): connectivity and diameter of betweenness-uniform graphs.
  - `arXiv:2401.00347` (Ghanbari, Hartman, Jelínek, Pokorná, Šámal, Valtr; site entry `MATH-CO-COMB-0147`):
    `ℓ/(ℓ + 1)` characterization of betweenness-uniform graphs with centrality `< 1`.

Verbatim open quote (arXiv:2105.06777v1, Section 3, Conjecture 12):
  "Let G be a graph of order n with diameter at least three having a vertex cut of size one.
  Then there are no graphs H_1, ..., H_n such that G[H_1, ..., H_n] is betweenness-uniform."

Formalization notes:
  - `NonemptyFinGraph` packages a positive vertex count `order` (`0 < order`, with `NeZero order`)
    and a finite simple graph `graph : SimpleGraph (Fin order)`, representing each substitution
    module `H_i` (equivalent to `Σ m : ℕ, { _ : NeZero m // True } × SimpleGraph (Fin m)`).
  - `blowUpGraph G H` on `BlowUpVertex H := Σ i : Fin n, Fin (H i).order` preserves internal
    edges inside each `H i` and connects all vertices of `H i` to all vertices of `H j` whenever
    `i ≠ j` and `G.Adj i j` (`arXiv:2105.06777v1`, Section 2).
  - `HasCutVertex G` holds when some vertex `c : Fin n` disconnects `G` (`¬ (G.induce {v | v ≠ c}).Connected`),
    and `HasDiamAtLeastThree G` asserts `∃ u v : Fin n, 3 ≤ G.dist u v`.
  - Exact shortest-path betweenness centrality `betweenness` is computed over `ℚ` as
    `(1 / 2 : ℚ) * ∑_{(u, v) : u ≠ x, v ≠ x, u ≠ v} σ_{u,v}(x) / σ_{u,v}`, where `σ_{u,v}` and
    `σ_{u,v}(x)` count geodesics via `SimpleGraph.finsetWalkLength` and `SimpleGraph.dist`.
  - `NoBetweennessUniformCutVertexDiam3BlowUp` formalizes Conjecture 12 of `arXiv:2105.06777v1`.
  - Sanity theorems verify exact blow-up adjacency (`blowUpGraph_adj_same`, `blowUpGraph_adj_ne`)
    and cut-vertex / connectivity checks on path graphs `P_3` and `P_4` (`path3_hasCutVertex`,
    `path4_hasCutVertex`, `path4_preconnected`, `path4_connected`).
-/

namespace DriveCurated.Batch223.TC1152

/-! ### Finite Nonempty Graphs and Graph Blow-Up (`arXiv:2105.06777v1` §2) -/

/-- A nonempty finite simple graph on `Fin order` (`0 < order`). -/
structure NonemptyFinGraph where
  order : ℕ
  pos : 0 < order
  graph : SimpleGraph (Fin order)

instance (H : NonemptyFinGraph) : NeZero H.order :=
  ⟨Nat.ne_of_gt H.pos⟩

/-- Vertex type `⨆ i : Fin n, Fin (H i).order` of the graph blow-up `G[H_0, ..., H_{n-1}]`. -/
abbrev BlowUpVertex {n : ℕ} (H : Fin n → NonemptyFinGraph) : Type :=
  Σ i : Fin n, Fin (H i).order

/-- Adjacency predicate for the blow-up `G[H_0, ..., H_{n-1}]`: preserves edges within each `H i`
and inserts a complete bipartite join between distinct parts `i ≠ j` whenever `G.Adj i j`. -/
def blowUpAdj {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → NonemptyFinGraph) :
    BlowUpVertex H → BlowUpVertex H → Prop
  | ⟨i, a⟩, ⟨j, b⟩ =>
      (∃ h : i = j, (H j).graph.Adj (h ▸ a) b) ∨ (i ≠ j ∧ G.Adj i j)

/-- Graph blow-up `G[H_0, ..., H_{n-1}]` (`arXiv:2105.06777v1`, Section 2). -/
def blowUpGraph {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → NonemptyFinGraph) :
    SimpleGraph (BlowUpVertex H) where
  Adj := blowUpAdj G H
  symm := ⟨fun u v huv => by
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    rcases huv with ⟨h, hadj⟩ | ⟨hne, hadj⟩
    · cases h
      exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, hadj.symm⟩⟩
  loopless := ⟨fun u hu => by
    rcases u with ⟨i, a⟩
    rcases hu with ⟨h, hadj⟩ | ⟨hne, _⟩
    · cases h
      exact (H i).graph.ne_of_adj hadj rfl
    · exact hne rfl⟩

/-! ### Cut-Vertex, Diameter, and Rational Betweenness Centrality -/

/-- `G` has a cut-vertex (`vertex cut of size one`): removing some vertex `c` disconnects `G`. -/
def HasCutVertex {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n, ¬ (G.induce {v : Fin n | v ≠ c}).Connected

/-- `G` has diameter at least `3`: some pair of vertices has graph distance at least `3`. -/
def HasDiamAtLeastThree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v : Fin n, 3 ≤ G.dist u v

section Betweenness

open Classical

/-- `σ_{u,v}`: number of shortest `u`–`v` paths (walks of minimum length `K.dist u v`). -/
noncomputable def numGeodesics {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (u v : V) : ℕ :=
  (K.finsetWalkLength (K.dist u v) u v).card

/-- `σ_{u,v}(x)`: number of shortest `u`–`v` paths containing `x` as an internal vertex. -/
noncomputable def numGeodesicsThrough {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (u v x : V) : ℕ :=
  ((K.finsetWalkLength (K.dist u v) u v).filter
    (fun p => x ∈ p.support ∧ x ≠ u ∧ x ≠ v)).card

/-- Exact unnormalized shortest-path betweenness centrality over `ℚ`:
`B(x) = ∑_{{u, v} ⊆ V \ {x}} σ_{u,v}(x) / σ_{u,v}`, expressed symmetrically over ordered
distinct pairs `(u, v)` with `u ≠ x`, `v ≠ x`, `u ≠ v` scaled by `1 / 2`. -/
noncomputable def betweenness {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (x : V) : ℚ :=
  (1 / 2 : ℚ) *
    ∑ q ∈ (Finset.univ : Finset (V × V)).filter
        (fun q => q.1 ≠ x ∧ q.2 ≠ x ∧ q.1 ≠ q.2),
      (numGeodesicsThrough K q.1 q.2 x : ℚ) / (numGeodesics K q.1 q.2 : ℚ)

/-- `K` is betweenness-uniform if all vertices have identical rational betweenness centrality. -/
def IsBetweennessUniform {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) : Prop :=
  ∀ u v : V, betweenness K u = betweenness K v

/-- Target open conjecture (`arXiv:2105.06777v1`, Section 3, Conjecture 12):
No finite connected graph `G` of diameter at least `3` having a cut-vertex admits nonempty finite
graphs `H_0, ..., H_{n-1}` such that the blow-up `G[H_0, ..., H_{n-1}]` is betweenness-uniform. -/
def NoBetweennessUniformCutVertexDiam3BlowUp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    HasCutVertex G →
    HasDiamAtLeastThree G →
    ¬ ∃ H : Fin n → NonemptyFinGraph, IsBetweennessUniform (blowUpGraph G H)

end Betweenness

/-! ### Sanity Theorems -/

/-- Within a single fiber `i`, `blowUpGraph G H` restricts exactly to `(H i).graph`. -/
theorem blowUpGraph_adj_same {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → NonemptyFinGraph)
    {i : Fin n} {a b : Fin (H i).order} :
    (blowUpGraph G H).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ (H i).graph.Adj a b := by
  constructor
  · rintro (⟨h, hadj⟩ | ⟨hne, _⟩)
    · cases h
      exact hadj
    · exact absurd rfl hne
  · intro hadj
    exact Or.inl ⟨rfl, hadj⟩

/-- Across distinct fibers `i ≠ j`, `blowUpGraph G H` connects every pair iff `G.Adj i j`. -/
theorem blowUpGraph_adj_ne {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → NonemptyFinGraph)
    {i j : Fin n} (hij : i ≠ j) {a : Fin (H i).order} {b : Fin (H j).order} :
    (blowUpGraph G H).Adj ⟨i, a⟩ ⟨j, b⟩ ↔ G.Adj i j := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, hadj⟩)
    · exact absurd h hij
    · exact hadj
  · intro hadj
    exact Or.inr ⟨hij, hadj⟩

/-- Path graph `P_n` on `Fin n` with edges between consecutive indices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private theorem path3_cut1_isolated :
    ∀ {u v : ({x : Fin 3 | x ≠ 1} : Set (Fin 3))},
      ((pathGraph 3).induce {x : Fin 3 | x ≠ 1}).Walk u v → u.1 = 0 → v.1 = 0
  | _, _, .nil, hu => hu
  | u, _, .cons (v := m) hadj _, hu => by
      exfalso
      have hm : m.1 ≠ 1 := m.2
      have hadj' : u.1.val + 1 = m.1.val ∨ m.1.val + 1 = u.1.val := hadj
      have hu0 : u.1.val = 0 := congrArg Fin.val hu
      have hm1 : m.1.val ≠ 1 := fun h => hm (Fin.ext h)
      omega

/-- Concrete cut-vertex check: vertex `1` is a cut-vertex of `P_3`. -/
theorem path3_hasCutVertex : HasCutVertex (pathGraph 3) := by
  refine ⟨(1 : Fin 3), ?_⟩
  intro hconn
  have hreach := hconn.preconnected ⟨0, by decide⟩ ⟨2, by decide⟩
  rcases hreach with ⟨w⟩
  have h02 := path3_cut1_isolated w rfl
  exact absurd h02 (by decide)

private theorem path4_cut1_isolated :
    ∀ {u v : ({x : Fin 4 | x ≠ 1} : Set (Fin 4))},
      ((pathGraph 4).induce {x : Fin 4 | x ≠ 1}).Walk u v → u.1 = 0 → v.1 = 0
  | _, _, .nil, hu => hu
  | u, _, .cons (v := m) hadj _, hu => by
      exfalso
      have hm : m.1 ≠ 1 := m.2
      have hadj' : u.1.val + 1 = m.1.val ∨ m.1.val + 1 = u.1.val := hadj
      have hu0 : u.1.val = 0 := congrArg Fin.val hu
      have hm1 : m.1.val ≠ 1 := fun h => hm (Fin.ext h)
      omega

/-- Concrete cut-vertex check: vertex `1` is a cut-vertex of `P_4`. -/
theorem path4_hasCutVertex : HasCutVertex (pathGraph 4) := by
  refine ⟨(1 : Fin 4), ?_⟩
  intro hconn
  have hreach := hconn.preconnected ⟨0, by decide⟩ ⟨3, by decide⟩
  rcases hreach with ⟨w⟩
  have h03 := path4_cut1_isolated w rfl
  exact absurd h03 (by decide)

private def walkAppend {V : Type*} {K : SimpleGraph V} :
    ∀ {u v w : V}, K.Walk u v → K.Walk v w → K.Walk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (walkAppend p q)

private def walkZeroTo : (v : Fin 4) → (pathGraph 4).Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons (v := 1) (Or.inl rfl) .nil
  | ⟨2, _⟩ => .cons (v := 1) (Or.inl rfl) (.cons (v := 2) (Or.inl rfl) .nil)
  | ⟨3, _⟩ => .cons (v := 1) (Or.inl rfl) (.cons (v := 2) (Or.inl rfl) (.cons (v := 3) (Or.inl rfl) .nil))
  | ⟨n + 4, h⟩ => False.elim (by omega)

private def walkToZero : (u : Fin 4) → (pathGraph 4).Walk u 0
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons (v := 0) (Or.inr rfl) .nil
  | ⟨2, _⟩ => .cons (v := 1) (Or.inr rfl) (.cons (v := 0) (Or.inr rfl) .nil)
  | ⟨3, _⟩ => .cons (v := 2) (Or.inr rfl) (.cons (v := 1) (Or.inr rfl) (.cons (v := 0) (Or.inr rfl) .nil))
  | ⟨n + 4, h⟩ => False.elim (by omega)

/-- `P_4` is preconnected. -/
theorem path4_preconnected : (pathGraph 4).Preconnected :=
  fun u v => ⟨walkAppend (walkToZero u) (walkZeroTo v)⟩

/-- `P_4` is connected. -/
theorem path4_connected : (pathGraph 4).Connected :=
  { preconnected := path4_preconnected, nonempty := ⟨(0 : Fin 4)⟩ }

end DriveCurated.Batch223.TC1152
