/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B177ai-AS1497): the
Erdős–Neumann-Lara conjecture that a large enough chromatic number forces some orientation to have
large dichromatic number — for every `k` there is `f(k)` such that `χ(G) ≥ f(k)` implies `G` has an
orientation `D` with dichromatic number `≥ k`.

Source: Ararat Harutyunyan, Lucas Picasarri-Arrieta and Gil Puig i Surroca, "On the list version of
a conjecture of Erdős and Neumann-Lara", arXiv:2603.01020v2 (14 Apr 2026), Conjecture 1 (originally
Erdős and Neumann-Lara, 1979). Verbatim: "For every integer k there is an integer f(k) such that,
for every graph G, χ(G) ⩾ f(k) implies χ→(G) ⩾ k."

Open status: the source calls it "A famous open problem of Erdős and Neumann-Lara" and notes "it is
already unclear whether f(3) exists or not"; the paper settles only the LIST version of the
conjecture, leaving this (ordinary) version open.

What `Goal` states: for every `k ≥ 1` there is `f ≥ 1` such that every finite simple graph `G` with
`χ(G) ≥ f` has an orientation `D` with dichromatic number `≥ k`.

Modelling choices:
* `¬ HasProperColoring G (f - 1)` encodes `χ(G) ≥ f` (no proper colouring with `f - 1` colours).
* `IsOrientation G D` orients each edge of `G` in exactly one direction and leaves non-edges arcless.
* `HasDirCycleOn D P` asks for a directed cycle of length `≥ 3` inside the vertex set `P`
  (orientations of simple graphs have no loops or 2-cycles, so 3 is the minimum cycle length).
* `HasDicoloring D c`: a vertex `c`-colouring whose colour classes each induce an acyclic
  subdigraph; `¬ HasDicoloring D (k - 1)` encodes dichromatic number `≥ k`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.ErdosNeumannLaraDichromatic

/-- `G` has a proper vertex colouring with `c` colours. -/
def HasProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∃ φ : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → φ u ≠ φ v

/-- `D` is an orientation of the simple graph `G`: every edge of `G` is oriented in exactly one
direction, and non-edges carry no arcs. -/
def IsOrientation {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧
  (∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v))

/-- The subdigraph of `D` induced by the predicate `P` contains a simple directed cycle of length
at least 3 (orientations of simple graphs have no loops or 2-cycles). -/
def HasDirCycleOn {n : ℕ} (D : Fin n → Fin n → Prop) (P : Fin n → Prop) : Prop :=
  ∃ (m : ℕ) (w : Fin (m + 3) → Fin n),
    (∀ i, P (w i)) ∧
    Function.Injective w ∧
    (∀ i : Fin (m + 2), D (w i.castSucc) (w i.succ)) ∧
    D (w (Fin.last (m + 2))) (w 0)

/-- `D` has a `c`-dicolouring: a vertex `c`-colouring in which every colour class induces an acyclic
subdigraph. -/
def HasDicoloring {n : ℕ} (D : Fin n → Fin n → Prop) (c : ℕ) : Prop :=
  ∃ φ : Fin n → Fin c, ∀ col : Fin c, ¬ HasDirCycleOn D (fun v => φ v = col)

/-- Erdős–Neumann-Lara conjecture: for every `k ≥ 1` there is `f ≥ 1` such that every finite simple
graph `G` with `χ(G) ≥ f` has an orientation `D` with dichromatic number `≥ k`. -/
def Goal : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ f : ℕ, 1 ≤ f ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ HasProperColoring G (f - 1) →
        ∃ D : Fin n → Fin n → Prop, IsOrientation G D ∧ ¬ HasDicoloring D (k - 1)

end Boundless.Problems.Curated.ErdosNeumannLaraDichromatic
