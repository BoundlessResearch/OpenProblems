/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138fm-FM472): the
Abdollahi–Arezoomand–Ebrahimi necessity conjecture for integral transposition Cayley graphs.

Source: A. Abdollahi, M. Arezoomand, M. Ebrahimi, "Integral Cayley graphs of symmetric groups
on transpositions" (arXiv:2305.00279, 2023; published version Elsevier 2026). For a set `T` of
transpositions of the symmetric group `S_n`, let `G_T` be the transposition graph on `[n]`
(vertices `i, j` adjacent iff the transposition `(i j)` lies in `T`), and let `Cay(S_n, T)` be
the Cayley graph of `S_n` with connection set `T`. The authors prove that if `G_T` is a
*generalized complete multipartite graph* then `Cay(S_n, T)` is integral (its adjacency
spectrum consists of integers), and conjecture the converse (Conjecture 1 of the arXiv version
= Conjecture 3.14 of the published version):

  "We conjecture that `Cay(S_n, T)` is integral only if `G_T` is a generalized complete
  multipartite graph."

Sufficiency is a theorem; `Goal` is the OPEN necessity direction, verified in the paper only
for trees, cycles, connected cubic graphs and `k`-cyclic graphs (`k ≤ 3`).

`Goal`: for every `n` and every transposition graph `G_T : SimpleGraph (Fin n)`, if the Cayley
graph `Cay(S_n, T)` is integral then `G_T` is a generalized complete multipartite graph.

Modelling choices.
* `G_T` is modelled directly as a `SimpleGraph (Fin n)`; the connection set is
  `T = { Equiv.swap i j | G_T.Adj i j }`, automatically inverse-closed (each swap is an
  involution) and fixed-point free on the identity, so `Cay(S_n, T)` is a genuine simple graph
  on `Equiv.Perm (Fin n)`.
* Cayley adjacency: permutations `g, h` are adjacent iff `g * h⁻¹ = Equiv.swap i j` for some
  edge `{i, j}` of `G_T`. `cayAdjMatrix` is the resulting `0/1` matrix over `ℤ`.
* "Integral" (all adjacency eigenvalues are integers) is stated as: the (monic, integer)
  characteristic polynomial of `cayAdjMatrix` splits into linear factors over `ℤ`, i.e. the
  multiset of its integer roots has cardinality equal to its degree. For a monic integer
  polynomial this holds iff every complex root is an integer — the standard definition of an
  integral graph.
* "Generalized complete multipartite graph" is Definition 2 of the paper, transcribed as the
  closure `IsGCM` of the complete multipartite graphs under disjoint union (no edges between
  the two vertex classes) and join (all edges between the two classes). The paper's `k ≥ 2`
  weakly-join is recovered by iterating the binary join (associativity); the "weakly" clause
  (isolated vertices removed before joining) is recovered by closure under disjoint union with
  an edgeless graph. `IsCompleteMultipartite` is Mathlib's predicate (non-adjacency transitive).
-/
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

open scoped Classical

namespace Boundless.Problems.Curated.IntegralTranspositionCayley

open SimpleGraph

/-- Restriction of a graph `G` to a vertex set `s`: keep exactly the edges with both endpoints
in `s`. -/
def restrictG {α : Type*} (G : SimpleGraph α) (s : Set α) : SimpleGraph α where
  Adj a b := G.Adj a b ∧ a ∈ s ∧ b ∈ s
  symm := by
    rw [symm_def]
    intro a b h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Generalized complete multipartite graphs (Abdollahi–Arezoomand–Ebrahimi, Definition 2): the
closure of the complete multipartite graphs under disjoint union and join. -/
inductive IsGCM {α : Type*} : SimpleGraph α → Prop
  | cm {G : SimpleGraph α} : G.IsCompleteMultipartite → IsGCM G
  | union {G : SimpleGraph α} (s : Set α) :
      (∀ a b, G.Adj a b → (a ∈ s ↔ b ∈ s)) →
      IsGCM (restrictG G s) → IsGCM (restrictG G sᶜ) → IsGCM G
  | join {G : SimpleGraph α} (s : Set α) :
      (∀ a b, a ∈ s → b ∉ s → a ≠ b → G.Adj a b) →
      IsGCM (restrictG G s) → IsGCM (restrictG G sᶜ) → IsGCM G

/-- The adjacency matrix (over `ℤ`) of the Cayley graph `Cay(S_n, T)`, where the connection set
`T` consists of the transpositions `Equiv.swap i j` for the edges `{i, j}` of the transposition
graph `G_T`. -/
noncomputable def cayAdjMatrix {n : ℕ} (GT : SimpleGraph (Fin n)) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℤ :=
  fun g h => if ∃ i j : Fin n, GT.Adj i j ∧ g * h⁻¹ = Equiv.swap i j then 1 else 0

/-- `Cay(S_n, T)` is integral: its characteristic polynomial (monic over `ℤ`) splits into linear
factors over `ℤ`, i.e. all of its adjacency eigenvalues are integers. -/
def IsIntegralCayley {n : ℕ} (GT : SimpleGraph (Fin n)) : Prop :=
  (cayAdjMatrix GT).charpoly.roots.card = (cayAdjMatrix GT).charpoly.natDegree

/-- **FM472.** Abdollahi–Arezoomand–Ebrahimi necessity conjecture: for every `n` and every
transposition graph `G_T`, if `Cay(S_n, T)` is integral then `G_T` is a generalized complete
multipartite graph. -/
def Goal : Prop :=
  ∀ (n : ℕ) (GT : SimpleGraph (Fin n)), IsIntegralCayley GT → IsGCM GT

end Boundless.Problems.Curated.IntegralTranspositionCayley
