/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B130db-TC782): is there an
integral 3/2-competitive algorithm for incremental vertex cover on forests?

Source: Júlia Baligács, Bartłomiej Bosek, Yann Disser, Andreas Emil Feldmann, Grzegorz Gutowski,
Katarzyna Kępińska, Paweł Putra and Anna Zych-Pawlewicz, "Online and Incremental Fractional Vertex
Cover on Trees" (ESA 2026, LIPIcs Vol. 388, pp. 158:1–158:15, doi:10.4230/LIPIcs.ESA.2026.158;
arXiv:2608.24630v1). The paper states "It remains open what the competitive ratio of the integral
version of the problem is" and poses Conjecture 7: "There exists an integral 3/2-competitive
algorithm for incremental vertex cover on forests." The half-integral TwoChildRule is 3/2-competitive
(Theorem 6, matching the fractional lower bound of Theorem 9); Conjecture 7 was verified for all
instances on at most 10 vertices via exhaustive computer search.

What `Goal` states: every incremental forest (a chronological sequence of edges each joining two
previously disconnected vertices) has an increasing (nested) sequence of integral vertex covers
`C_1 ⊆ C_2 ⊆ ... ⊆ C_m` such that at every prefix step `t` the cover `C_t` covers all edges seen so
far and has at most `3/2` times the size of an optimal vertex cover of that prefix.

Modelling choices and strength note (carried into the README):
* INCREMENTAL = OFFLINE/CLAIRVOYANT: the full forest and its edge ordering `e_1, ..., e_m` are known
  a priori; the only constraint is monotonicity (`C_t ⊆ C_{t+1}`), matching the paper's incremental
  model. This is not the online (adversarial, non-clairvoyant) model.
* The statement is the `∀ es, ∃ C, ...` competitive-*existence* form (does such a monotone family
  exist?), which is what Conjecture 7 asserts; it is about the achievable ratio, not algorithmic
  efficiency.
* The 3/2 ratio is written without division as `2 * |C_t| ≤ 3 * |OPT_t|` on deduplicated covers.
* Incremental-forest validity canonically orients each edge (`u < v`, no self-loops) and forbids an
  arriving edge from connecting already-connected vertices (no parallel edges, no cycles).
-/
import Mathlib.Data.List.Defs

namespace Boundless.Problems.Curated.IncrementalForestVertexCoverThreeHalves

/-- Reachability in an undirected graph given by a list of edges. -/
inductive ForestReach (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (u : Nat) : ForestReach edges u u
  | step {u w v : Nat} :
      ((u, w) ∈ edges ∨ (w, u) ∈ edges) → ForestReach edges w v → ForestReach edges u v

/-- A chronological edge-arrival sequence forming an incremental forest: each arriving edge `(u, v)`
    is canonically oriented (`u < v`, no self-loops) and connects two previously disconnected
    vertices (no parallel edges, no cycles). -/
def IsIncrementalForest (es : List (Nat × Nat)) : Prop :=
  ∀ k, (h : k < es.length) →
    (es[k]'h).1 < (es[k]'h).2 ∧ ¬ ForestReach (es.take k) (es[k]'h).1 (es[k]'h).2

/-- A list of vertices `vc` covers every edge in `es`. -/
def IsVertexCover (es : List (Nat × Nat)) (vc : List Nat) : Prop :=
  ∀ e ∈ es, e.1 ∈ vc ∨ e.2 ∈ vc

/-- Conjecture 7 (Baligács et al., ESA 2026): every incremental forest admits an increasing
    sequence of integral vertex covers that is 3/2-competitive at every prefix step. -/
def Goal : Prop :=
  ∀ es : List (Nat × Nat), IsIncrementalForest es →
    ∃ C : Nat → List Nat,
      (∀ t, 1 ≤ t → t ≤ es.length → IsVertexCover (es.take t) (C t)) ∧
      (∀ t, 1 ≤ t → t < es.length → ∀ v ∈ C t, v ∈ C (t + 1)) ∧
      (∀ t, 1 ≤ t → t ≤ es.length →
        ∀ opt : List Nat, IsVertexCover (es.take t) opt →
          2 * (C t).eraseDups.length ≤ 3 * opt.eraseDups.length)

end Boundless.Problems.Curated.IncrementalForestVertexCoverThreeHalves
