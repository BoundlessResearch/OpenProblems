/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B175ai-AS1477): the
Duchet–Meyniel clique-minor conjecture.

Duchet and Meyniel (1982) conjectured that every `n`-vertex graph `G` contains the complete
graph `K_{⌈n/α(G)⌉}` as a minor, where `α(G)` is the independence number of `G`. This is a
weakening of Hadwiger's conjecture (on the site as `CS-F-GRPH-0474`, in its chromatic form;
this minor/independence-number statement is a distinct named conjecture). Bermúdez, Netto and
Quiroz (Odd minors or odd immersions in graphs with independence number two,
arXiv:2608.15302v1, 2026) restate it as open:
"While their conjecture remains open, Theorem 1.1 and the above mentioned counterexamples imply
that even the corresponding weakening of the Odd Hadwiger Conjecture does not hold." The best
unconditional bound is `K_{⌈n/(2α-1)⌉}` (Duchet–Meyniel); the conjecture is open already for
`α(G) = 2` (i.e. `K_{⌈n/2⌉}`).

`Goal` states: for every `n ≥ 1` and `a ≥ 1`, every simple graph `G` on `Fin n` whose
independence number is at most `a` contains `K_{⌈n/a⌉}` as a minor, where `⌈n/a⌉` is written
`(n + a - 1) / a` in natural-number division.

Modelling choices:
* The minor relation uses branch sets that are pairwise disjoint, nonempty, each inducing a
  connected subgraph, and pairwise adjacent — the standard clique-minor relation.
* `IndependenceNumberLe G a` says every independent set has at most `a` vertices, i.e.
  `α(G) ≤ a`. Quantifying over every `a ≥ α(G)` is equivalent to the `a = α(G)` case: `⌈n/a⌉`
  is nonincreasing in `a` and having a `K_t` minor is preserved under decreasing `t`, so the
  `a = α(G)` instance is the strongest and implies all `a ≥ α(G)`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.DuchetMeynielCliqueMinor

/-- A vertex subset `I` is independent in `G` if no two of its vertices are adjacent. -/
def IsIndependentSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- `α(G) ≤ a`: every independent set of `G` has cardinality at most `a`. -/
def IndependenceNumberLe {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : Prop :=
  ∀ I : Finset (Fin n), IsIndependentSet G I → I.card ≤ a

/-- `G` contains the complete graph `K_t` as a minor: there are `t` pairwise disjoint, nonempty,
connected branch sets `B : Fin t → Finset (Fin n)` with an edge between every ordered pair of
distinct branch sets. -/
def HasCliqueMinor {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ B : Fin t → Finset (Fin n),
    (∀ i : Fin t, (B i).Nonempty) ∧
    (∀ i j : Fin t, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i : Fin t, (G.induce {v : Fin n | v ∈ B i}).Connected) ∧
    (∀ i j : Fin t, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- The Duchet–Meyniel clique-minor conjecture. -/
def Goal : Prop :=
  ∀ (n a : ℕ), 1 ≤ n → 1 ≤ a →
    ∀ G : SimpleGraph (Fin n),
      IndependenceNumberLe G a →
      HasCliqueMinor G ((n + a - 1) / a)

end Boundless.Problems.Curated.DuchetMeynielCliqueMinor
