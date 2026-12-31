/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B177ai-AS1495): the
Henning–Joos–Löwenstein–Sasse conjecture that every cubic graph `G` of order `n` has an induced
2-regular vertex set `S` (a "good" set, inducing a disjoint union of induced cycles) with
`2 * |S| ≥ n`, i.e. the induced cycles vertex number satisfies `c_ind(G) ≥ n / 2`.

Source: Martin Knor, Jelena Sedlar and Riste Škrekovski, "Counterexamples to two conjectures on
(1,2)-domination in cubic graphs", arXiv:2608.17851v2 (19 Aug 2026), Conjecture 1 (originally
M. A. Henning, F. Joos, C. Löwenstein and T. Sasse, "Induced Cycles in Graphs", Graphs and
Combinatorics 32 (2016) 2425–2441). Verbatim: "If G is a cubic graph of order n, then
c_ind(G) ≥ n/2."

Open status: the source only DISPROVES two unrelated Erves–Tepeh conjectures on (1,2)-domination;
it states "the gap between (n+2)/4 and n/2 remains open" and "The original conjecture of Henning
et al. is therefore untouched". The general lower bound known for cubic graphs is c_ind(G) ≥ (n+2)/4.

What `Goal` states: for every finite cubic (3-regular) simple graph `G` on `Fin n` there is a
vertex subset `S` whose induced subgraph is 2-regular (every vertex of `S` has exactly two
neighbours inside `S`) and `2 * |S| ≥ n`.

Modelling choices:
* "Cubic" = every vertex has exactly three neighbours in `G` (`Finite`, no multi-edges/loops:
  `SimpleGraph`).
* A good (induced 2-regular) set is `IsGoodSet`: every vertex of `S` has exactly two neighbours
  within `S`; such an induced subgraph is a disjoint union of cycles, matching `c_ind`.
* `2 * S.card ≥ n` is the integer form of `|S| ≥ n / 2`, best-possible per the extremal example
  in the source. The degenerate case `n = 0` is covered by `S = ∅` (vacuously good, `0 ≥ 0`).
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.CubicInducedCyclesHalfN

open Classical

/-- A vertex subset `S` of a finite simple graph `G` is *good* if the subgraph induced by `S` is
2-regular, i.e. every vertex in `S` has exactly two neighbours in `S`. -/
noncomputable def IsGoodSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card = 2

/-- Henning–Joos–Löwenstein–Sasse conjecture: every finite cubic simple graph of order `n`
contains a vertex subset `S` inducing a 2-regular subgraph with `2 * |S| ≥ n`. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card = 3) →
    ∃ S : Finset (Fin n), IsGoodSet G S ∧ 2 * S.card ≥ n

end Boundless.Problems.Curated.CubicInducedCyclesHalfN
