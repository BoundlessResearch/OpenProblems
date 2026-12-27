/-
Boundless Curated CS-E-DB-0144: exact extremal edge count of ordered graphs avoiding a
nonnested k-edge matching.

Source: Pedro M. M. de Castro, "Minimum blockers and extremal graphs for nonnested matchings"
(arXiv:2609.14484, v1 13 Sep 2026, v2 8 Oct 2026). An ordered graph is a simple graph on the
linearly ordered vertex set `{0,1,…,n-1}`. A nonnested k-edge matching is a set of k pairwise
vertex-disjoint edges, no two of which are nested (one edge's endpoints both strictly inside the
other's). Write `ex_<(n, M_k^nn)` for the maximum number of edges of an n-vertex ordered graph
containing NO nonnested k-edge matching. Barát, Freschi and Tóth conjectured `ex_<(n, M_k^nn) =
(k-1)·n`; de Castro refutes this for every `k ≥ 5` and `n ≥ 2k+1`, and shows that for `n ≥ 3k`
the excess over `(k-1)·n` is of order `Θ(k²)`, matching the order of the known upper bound. The
abstract states: "The exact extremal value remains open in general."

What `Goal` states: there is a positive real constant `c` such that the normalised excess
`(ex_<(n, M_k^nn) − (k−1)·n) / k²` converges to `c` as `k → ∞`, uniformly over all `n ≥ 3k`
(for every `ε > 0` there is a threshold `K` beyond which the normalised excess is within `ε` of
`c` for all `k ≥ K, k ≥ 5` and all `n ≥ 3k`). This is the open "exact leading k² coefficient"
question: the source establishes only the `Θ(k²)` ORDER, so whether the normalised excess has an
exact (real) limiting value — and what it is — is unresolved. `Goal` is a yes/no existence
question about that limit; it is NOT the resolved order bound (which is a theorem) and it does
NOT guess a value.

Modelling choices / caveat:
* The Drive batch's supplied statement was DEFECTIVE: it asserted an EXACT rational leading
  coefficient `num/den` with `ex_<(n,M_k^nn) = (k-1)n + (num/den)k² + O(k)` holding uniformly for
  all `n ≥ 3k`, a target the source does NOT pose (the paper gives only `Θ(k²)`) and which forces
  a rational limit that need not exist. This file replaces that with the genuine open question:
  existence of a limiting constant, with `c : ℝ` (no rationality forced) and `∃ c` (no value
  guessed).
* `OrderedGraph n` carries the adjacency of a loopless symmetric graph on `Fin n` with its
  canonical order `0 < 1 < … < n-1`; `orderedEdgeCount` counts undirected edges `u < v`.
* `HasNonnestedMatching G k`: there are `k` edges `(a i, b i)` with `a i < b i`, pairwise
  vertex-disjoint, no two nested. `IsExtremalNonnestedMatching n k E` pins `E` as the maximum edge
  count over n-vertex ordered graphs with no such matching (`E` is well-defined: the maximum of a
  nonempty finite set, the empty graph having no nonnested matching).
* Guards `k ≥ 5` and `n ≥ 3k` match the regime in which the `Θ(k²)` excess is established.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.NonnestedMatchingExtremalExcess

/-- An ordered simple graph on `Fin n` with the canonical linear order `0 < 1 < … < n-1`. -/
structure OrderedGraph (n : Nat) where
  n_pos : n ≥ 1
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Number of undirected edges `{u, v}` with `u < v`. -/
def orderedEdgeCount {n : Nat} (G : OrderedGraph n) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    acc + ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).length) 0

/-- Two edges `(a, b)` (`a < b`) and `(c, d)` (`c < d`) are **nested** iff one has both endpoints
strictly inside the other (`a < c ∧ d < b`, or `c < a ∧ b < d`). -/
def EdgesAreNested (a b c d : Nat) : Prop :=
  (a < c ∧ d < b) ∨ (c < a ∧ b < d)

/-- `G` contains a **nonnested `k`-edge matching**: `k` pairwise vertex-disjoint edges `(a i, b i)`
(`a i < b i`), no two of which are nested. -/
def HasNonnestedMatching {n : Nat} (G : OrderedGraph n) (k : Nat) : Prop :=
  ∃ (a b : Fin k → Fin n),
    (∀ i : Fin k, (a i).val < (b i).val ∧ G.adj (a i) (b i) = true) ∧
    (∀ i j : Fin k, i ≠ j →
      a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j ∧
      ¬ EdgesAreNested (a i).val (b i).val (a j).val (b j).val)

/-- `E = ex_<(n, M_k^nn)`: the maximum edge count of an `n`-vertex ordered graph that avoids a
nonnested `k`-edge matching. -/
def IsExtremalNonnestedMatching (n k E : Nat) : Prop :=
  (∃ G : OrderedGraph n, ¬ HasNonnestedMatching G k ∧ orderedEdgeCount G = E) ∧
  (∀ G : OrderedGraph n, ¬ HasNonnestedMatching G k → orderedEdgeCount G ≤ E)

/-- **DB814 (open — de Castro, arXiv:2609.14484).** Does the normalised excess of the extremal
edge count over `(k-1)·n` have an exact limiting value? Formally: is there a positive real `c`
such that `(ex_<(n, M_k^nn) − (k−1)·n)/k² → c` as `k → ∞`, uniformly over all `n ≥ 3k`? The source
proves only the `Θ(k²)` order of this excess; the existence and value of the exact coefficient `c`
are open. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 5 ≤ k → ∀ n : ℕ, 3 * k ≤ n →
        ∀ E : ℕ, IsExtremalNonnestedMatching n k E →
          -ε < ((E : ℝ) - ((k : ℝ) - 1) * (n : ℝ)) / (k : ℝ) ^ 2 - c ∧
            ((E : ℝ) - ((k : ℝ) - 1) * (n : ℝ)) / (k : ℝ) ^ 2 - c < ε

end Boundless.Problems.Curated.NonnestedMatchingExtremalExcess
