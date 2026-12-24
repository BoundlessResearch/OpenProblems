/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B155db-TC879): does every
static randomised sorter on `n` positions need `Ω(n (log n)^2)` steps on some input, with
probability tending to one (Olesker-Taylor's Open Question 0)?

Source: S. Olesker-Taylor, "A Randomised Approach to Distributed Sorting", arXiv:2502.05082v1
(2025), Definition 1.1 and Open Question 0 in §1.2: "There exists a constant $c>0$ such that, for
all $n$ and any weighted graph $G=([n],w)$, there exists a length-$n$ list such that the associated
randomised sorter requires at least $c n (\log n)^2$ comparisons to sort", with probability tending
to one as $n\to\infty$. Restated as open by Bierwirth, Doerr and Lengler, arXiv:2611.26135v2 (2026),
§6: "does every fixed distribution over pairs require Ω(n(log n)²) proposed exchanges on some
initial permutation with probability tending to one?"

The process (Definition 1.1): a step picks an edge `{i, j}`, `i < j`, of the weighted graph with
probability proportional to its weight and swaps the cards at positions `i` and `j` exactly when
the card at position `i` has the larger label (otherwise nothing happens). Steps are i.i.d. The
runtime counts steps (comparisons / proposed exchanges, rejected ones included) until the list is
sorted.

What `Goal` states: there is a constant `c > 0` such that for every family `μ` of probability
distributions on the pairs `i < j` of positions in `Fin n` (`n = m + 2`), there are initial
permutations `π n` for which the probability of being sorted after `⌊c n (log n)^2⌋` steps tends
to `0`.

Modelling choices:
* A list is a permutation `π : Equiv.Perm (Fin n)`, read as "position `k` holds label `π k`". The
  conditional exchange at `(i, j)` replaces `π` by `π * Equiv.swap i j`, which swaps the ENTRIES
  at positions `i` and `j` (`(π * swap i j) i = π j`). The submitted statement used
  `swap i j * π`, which swaps the labels `i` and `j` instead, a different process; this was fixed.
* Sorted means `π = 1`. Once sorted the list stays sorted, so "sorted after `T` steps" is the
  event "runtime `≤ T`". The probability is computed exactly by the one-step recursion.
* A weighted graph with nonzero total weight is the same as its normalised distribution; zero
  weights are allowed. `n ≥ 2` is forced by indexing with `m + 2` (for `n < 2` there are no pairs).
* The source allows arbitrary length-`n` lists. Restricting to permutations is equivalent: if a
  list with repeated labels needs many steps, so does any permutation obtained from it by breaking
  ties (compare-exchange commutes with monotone relabellings, so the list is sorted whenever the
  tie-broken permutation is).
* "At least `c n (log n)^2` steps with probability → 1" vs "not sorted after `⌊c n (log n)^2⌋`
  steps with probability → 1" differ only at the boundary and are equivalent up to the constant.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Boundless.Problems.Curated.OleskerTaylorStaticSorterLowerBound

open Filter Topology

/-- Pairs of positions `(i, j)` with `i < j`. -/
abbrev Pair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- A static sorting rule: a probability distribution on the pairs. -/
structure StaticRule (n : ℕ) where
  weight : Pair n → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  sum_eq_one : ∑ p, weight p = 1

/-- Conditional exchange at positions `i < j`: swap the entries at `i` and `j` iff the entry at
`i` is larger. -/
def condExchange {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Pair n) : Equiv.Perm (Fin n) :=
  if π p.1.2 < π p.1.1 then π * Equiv.swap p.1.1 p.1.2 else π

/-- Probability that `T` i.i.d. steps of the rule `μ`, started from `π`, end at the sorted list. -/
noncomputable def sortedProb {n : ℕ} (μ : StaticRule n) : ℕ → Equiv.Perm (Fin n) → ℝ
  | 0, π => if π = 1 then 1 else 0
  | T + 1, π => ∑ p, μ.weight p * sortedProb μ T (condExchange π p)

/-- Olesker-Taylor's Open Question 0: some `c > 0` works for every family of static rules. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ μ : (m : ℕ) → StaticRule (m + 2),
      ∃ π : (m : ℕ) → Equiv.Perm (Fin (m + 2)),
        Tendsto
          (fun m : ℕ =>
            sortedProb (μ m)
              ⌊c * ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) ^ 2⌋₊ (π m))
          atTop (𝓝 0)

end Boundless.Problems.Curated.OleskerTaylorStaticSorterLowerBound
