/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B153db-TC870): is there a
comparison-query lower bound of `Ω(n^c)`, for some constant `c > 1`, for minimizing a symmetric
submodular function on `n` elements?

Source: Fox and Woodruff, "Symmetric Submodular Minimization from Comparisons", arXiv:2610.10518v1
(7 October 2026), Section 5 (Discussion), item 1: "the comparison complexity of symmetric SFM lies
between Ω(n log n) and O(n^3). [...] A comparison-query lower bound of Ω(n^c) for any constant c>1
would be very interesting; no such lower bound is known in the value-oracle model, but since
comparison queries reveal less information, this may make lower bounds easier to prove."
In the comparison model a query on `S, T ⊆ V` reveals only whether `f(S)` is smaller than, equal to
or larger than `f(T)`; the task is to output a nontrivial minimizer (a minimizer among the sets
other than `∅` and `V`). Their deterministic algorithm uses `O(n^3)` comparisons (Theorem 1.1), and
every randomized algorithm needs `Ω(n log n)` expected comparisons, already for weighted minimum cut
(Theorem 1.4 / Corollary 4.2).

What `Goal` states: there are naturals `q ≥ 1`, `p > q` (so `c = p/q > 1`), a real `α > 0` and `N₀`
such that for every `n ≥ N₀`, every deterministic adaptive comparison decision tree that outputs a
nontrivial minimizer of every real-valued symmetric submodular `f : 2^[n] → ℝ` has depth `D` with
`α · n^p ≤ D^q`, i.e. `D = Ω(n^{p/q})`. A real constant `c > 1` can always be replaced by a rational
one in `(1, c]`, so this is the `Ω(n^c)` question.

Modelling choices:
* Deterministic decision trees only. The source poses the question without naming the model; its
  known `Ω(n log n)` bound holds for randomized algorithms (and, via Yao's principle, for
  deterministic ones), and it compares with the value-oracle model where "no ω(n) lower bound is
  known even for deterministic algorithms". A deterministic `Ω(n^c)` bound already answers the
  question as posed; a bound against randomized algorithms would be a stronger result that this
  `Goal` does not require.
* Trees are allowed to depend on `n` (non-uniform), as usual for query lower bounds; this only makes
  the lower bound stronger. Ternary branching on `<`, `=`, `>` is exactly the comparison oracle.
* For `n ≤ 1` there is no nontrivial set, so no tree solves the problem and those `n` impose no
  condition; for every `n ≥ 2` a solving tree of depth `O(n^3)` exists (Theorem 1.1), so `Goal` is
  not vacuous. The information-theoretic `Ω(n)` bound is far from `n^c`.
* Related site entry: CS-F-OPT-0021 (value-oracle query complexity of general SFM).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.SymmetricSfmComparisonLowerBound

/-- `f` is symmetric (`f S = f (V \ S)`) and submodular. -/
def IsSymmetricSubmodular {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ S : Finset (Fin n), f S = f Sᶜ) ∧
  ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- A nontrivial subset: neither empty nor the whole ground set. -/
def IsNontrivial {n : ℕ} (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

/-- A deterministic adaptive comparison decision tree: a node compares `f S` with `f T` and
branches on `<`, `=`, `>`; a leaf outputs a set. -/
inductive CompTree (n : ℕ) : Type where
  | leaf : Finset (Fin n) → CompTree n
  | query : Finset (Fin n) → Finset (Fin n) → CompTree n → CompTree n → CompTree n → CompTree n

/-- Worst-case number of comparisons. -/
def CompTree.depth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .query _ _ lt eq gt => 1 + max lt.depth (max eq.depth gt.depth)

open Classical in
/-- Output of the tree on `f`. -/
noncomputable def CompTree.eval {n : ℕ} (f : Finset (Fin n) → ℝ) : CompTree n → Finset (Fin n)
  | .leaf out => out
  | .query S T lt eq gt =>
      if f S < f T then lt.eval f else if f S = f T then eq.eval f else gt.eval f

/-- The tree outputs a nontrivial minimizer of every symmetric submodular function. -/
def SolvesSymmetricSfm {n : ℕ} (t : CompTree n) : Prop :=
  ∀ f : Finset (Fin n) → ℝ, IsSymmetricSubmodular f →
    IsNontrivial (t.eval f) ∧ ∀ S : Finset (Fin n), IsNontrivial S → f (t.eval f) ≤ f S

/-- Every deterministic comparison algorithm for symmetric SFM needs `Ω(n^{p/q})` comparisons for
some `p > q ≥ 1`. -/
def Goal : Prop :=
  ∃ (p q : ℕ) (α : ℝ) (N₀ : ℕ), 1 ≤ q ∧ q < p ∧ 0 < α ∧
    ∀ n : ℕ, N₀ ≤ n → ∀ t : CompTree n, SolvesSymmetricSfm t →
      α * (n : ℝ) ^ p ≤ (t.depth : ℝ) ^ q

end Boundless.Problems.Curated.SymmetricSfmComparisonLowerBound
