/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B179ccf-DB827): is the
`1 - e/e^e ≈ 0.82062` upper bound for online bipartite matching with users in uniformly random order tight?

Source: F. Chierichetti, M. Giacchini, A. Panconesi, A. Vattani, "A New Impossibility Result for Online
Bipartite Matching Problems" (arXiv:2504.14251, ICALP 2025). The ads (offline side) are known, the users
arrive one by one in a uniformly random order and reveal their neighbourhoods; each user is matched
irrevocably to an unmatched neighbouring ad or left unmatched. The paper proves that no algorithm has
competitive ratio better than `1 - e/e^e = 1 - e^{1-e} = 0.82062...` (asymptotically), and in the
Conclusion: "We leave as open questions whether this upper bound is tight in (i) irregular cuckoo
hashing instances, in (ii) IID instances with known distribution, in (iii) IID instances with unknown
distribution, and in the hardest case, that of (iv) adversarial graphs with users permuted uniformly
at random." The best known algorithm (RANKING, Mahdian-Yan) has ratio 0.696.

What `Goal` states: case (iv), the affirmative answer. For every `ε > 0` there is `N₀` such that for all
numbers `n, m ≥ N₀` of ads and users there is a randomised online algorithm whose expected matching size,
over its own randomness and a uniformly random order of the users, is at least
`(c - ε) · OPT - ε · min(n, m)` on EVERY bipartite graph with `n` ads and `m` users, where
`c = 1 - exp(1 - exp 1)` and `OPT` is the maximum matching size.

Modelling choices (the source does not fix them; the asymptotic form matches the asymptotic upper bound).
* Asymptotic guarantee: the additive slack `ε · min(n, m)` makes the statement about large instances (the
  upper-bound construction has `n = m` and `OPT = (1 - o(1)) n`); a pure ratio over all graphs including
  tiny ones is not asked. The algorithm may depend on `n` and `m` (both known in advance).
* A deterministic online algorithm sees the list of neighbourhoods of the users that have arrived so far
  (in arrival order, the current user last) and returns an ad or `none`; an illegal choice (not a
  neighbour, or already matched) is treated as leaving the user unmatched. A randomised algorithm is a
  finite probability mixture of deterministic ones (equivalent to the usual randomised algorithms).
* The expectation over the random order is the explicit average over all `m!` permutations.
* Only the achievability side is stated; the matching upper bound is the paper's theorem and is not
  restated. The graphs are given by user neighbourhoods `Fin m → Finset (Fin n)`.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.RandomOrderOnlineMatchingTight

/-- A deterministic online algorithm on `n` ads. -/
abbrev DetAlg (n : ℕ) := List (Finset (Fin n)) → Option (Fin n)

/-- Run `A` on the users still to arrive, given the neighbourhoods seen so far and the matched ads. -/
def run {n : ℕ} (A : DetAlg n) : List (Finset (Fin n)) → List (Finset (Fin n)) → Finset (Fin n) → ℕ
  | [], _, M => M.card
  | N :: rest, seen, M =>
    match A (seen ++ [N]) with
    | some a => if a ∈ N ∧ a ∉ M then run A rest (seen ++ [N]) (insert a M)
                else run A rest (seen ++ [N]) M
    | none => run A rest (seen ++ [N]) M

/-- Size of the matching produced by `A` on the graph `G` (user `j` has neighbours `G j`) when the users
arrive in the order `σ 0, σ 1, ...`. -/
def matchSize {n m : ℕ} (A : DetAlg n) (G : Fin m → Finset (Fin n)) (σ : Equiv.Perm (Fin m)) : ℕ :=
  run A (List.ofFn fun k => G (σ k)) [] ∅

/-- Expected matching size of a finite mixture `(S, p)` over a uniformly random arrival order. -/
noncomputable def expected {n m : ℕ} (S : Finset (DetAlg n)) (p : DetAlg n → ℝ)
    (G : Fin m → Finset (Fin n)) : ℝ :=
  ∑ A ∈ S, p A * ((∑ σ : Equiv.Perm (Fin m), (matchSize A G σ : ℝ)) / (Nat.factorial m : ℝ))

/-- Is `f` (user `j` ↦ matched ad or none) a matching of `G`? -/
def IsMatching {n m : ℕ} (G : Fin m → Finset (Fin n)) (f : Fin m → Option (Fin n)) : Prop :=
  (∀ j a, f j = some a → a ∈ G j) ∧ (∀ j k a, f j = some a → f k = some a → j = k)

/-- Maximum matching size. -/
noncomputable def opt {n m : ℕ} (G : Fin m → Finset (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m → Option (Fin n))).filter (IsMatching G)).sup
    fun f => (Finset.univ.filter fun j => (f j).isSome).card

/-- Tightness of `1 - e/e^e` for random-order online bipartite matching (achievability side). -/
def Goal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m →
    ∃ (S : Finset (DetAlg n)) (p : DetAlg n → ℝ),
      (∀ A, 0 ≤ p A) ∧ ∑ A ∈ S, p A = 1 ∧
      ∀ G : Fin m → Finset (Fin n),
        ((1 - Real.exp (1 - Real.exp 1)) - ε) * (opt G : ℝ) - ε * (min n m : ℕ) ≤ expected S p G

end Boundless.Problems.Curated.RandomOrderOnlineMatchingTight
