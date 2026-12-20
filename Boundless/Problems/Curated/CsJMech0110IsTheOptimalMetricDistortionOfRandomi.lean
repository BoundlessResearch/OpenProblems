/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B123db-TC754): is the optimal
metric distortion of randomized ordinal one-sided matching mechanisms polylogarithmic in `n`?

Source (Moses Charikar, Alireza Haqi, Jabari Hastings, Yichen Huang and Prasanna Ramakrishnan,
"Sublinear Metric Distortion for Matching", arXiv:2611.05777, Sections 1 and 8): `n` agents and `n`
items lie in a common metric space; a mechanism sees only each agent's ranking of the items by
distance and outputs a (random) perfect matching; its distortion is the worst-case ratio of its
expected total agent–item distance to the minimum-cost perfect matching. The best bounds are
`Ω(log n)` (Anari, Charikar and Ramakrishnan) and `O(n^{log₄ 3})` (this paper). Closing the gap is
Open Problem 2 of the survey of Anshelevich et al., and the paper ends by asking to "close the gap
between Ω(log n) and O(n^{log₄ 3})".

What `Goal` states: the source asks to DETERMINE the optimal distortion. `Goal` is one side of that
question, posed as a yes/no question: there exist a randomized ordinal mechanism and constants
`C ≥ 1`, `k` such that for all `n ≥ 2` its distortion is at most `C (log n + 1)^k`. A proof of
`Goal` settles the order up to the polylogarithmic factor; a refutation (e.g. a polynomial lower
bound) would also be major progress but would not by itself determine the optimal distortion.

Modelling choices:
* A randomized mechanism is represented by its expected assignment, a bistochastic matrix; by
  Birkhoff–von Neumann every bistochastic matrix is the expectation of a distribution over perfect
  matchings, and the expected cost depends only on this matrix. The mechanism may be any function of
  the ordinal profile (distortion is information-theoretic; no computability is required).
* Preferences are strict rankings (`rank a b` is the position of item `b` for agent `a`).
* The distance is a pseudometric on agents ⊔ items, consistent with the rankings: an agent is no
  farther from an item it ranks higher. Zero distances are allowed; the bound is written
  multiplicatively against every perfect matching, so no division occurs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Boundless.Problems.Curated.OneSidedMatchingPolylogDistortion

/-- A pseudometric on agents (`inl`) and items (`inr`). -/
structure MatchingPseudometric (n : Nat) where
  dist : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  refl : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Strict rankings: `rank a` is a bijection from items to positions (0 = most preferred). -/
structure OrdinalProfile (n : Nat) where
  rank : Fin n → Fin n → Fin n
  rank_bijective : ∀ a : Fin n, Function.Bijective (rank a)

/-- The pseudometric is consistent with the rankings. -/
def ConsistentMetric {n : Nat} (d : MatchingPseudometric n) (σ : OrdinalProfile n) : Prop :=
  ∀ a b₁ b₂ : Fin n, (σ.rank a b₁).val < (σ.rank a b₂).val →
    d.dist (Sum.inl a) (Sum.inr b₁) ≤ d.dist (Sum.inl a) (Sum.inr b₂)

/-- A bistochastic matrix (expected assignment of a random perfect matching). -/
structure PerfectFracMatching (n : Nat) where
  X : Fin n → Fin n → ℝ
  nonneg : ∀ a b, 0 ≤ X a b
  row_sum : ∀ a, ((List.finRange n).map fun b => X a b).foldl (· + ·) 0 = 1
  col_sum : ∀ b, ((List.finRange n).map fun a => X a b).foldl (· + ·) 0 = 1

/-- Cost of a perfect matching `m`. -/
def integralMatchingCost {n : Nat} (m : Fin n → Fin n) (d : MatchingPseudometric n) : ℝ :=
  ((List.finRange n).map fun a => d.dist (Sum.inl a) (Sum.inr (m a))).foldl (· + ·) 0

/-- Expected cost of a fractional perfect matching. -/
def fracMatchingCost {n : Nat} (M : PerfectFracMatching n) (d : MatchingPseudometric n) : ℝ :=
  ((List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b => M.X a b * d.dist (Sum.inl a) (Sum.inr b)).foldl (· + ·) 0

/-- Is the optimal randomized metric distortion polylogarithmic in `n`? -/
def Goal : Prop :=
  ∃ (C : ℝ) (k : Nat) (mech : ∀ n : Nat, OrdinalProfile n → PerfectFracMatching n), 1 ≤ C ∧
    ∀ n : Nat, 2 ≤ n → ∀ (σ : OrdinalProfile n) (d : MatchingPseudometric n),
      ConsistentMetric d σ → ∀ mOpt : Fin n → Fin n, Function.Bijective mOpt →
        fracMatchingCost (mech n σ) d ≤
          C * (Real.log (n : ℝ) + 1) ^ k * integralMatchingCost mOpt d

end Boundless.Problems.Curated.OneSidedMatchingPolylogDistortion
