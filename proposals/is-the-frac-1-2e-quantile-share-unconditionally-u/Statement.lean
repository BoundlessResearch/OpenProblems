/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B140ccf-HC476): universal
feasibility of the `1/(2e)`-quantile share for monotone valuations in fair division of indivisible
goods.

Source: Yakov Babichenko, Michal Feldman, Ron Holzman, Vishnu V. Narayan, "Fair Division via
Quantile Shares", STOC 2024, arXiv:2312.01874. For `n` agents and `m` indivisible goods, the
`q`-quantile share of an agent is the largest threshold her bundle value reaches with probability at
least `q` when the `m` goods are allocated independently and uniformly at random among the `n`
agents. The paper proves that the `1/(2e)`-quantile share is universally feasible — every profile of
monotone valuations admits an allocation giving each agent at least her `1/(2e)`-quantile share —
**conditional** on (a rainbow version of) the Erdős Matching Conjecture, and shows the `1/e`-quantile
share is infeasible. Whether the `1/(2e)`-quantile share is *unconditionally* universally feasible
over monotone valuations is left open; unconditional feasibility is known only for restricted classes
(additive, unit-demand, matroid-rank).

`Goal` states the unconditional conjecture: for all `n ≥ 2` agents, `m ≥ 1` goods and every profile
of monotone valuations, there is an allocation in which every agent receives at least her
`1/(2e)`-quantile share.

Modelling choices.
* A valuation is an arbitrary monotone set function `v : Finset (Fin m) → ℝ` with `v ∅ = 0`; this is
  the monotone (not merely additive) class the conjecture concerns. Monotonicity forces `v ≥ 0`.
* An allocation is any function `alloc : Fin m → Fin n` (good `g` goes to agent `alloc g`); every
  such function is a valid partition of the goods, so no extra constraint is needed. Agent `i`'s
  bundle is `{g | alloc g = i}`.
* The `q`-quantile share of agent `i` is the supremum of thresholds `t` such that at least a
  `q`-fraction of the `n^m` equiprobable allocations give agent `i` a bundle of value `≥ t`; this is
  exactly the quantile of her bundle value under the uniform random allocation. With `v ∅ = 0` and
  `v ≥ 0` every threshold `t ≤ 0` is met by all `n^m` allocations, so for `q ≤ 1` the defining set is
  nonempty and bounded above and the supremum is finite.
* The threshold is the paper's `1/(2e)`; no other constant is used.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Boundless.Problems.Curated.QuantileShareMonotone

/-- A monotone valuation over `m` indivisible goods: a set function that is zero on the empty bundle
    and nondecreasing under inclusion. -/
structure MonotoneValuation (m : ℕ) where
  v : Finset (Fin m) → ℝ
  empty : v ∅ = 0
  mono : ∀ S T : Finset (Fin m), S ⊆ T → v S ≤ v T

/-- The bundle assigned to agent `i` by `alloc`. -/
def agentBundle {n m : ℕ} (alloc : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => alloc g = i)

/-- The `q`-quantile share of agent `i`: the largest threshold `t` such that at least a `q`-fraction
    of the `n^m` equiprobable allocations give agent `i` a bundle of value `≥ t`. -/
noncomputable def quantileShare {n m : ℕ} (V : Fin n → MonotoneValuation m) (i : Fin n) (q : ℝ) :
    ℝ :=
  sSup {t : ℝ |
    q * ((n : ℝ) ^ m) ≤
      ((Finset.univ.filter
          (fun alloc : Fin m → Fin n => t ≤ (V i).v (agentBundle alloc i))).card : ℝ)}

/-- The conjecture: for every number of agents `n ≥ 2`, number of goods `m ≥ 1` and every profile of
    monotone valuations, some allocation gives every agent at least her `1/(2e)`-quantile share. -/
def Goal : Prop :=
  ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m →
    ∀ (V : Fin n → MonotoneValuation m),
      ∃ alloc : Fin m → Fin n,
        ∀ i : Fin n,
          quantileShare V i (1 / (2 * Real.exp 1)) ≤ (V i).v (agentBundle alloc i)

end Boundless.Problems.Curated.QuantileShareMonotone
