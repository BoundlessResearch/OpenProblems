/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B126db-TC765): for n ≥ 3
agents with additive valuations, is there always an allocation that is simultaneously weighted
envy-freeable (WEF-able) and WEF(1,1)?

Source (Noga Klein Elmalem, Haris Aziz, Rica Gonen, Xin Huang, Kei Kimura, Indrajit Saha, Erel
Segal-Halevi, Zhaohong Sun, Mashbat Suzuki and Makoto Yokoo, "Whoever Said Money Won't Solve All
Your Problems? Weighted Envy-free Allocation with Subsidy", arXiv:2502.09006): "It remains open
whether weighted envy-freeability and WEF(1,1) are compatible for n ≥ 3 agents."

What `Goal` states: for every `n ≥ 3` agents with positive entitlements and every `m ≥ 1`
indivisible goods with nonnegative additive valuations, there exists a complete allocation that is
both WEF-able and WEF(1,1).

Modelling choices:
* CAVEAT (known special-case result): the `n = 2` case is SOLVED (such an allocation always exists); the
  `n ≥ 3` case is open.
* WEF-able: there exist nonnegative subsidies `p` making the allocation weighted envy-free, written
  in denominator-cleared form `w_j·(v_i(X_i)+p_i) ≥ w_i·(v_i(X_j)+p_j)` (weights positive).
* WEF(1,1) (paper Def. 5.11): for all `i, j` either weighted envy-freeness already holds, or some
  single good in `X_j` can be (conceptually) moved to restore it. WEF(1,1) sits at the `x + y = 2`
  boundary and is not excluded by the WEF-ability obstruction (which needs `x + y < 2`).
* Valuations are additive with nonnegative item values; allocations are total functions
  `items → agents`. Impact 3 (fair division). Real-valued utilities via `ℝ`.
-/
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.WeightedEnvyFreeWEF11

/-- A weighted fair-division instance with `n` agents having strictly positive entitlements and `m`
    indivisible items with nonnegative additive valuations. -/
structure WeightedFairDivInstance (n m : Nat) where
  weights : Fin n → ℝ
  weights_pos : ∀ i, 0 < weights i
  val : Fin n → Fin m → ℝ
  val_nonneg : ∀ i g, 0 ≤ val i g

/-- Additive valuation `v(X_owner)`: agent `i`'s valuation `v` on the bundle assigned to `owner`. -/
noncomputable def bundleVal {n m : Nat} (v : Fin m → ℝ) (alloc : Fin m → Fin n) (owner : Fin n) : ℝ :=
  (List.finRange m).foldl (fun acc g => if alloc g = owner then acc + v g else acc) 0

/-- An allocation is weighted envy-freeable (`WEF-able`) if there exist nonnegative monetary
    subsidies `p` making `(alloc, p)` weighted envy-free, in denominator-cleared form. -/
def IsWEFable {n m : Nat} (I : WeightedFairDivInstance n m) (alloc : Fin m → Fin n) : Prop :=
  ∃ p : Fin n → ℝ,
    (∀ i, 0 ≤ p i) ∧
    ∀ i j : Fin n,
      I.weights j * (bundleVal (I.val i) alloc i + p i) ≥
      I.weights i * (bundleVal (I.val i) alloc j + p j)

/-- An allocation satisfies `WEF(1,1)` (Klein Elmalem et al., Def. 5.11): for all agents `i, j`,
    weighted envy-freeness holds, or there is a good `g ∈ X_j` whose transfer restores it, in
    denominator-cleared form. -/
def IsWEF11 {n m : Nat} (I : WeightedFairDivInstance n m) (alloc : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n,
    (I.weights j * bundleVal (I.val i) alloc i ≥
      I.weights i * bundleVal (I.val i) alloc j) ∨
    (∃ g : Fin m, alloc g = j ∧
      I.weights j * (bundleVal (I.val i) alloc i + I.val i g) ≥
      I.weights i * (bundleVal (I.val i) alloc j - I.val i g))

/-- **TC765 (Klein Elmalem et al., arXiv:2502.09006)**:
    for every `n ≥ 3` agents with positive weights and every `m ≥ 1` indivisible goods with
    nonnegative additive valuations, does there always exist a complete allocation that is
    simultaneously weighted envy-freeable (`WEF-able`) and `WEF(1,1)`? Solved for `n = 2`. -/
def Goal : Prop :=
  ∀ (n m : Nat), n ≥ 3 → m ≥ 1 → ∀ (I : WeightedFairDivInstance n m),
    ∃ alloc : Fin m → Fin n, IsWEFable I alloc ∧ IsWEF11 I alloc

end Boundless.Problems.Curated.WeightedEnvyFreeWEF11
