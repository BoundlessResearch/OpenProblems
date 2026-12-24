import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem CS-J-MECH-0003: Worst-Case Ratio of Anonymous Pricing in k-Unit Auctions on Finite Instances

Faithful Lean 4 v4.36.0 formalization of finite k-unit deterministic auctions with
n buyers holding valuations `v : Fin n → ℝ`, comparing optimal personalized revenue
against anonymous posted-pricing revenue `apRev v k p = p * min k |{i | p ≤ v i}|`.

## References
- Revenue Gaps for Static and Dynamic Posted Pricing of Homogeneous Goods,
  arXiv:1607.07105.
-/

namespace Boundless.Curated.CS_J_MECH_0003

open scoped BigOperators

/-- Anonymous posted-pricing revenue at price `p` in a `k`-unit auction on `n` buyers
with valuations `v : Fin n → ℝ`: sells to at most `k` buyers whose valuation is at least `p`. -/
noncomputable def apRev {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (p : ℝ) : ℝ :=
  p * ((min k (Finset.univ.filter (fun i : Fin n => p ≤ v i)).card : ℕ) : ℝ)

/-- Optimal personalized revenue when supply `k ≥ n` (all buyers can be served at their valuations). -/
noncomputable def fullSupplyOptRev {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i

/-- Harmonic buyer valuation profile `v_i = 1 / (i + 1)` on `Fin m`. -/
noncomputable def harmonicVal {m : ℕ} (i : Fin m) : ℝ :=
  1 / ((i.1 : ℝ) + 1)

/-- Finite-instance anonymous-pricing revenue gap characterization for `k`-unit auctions:
1. Single-atom zero-gap: when all `n ≥ 1` buyers have identical value `v > 0` and `k ≥ 1`,
   anonymous posted price `p = v` attains optimal personalized revenue `v * min n k` (ratio `1`).
2. Universal harmonic anonymous-pricing ceiling: for every `m` and `k` and every `p > 0`,
   `apRev (harmonicVal (m := m)) k p ≤ 1`.
3. Explicit finite counterexamples breaking ratio `1` (`n = k = 3`, `OPT = 11/6 > 1`, `AP ≤ 1`)
   and breaking ratio `2` (`n = k = 4`, `OPT = 25/12 > 2`, `AP ≤ 1`). -/
def OpenProblem : Prop :=
  (∀ (v : ℝ) (n k : ℕ), 0 < v → 1 ≤ n → 1 ≤ k →
    apRev (fun _ : Fin n => v) k v = v * ((min k n : ℕ) : ℝ)) ∧
  (∀ (m k : ℕ) (p : ℝ), 0 < p → apRev (harmonicVal (m := m)) k p ≤ 1) ∧
  (∃ (v3 : Fin 3 → ℝ), (∀ i, 0 < v3 i) ∧
    fullSupplyOptRev v3 = 11 / 6 ∧ (1 : ℝ) < fullSupplyOptRev v3 ∧
    (∀ p : ℝ, 0 < p → apRev v3 3 p ≤ 1)) ∧
  (∃ (v4 : Fin 4 → ℝ), (∀ i, 0 < v4 i) ∧
    fullSupplyOptRev v4 = 25 / 12 ∧ (2 : ℝ) < fullSupplyOptRev v4 ∧
    (∀ p : ℝ, 0 < p → apRev v4 4 p ≤ 1))

end Boundless.Curated.CS_J_MECH_0003
