/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B153ai-AS1256): do proper
sources always die in combinatorial threshold-linear networks?

Question (C. Curto and K. Morrison, "Graph rules for recurrent neural network dynamics: extended
version", arXiv:2301.12638, list of open questions, item 13; Notices AMS 70 (2023)): in a CTLN,
"proper sources ... always seem to die" (their activity tends to `0`) regardless of initial
conditions; "the general conjecture remains open". Lienkaemper (arXiv:2209.07583) proves that some
source dies.

What `Goal` states: for every loopless digraph `G` on `n ≥ 2` vertices, every legal parameter
triple `(ε, δ, θ)`, every proper source `j` and every nonnegative solution `x` of the CTLN on
`[0, ∞)`, `x_j(t) → 0` as `t → ∞`.

Caveat: `Goal` quantifies only over trajectories that stay in the nonnegative orthant. The orthant
is forward-invariant (and is the physically meaningful region), but the source says "regardless of
initial conditions", so `Goal` is a slightly weaker form of the conjecture.

Formalisation choices:
* CTLN: `ẋᵢ = -xᵢ + [Σₘ Wᵢₘ xₘ + θ]₊`, with `Wᵢᵢ = 0`, `Wᵢₘ = -1 + ε` if `m → i` and `-1 - δ`
  otherwise; legal range `δ > 0`, `θ > 0`, `0 < ε < δ/(δ+1)`. `G m i = true` means `m → i`.
* Proper source: no incoming edges and at least one outgoing edge.
* Solutions are given by `HasDerivWithinAt` on `[0, ∞)`, so no `deriv` junk values are involved.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.CTLNProperSourcesDie

open scoped BigOperators

/-- `G` has no loops. -/
def IsLoopless {n : ℕ} (G : Fin n → Fin n → Bool) : Prop :=
  ∀ i : Fin n, G i i = false

/-- `j` is a proper source: no incoming edge and at least one outgoing edge. -/
def IsProperSource {n : ℕ} (G : Fin n → Fin n → Bool) (j : Fin n) : Prop :=
  (∀ i : Fin n, G i j = false) ∧ ∃ k : Fin n, k ≠ j ∧ G j k = true

/-- Legal CTLN parameters. -/
def IsLegalParams (eps delta theta : ℝ) : Prop :=
  0 < delta ∧ 0 < theta ∧ 0 < eps ∧ eps < delta / (delta + 1)

/-- CTLN weight `Wᵢₘ`. -/
noncomputable def weight {n : ℕ} (G : Fin n → Fin n → Bool) (eps delta : ℝ) (i m : Fin n) : ℝ :=
  if i = m then 0 else if G m i = true then -1 + eps else -1 - delta

/-- `x` is a nonnegative solution of the CTLN on `[0, ∞)`. -/
def IsNonnegSolution {n : ℕ} (G : Fin n → Fin n → Bool) (eps delta theta : ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, 0 ≤ x t i) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ i : Fin n,
    HasDerivWithinAt (fun s => x s i)
      (-(x t i) + max 0 ((∑ m : Fin n, weight G eps delta i m * x t m) + theta))
      (Set.Ici (0 : ℝ)) t)

/-- Proper sources die along every nonnegative CTLN trajectory. -/
def Goal : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : Fin n → Fin n → Bool) (eps delta theta : ℝ) (x : ℝ → Fin n → ℝ) (j : Fin n),
      IsLoopless G → IsLegalParams eps delta theta → IsProperSource G j →
      IsNonnegSolution G eps delta theta x →
      Filter.Tendsto (fun t => x t j) Filter.atTop (nhds 0)

end Boundless.Problems.Curated.CTLNProperSourcesDie
