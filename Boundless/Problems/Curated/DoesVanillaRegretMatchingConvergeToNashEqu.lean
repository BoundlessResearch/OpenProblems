/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B145fm-HC487): does vanilla
regret matching converge to Nash equilibria in finite potential games?

Question (Anagnostides, Tewolde, Zhang, Panageas, Conitzer and Sandholm, "Convergence of Regret
Matching in Potential Games and Constrained Optimization", arXiv:2510.17067, ICLR 2026: "whether
regret matching converges to Nash equilibria in potential games has been an open problem for two
decades"). The paper gives convergence rates for regret matching+ (RM+) and an exponential
worst-case lower bound for vanilla RM, but does NOT settle the asymptotic convergence of vanilla
RM to Nash equilibria.

What `Goal` states: for every finite exact potential game with `P ≥ 2` players and `A ≥ 2` actions
each, the vanilla Regret Matching iterate sequence `xₜ` (uniform initialisation; cumulative regret
`Rₜ(p,a)` incremented by `uₚ(a, x₋ₚᵗ) − uₚ(xᵗ)`; `xₜ₊₁(p,a) ∝ max(0, Rₜ(p,a))`, resetting to uniform
when all regrets are nonpositive) converges in Nash gap: `lim_{t→∞} nashGap(xₜ) = 0`, phrased as the
ε–T last-iterate statement `∀ ε > 0, ∃ T, ∀ t ≥ T, nashGap(xₜ) ≤ ε`.

Caveat: `Goal` formalises the AFFIRMATIVE (convergence-holds) direction of the open problem; a game
in which vanilla RM fails to converge to Nash would refute `Goal`.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open BigOperators

namespace Boundless.Problems.Curated.RegretMatchingPotentialGames

/-- A finite `P`-player exact potential game on action space `Fin A` per player (`P ≥ 2, A ≥ 2`). -/
structure FinitePotentialGame (P A : ℕ) where
  payoff : (Fin P → Fin A) → Fin P → ℝ
  potential : (Fin P → Fin A) → ℝ
  exact_potential : ∀ (σ : Fin P → Fin A) (p : Fin P) (a' : Fin A),
    payoff (Function.update σ p a') p - payoff σ p =
      potential (Function.update σ p a') - potential σ

/-- Expected payoff of player `p` under mixed strategy profile `x : Fin P → Fin A → ℝ`. -/
def mixedPayoff {P A : ℕ} (G : FinitePotentialGame P A) (x : Fin P → Fin A → ℝ) (p : Fin P) : ℝ :=
  ∑ σ : Fin P → Fin A, (∏ q : Fin P, x q (σ q)) * G.payoff σ p

/-- Expected payoff of player `p` when playing pure action `a` against mixed profile `x₋ₚ`. -/
def pureDevPayoff {P A : ℕ} (G : FinitePotentialGame P A) (x : Fin P → Fin A → ℝ)
    (p : Fin P) (a : Fin A) : ℝ :=
  ∑ σ : Fin P → Fin A,
    (∏ q : Fin P, if q = p then (if σ q = a then 1 else 0) else x q (σ q)) * G.payoff σ p

/-- Nash equilibrium gap of a mixed strategy profile `x`: maximum unilateral deviation gain. -/
noncomputable def nashGap {P A : ℕ} (G : FinitePotentialGame P A) (x : Fin P → Fin A → ℝ) : ℝ :=
  sSup {g : ℝ | ∃ (p : Fin P) (a : Fin A), g = max 0 (pureDevPayoff G x p a - mixedPayoff G x p)}

/-- Vanilla Regret Matching (RM) trajectory `(xₜ, Rₜ)` starting from uniform mixed strategies,
    where cumulative regret `Rₜ(p,a)` updates by `uₚ(a, x₋ₚᵗ) − uₚ(xᵗ)` and
    `xₜ₊₁(p,a) ∝ max(0, Rₜ(p,a))` (uniform when all regrets are nonpositive). -/
noncomputable def regretMatchingState {P A : ℕ} (hA : 0 < A) (G : FinitePotentialGame P A) :
    ℕ → (Fin P → Fin A → ℝ) × (Fin P → Fin A → ℝ)
  | 0 => (fun _ _ => 1 / (A : ℝ), fun _ _ => 0)
  | t + 1 =>
    let (x, R) := regretMatchingState hA G t
    let R' : Fin P → Fin A → ℝ := fun p a => R p a + (pureDevPayoff G x p a - mixedPayoff G x p)
    let x' : Fin P → Fin A → ℝ := fun p a =>
      let posSum := ∑ b : Fin A, max 0 (R' p b)
      if posSum = 0 then 1 / (A : ℝ) else max 0 (R' p a) / posSum
    (x', R')

/-- **Open problem** (Anagnostides et al., arXiv:2510.17067): for every finite `P`-player exact
potential game (`P ≥ 2, A ≥ 2`), does the vanilla Regret Matching iterate sequence `xₜ` converge
asymptotically to the set of Nash equilibria, i.e. `lim_{t→∞} nashGap(xₜ) = 0`? -/
def Goal : Prop :=
  ∀ (P A : ℕ) (_hP : 2 ≤ P) (hA : 2 ≤ A) (G : FinitePotentialGame P A),
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T,
      nashGap G (regretMatchingState (by omega) G t).1 ≤ ε

end Boundless.Problems.Curated.RegretMatchingPotentialGames
