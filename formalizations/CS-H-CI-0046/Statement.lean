import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Causal.ProximalATEMinimax

noncomputable def nonParamExp (tau beta alpha : ℝ) : ℝ :=
  (tau + beta + 1 / 2) / (alpha + beta + 1 / 2)

noncomputable def minimaxExp (tau beta alpha : ℝ) : ℝ :=
  min (1 / 2) (nonParamExp tau beta alpha)

noncomputable def minimaxRate (n : ℕ) (tau beta alpha : ℝ) : ℝ :=
  (n : ℝ) ^ (-minimaxExp tau beta alpha)

def Goal : Prop :=
  (∀ tau beta alpha : ℝ, 0 < tau → 0 < beta → 0 < alpha →
    0 < minimaxExp tau beta alpha ∧
    minimaxExp tau beta alpha ≤ 1 / 2 ∧
    (minimaxExp tau beta alpha = 1 / 2 ↔ alpha ≤ 2 * tau + beta + 1 / 2) ∧
    (2 * tau + beta + 1 / 2 < alpha → minimaxExp tau beta alpha < 1 / 2)) ∧
  (∀ tau1 tau2 beta alpha1 alpha2 : ℝ,
    0 < tau1 → tau1 < tau2 → 0 < beta → 0 < alpha1 → alpha1 < alpha2 →
    nonParamExp tau1 beta alpha1 < nonParamExp tau2 beta alpha1 ∧
    nonParamExp tau1 beta alpha2 < nonParamExp tau1 beta alpha1) ∧
  (∀ (n : ℕ) (tau beta alpha : ℝ), 2 ≤ n → 0 < tau → 0 < beta → 0 < alpha →
    0 < minimaxRate n tau beta alpha ∧
    minimaxRate n tau beta alpha ≤ 1 ∧
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ minimaxRate n tau beta alpha ∧
    (2 * tau + beta + 1 / 2 < alpha →
      (n : ℝ) ^ (-(1 / 2 : ℝ)) < minimaxRate n tau beta alpha))

end Boundless.Problems.Causal.ProximalATEMinimax
