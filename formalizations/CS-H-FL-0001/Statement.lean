import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

namespace Boundless.Problems.FL.ByzantineRoundComplexity

noncomputable section

def bottleneckFactor (m f : ℝ) : ℝ :=
  1 / (1 - 2 * f / m)

def unbiasedFactor (m f : ℝ) : ℝ :=
  1 / (m - f)

def naiveRounds (d sigma logInvDelta G m f : ℝ) : ℝ :=
  d * sigma ^ 2 * logInvDelta / G * bottleneckFactor m f

def unbiasedRounds (d sigma logInvDelta G m f : ℝ) : ℝ :=
  d * sigma ^ 2 * logInvDelta / ((m - f) * G)

def biasedOrderRisk (d sigma PhiBar T : ℝ) : ℝ :=
  d * sigma ^ 2 * PhiBar ^ 2 + d * sigma ^ 2 / T

def directionAwareRisk (d sigma m f T : ℝ) : ℝ :=
  d * sigma ^ 2 / ((m - f) * T)

def shiftSampleMeanRisk (alpha d sigma n : ℝ) : ℝ :=
  alpha ^ 2 + d * sigma ^ 2 / n

def Goal : Prop :=
  (∀ d sigma logInvDelta G m f : ℝ,
    0 < d → 0 < sigma → 0 < logInvDelta → 0 < G → 0 < f → 2 * f ≤ m - 2 →
    unbiasedRounds d sigma logInvDelta G m f < naiveRounds d sigma logInvDelta G m f ∧
    unbiasedFactor m f ≤ 2 / m) ∧
  (∀ d sigma PhiBar G T : ℝ,
    0 < d → 0 < sigma → 0 < PhiBar → G < d * sigma ^ 2 * PhiBar ^ 2 → 0 < T →
    G < biasedOrderRisk d sigma PhiBar T) ∧
  (∀ d sigma m f G T : ℝ,
    0 < d → 0 < sigma → 0 < m - f → 0 < G → d * sigma ^ 2 / ((m - f) * G) ≤ T →
    directionAwareRisk d sigma m f T ≤ G) ∧
  (∀ alpha : ℝ, 0 ≤ alpha →
    (0 + alpha = alpha ∧ alpha + 0 = alpha ∧ 2 * alpha + (-alpha) = alpha) ∧
    (∀ muhat : ℝ,
      alpha ^ 2 ≤ max ((muhat - 0) ^ 2) (max ((muhat - alpha) ^ 2) ((muhat - 2 * alpha) ^ 2))) ∧
    max ((alpha - 0) ^ 2) (max ((alpha - alpha) ^ 2) ((alpha - 2 * alpha) ^ 2)) = alpha ^ 2)

end
end Boundless.Problems.FL.ByzantineRoundComplexity
