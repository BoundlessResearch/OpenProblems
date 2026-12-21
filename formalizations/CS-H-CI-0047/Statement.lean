import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Causal.StaggeredDiDMinimax

noncomputable def identifiedWidth (T : ℕ) : ℝ := 1 / (2 * (T : ℝ))

noncomputable def minimaxFloor (T : ℕ) : ℝ := 1 / (4 * (T : ℝ))

def Goal : Prop :=
  (∀ L U thetaHat : ℝ, L ≤ U →
    (U - L) / 2 ≤ max |thetaHat - L| |thetaHat - U| ∧
    max |((L + U) / 2) - L| |((L + U) / 2) - U| = (U - L) / 2) ∧
  (∀ (T : ℕ) (L U thetaHat : ℝ), 2 ≤ T → identifiedWidth T ≤ U - L →
    0 < minimaxFloor T ∧
    minimaxFloor T ≤ max |thetaHat - L| |thetaHat - U| ∧
    (minimaxFloor T) ^ 2 ≤ max ((thetaHat - L) ^ 2) ((thetaHat - U) ^ 2)) ∧
  (∀ (T n : ℕ) (C : ℝ), 2 ≤ T → 0 < C → (4 * C * (T : ℝ)) ^ 2 < (n : ℝ) →
    C / Real.sqrt (n : ℝ) < minimaxFloor T)

end Boundless.Problems.Causal.StaggeredDiDMinimax
