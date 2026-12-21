import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Causal.DoseResponseHolderRate

noncomputable def adrfRisk (α n δ : ℝ) : ℝ :=
  δ ^ (-α) + Real.sqrt (δ / n)

noncomputable def optDelta (α n : ℝ) : ℝ :=
  n ^ (1 / (2 * α + 1))

def Goal : Prop :=
  (∀ α : ℝ, 1 < α →
    (1 : ℝ) / 3 < α / (2 * α + 1) ∧
    α / (2 * α + 1) < 1 / 2 ∧
    α / (2 * α + 1) - 1 / 3 = (α - 1) / (3 * (2 * α + 1))) ∧
  (∀ α n : ℝ, 0 < α → 0 < n →
    adrfRisk α n (optDelta α n) = 2 * n ^ (-α / (2 * α + 1))) ∧
  (∀ α n δ : ℝ, 0 < α → 0 < n → 0 < δ →
    n ^ (-α / (2 * α + 1)) ≤ max (δ ^ (-α)) (Real.sqrt (δ / n)) ∧
    max (δ ^ (-α)) (Real.sqrt (δ / n)) ≤ adrfRisk α n δ) ∧
  (∀ α n : ℝ, 1 < α → 1 < n →
    adrfRisk α n (optDelta α n) < adrfRisk 1 n (optDelta 1 n))

end Boundless.Problems.Causal.DoseResponseHolderRate
