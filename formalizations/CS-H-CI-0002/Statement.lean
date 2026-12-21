import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Causal.ProximalMDPOPE

noncomputable def stepRate (α β : ℝ) : ℝ :=
  β / (2 * β + 2 * α + 1)

noncomputable def compRate (H α β : ℝ) : ℝ :=
  β / (2 * β + 2 * H * α + 1)

def Goal : Prop :=
  (∀ H α β : ℝ, 2 ≤ H → 0 < α → 0 < β →
    0 < compRate H α β ∧
    compRate H α β < stepRate α β ∧
    stepRate α β < 1 / 2 ∧
    stepRate α β - compRate H α β =
      2 * α * β * (H - 1) / ((2 * β + 2 * α + 1) * (2 * β + 2 * H * α + 1))) ∧
  (∀ α β : ℝ, 0 < α → 0 < β →
    ((1 : ℝ) / 2 ≤ 2 * stepRate α β ↔ 2 * α + 1 ≤ 2 * β)) ∧
  (∀ n α β : ℝ, 1 ≤ n → 0 < α → 0 < β → 2 * α + 1 ≤ 2 * β →
    n ^ (-stepRate α β) * n ^ (-stepRate α β) ≤ n ^ (-(1 : ℝ) / 2)) ∧
  (∀ (H : ℕ) (τ : ℝ), 2 ≤ τ → (H : ℝ) < τ ^ H)

end Boundless.Problems.Causal.ProximalMDPOPE
