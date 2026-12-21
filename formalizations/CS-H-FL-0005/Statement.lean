import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

namespace Boundless.Problems.FL.ByzantineCompressionNoInteraction

noncomputable section

def quantStep (C sigma D : ℝ) : ℝ :=
  2 * C * sigma / D

def quantVar (C sigma D : ℝ) : ℝ :=
  (quantStep C sigma D) ^ 2 / 12

def unquantByzRisk (sigma alpha m f : ℝ) : ℝ :=
  sigma ^ 2 / (m - f) + alpha ^ 2 * sigma ^ 2

def jointByzCompRisk (C sigma D alpha m f : ℝ) : ℝ :=
  (sigma ^ 2 + quantVar C sigma D) / (m - f) + alpha ^ 2 * (sigma ^ 2 + quantVar C sigma D)

def camouflagedSqBias (f m kappa sigma : ℝ) : ℝ :=
  ((f / m) * kappa * sigma) ^ 2

def Goal : Prop :=
  (∀ C sigma D alpha m f : ℝ, 0 < D → 0 < m - f →
    jointByzCompRisk C sigma D alpha m f =
      unquantByzRisk sigma alpha m f * (1 + C ^ 2 / (3 * D ^ 2))) ∧
  (∀ C sigma D alpha m f : ℝ, 0 < D → 0 < m - f → C ^ 2 ≤ 3 * D ^ 2 →
    jointByzCompRisk C sigma D alpha m f ≤ 2 * unquantByzRisk sigma alpha m f) ∧
  (∀ D : ℝ, 7 ≤ D → (6 : ℝ) ^ 2 / (3 * D ^ 2) < 1 / 4) ∧
  (∀ vs vc vb : ℝ, 0 ≤ vs → 0 ≤ vc → 0 ≤ vb →
    max vs (max vc vb) ≤ vs + vc + vb ∧
    vs + vc + vb ≤ 3 * max vs (max vc vb) ∧
    vc + vb ≤ 2 * max vc vb) ∧
  (∀ f m kappa sigma : ℝ, 0 ≤ kappa → kappa ≤ 2 →
    camouflagedSqBias f m kappa sigma ≤ 4 * (f / m) ^ 2 * sigma ^ 2)

end
end Boundless.Problems.FL.ByzantineCompressionNoInteraction
