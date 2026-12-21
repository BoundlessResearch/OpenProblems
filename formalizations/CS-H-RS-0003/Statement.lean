import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.RobustStats.RobustTestingSpectrum

open Real

def huberDensity (eps : ℝ) (q b : α → ℝ) (x : α) : ℝ :=
  (1 - eps) * q x + eps * b x

noncomputable def finiteTV {α : Type*} (s : Finset α) (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x ∈ s, |p x - q x|

def mixtureVariance (eps muQ sigmaSq mB vB : ℝ) : ℝ :=
  ((1 - eps) * (sigmaSq + muQ ^ 2) + eps * (vB + mB ^ 2)) -
    ((1 - eps) * muQ + eps * mB) ^ 2

noncomputable def deltaEffSq (Delta sigma eps : ℝ) : ℝ :=
  8 * sigma ^ 2 * (-Real.log ((1 - eps) * Real.exp (-(Delta ^ 2 / (8 * sigma ^ 2))) + eps))

def Goal : Prop :=
  (∀ (α : Type) (s : Finset α) (eps : ℝ), eps ≤ 1 → ∀ (q0 q1 b : α → ℝ),
    finiteTV s (huberDensity eps q0 b) (huberDensity eps q1 b) = (1 - eps) * finiteTV s q0 q1) ∧
  (∀ eps muQ sigmaSq mB vB : ℝ,
    mixtureVariance eps muQ sigmaSq mB vB =
      (1 - eps) * sigmaSq + eps * vB + eps * (1 - eps) * (muQ - mB) ^ 2) ∧
  (∀ Delta sigma : ℝ, sigma ≠ 0 → deltaEffSq Delta sigma 0 = Delta ^ 2) ∧
  (∀ Delta sigma eps : ℝ, 0 < Delta → 0 < sigma → 0 ≤ eps → eps < 1 →
    0 < deltaEffSq Delta sigma eps ∧
    1 / (1 - eps) ≤ Delta ^ 2 / deltaEffSq Delta sigma eps) ∧
  (∀ Delta sigma eps : ℝ, 0 < Delta → 0 < sigma → 0 < eps → eps < 1 →
    1 / (1 - eps) < Delta ^ 2 / deltaEffSq Delta sigma eps ∧
    deltaEffSq Delta sigma eps < 8 * sigma ^ 2 * Real.log (1 / eps))

end Boundless.Problems.RobustStats.RobustTestingSpectrum
