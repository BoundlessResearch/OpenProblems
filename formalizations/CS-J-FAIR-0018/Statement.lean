import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Fairness.CalibrationEqualizedOddsFrontier

open scoped BigOperators

def groupAcc (q t f : ℝ) : ℝ :=
  q * t + (1 - q) * (1 - f)

def isCalibrated (q t f : ℝ) : Prop :=
  q * (1 - t) = (1 - q) * f

def Goal : Prop :=
  (∀ q t f : ℝ, isCalibrated q t f →
    groupAcc q t f = 1 - 2 * q * (1 - t) ∧ groupAcc q t f = 1 - 2 * (1 - q) * f) ∧
  (∀ q0 q1 t f : ℝ, q0 ≠ q1 → t ≤ 1 → 0 ≤ f →
    ((isCalibrated q0 t f ∧ isCalibrated q1 t f) ↔ (t = 1 ∧ f = 0))) ∧
  (∀ (k : ℕ) (w q : Fin (k + 1) → ℝ) (t f : ℝ), (∑ a, w a = 1) →
    ∑ a, w a * groupAcc (q a) t f = groupAcc (∑ a, w a * q a) t f) ∧
  (∀ q0 q1 t0 f0 t1 f1 eps : ℝ,
    0 < q0 → q0 < q1 → q1 < 1 →
    isCalibrated q0 t0 f0 → isCalibrated q1 t1 f1 →
    t1 - t0 ≤ eps → f1 - f0 ≤ eps →
    1 - t0 ≤ (1 - q0) * eps / (q1 - q0) ∧
    1 - 2 * q0 * (1 - q0) * eps / (q1 - q0) ≤ groupAcc q0 t0 f0)

end Boundless.Problems.Fairness.CalibrationEqualizedOddsFrontier
