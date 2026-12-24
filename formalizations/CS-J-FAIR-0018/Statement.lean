import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem CS-J-FAIR-0018: Explicit Pareto Frontier for Calibration with Equalized Odds

Faithful Lean 4 v4.36.0 formalization of the binary classification accuracy,
within-group calibration balance condition, Kleinberg-Mullainathan-Raghavan /
Chouldechova impossibility theorem, k-group equalized-odds pooled collapse, and
explicit epsilon-equalized-odds Pareto accuracy frontier.

## References
- Jon Kleinberg, Sendhil Mullainathan, and Manish Raghavan,
  *Inherent Trade-Offs in the Fair Determination of Risk Scores*,
  ITCS 2017, arXiv:1609.05807.
- Distribution-Free Fairness Learning: a Lower-Bound Reference,
  arXiv:2410.16477.
-/

namespace Boundless.Curated.CS_J_FAIR_0018

open scoped BigOperators

/-- Within-group classification accuracy for base rate `q`, true positive rate `t`,
and false positive rate `f`: `P(Yhat = Y) = q * t + (1 - q) * (1 - f)`. -/
def groupAcc (q t f : ℝ) : ℝ :=
  q * t + (1 - q) * (1 - f)

/-- Within-group calibration balance condition `P(Yhat = 1) = P(Y = 1)`,
equivalently `q * (1 - t) = (1 - q) * f`. -/
def isCalibrated (q t f : ℝ) : Prop :=
  q * (1 - t) = (1 - q) * f

/-- Exact Pareto frontier characterization for within-group calibration with equalized odds:
1. Calibrated accuracy identities: `groupAcc q t f = 1 - 2 q (1 - t) = 1 - 2 (1 - q) f`.
2. KMR / Chouldechova incompatibility: for distinct base rates `q0 ≠ q1` with `t ≤ 1` and
   `0 ≤ f`, simultaneous within-group calibration and exact equalized odds hold iff
   `(t, f) = (1, 0)`.
3. k-group equalized-odds pooled collapse: for any convex group weights `∑ w_a = 1`,
   population accuracy equals `groupAcc (∑ w_a q_a) t f`.
4. Explicit epsilon-EO Pareto accuracy frontier: for `0 < q0 < q1 < 1` and calibrated
   group operating points `(t0, f0)`, `(t1, f1)` with `t1 - t0 ≤ eps` and `f1 - f0 ≤ eps`,
   `1 - t0 ≤ (1 - q0) * eps / (q1 - q0)` and
   `groupAcc q0 t0 f0 ≥ 1 - 2 * q0 * (1 - q0) * eps / (q1 - q0)`. -/
def OpenProblem : Prop :=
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

end Boundless.Curated.CS_J_FAIR_0018
