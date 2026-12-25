import Boundless.Problems.Curated.TwoSquaresShortInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MATH_NT_NUM_0053_Upper

open Boundless.Problems.Curated.TwoSquaresShortInterval

/-- Bambah-Chowla greedy upper bound for sums of two squares in short intervals. -/
private theorem solution_proof : Boundless.Problems.Curated.TwoSquaresShortInterval.Upper := by
  refine ⟨5, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hsqrtX_nn : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hsqrtX_sq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hX0
  have h1_le_sqrtX : 1 ≤ Real.sqrt X := by nlinarith
  set a : ℕ := Nat.floor (Real.sqrt X) with ha_def
  have ha_le : (a : ℝ) ≤ Real.sqrt X := Nat.floor_le hsqrtX_nn
  have ha_lt : Real.sqrt X < (a : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt X)
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have ha_sq_le : (a : ℝ) ^ 2 ≤ X := by nlinarith
  set r : ℝ := X - (a : ℝ) ^ 2 with hr_def
  have hr_nn : 0 ≤ r := by linarith
  have hr_le : r ≤ 4 * Real.sqrt X := by nlinarith
  have hsqrtr_nn : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hsqrtr_sq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr_nn
  set b : ℕ := Nat.floor (Real.sqrt r) with hb_def
  have hb_le : (b : ℝ) ≤ Real.sqrt r := Nat.floor_le hsqrtr_nn
  have hb_lt : Real.sqrt r < (b : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt r)
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb_sq_le : (b : ℝ) ^ 2 ≤ r := by nlinarith
  set q : ℝ := X ^ ((1 : ℝ) / 4) with hq_def
  have h1_le_q : 1 ≤ q := Real.one_le_rpow hX (by norm_num)
  have hq_nn : 0 ≤ q := by linarith
  have hq4 : q ^ 4 = X := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hX0]
    norm_num
  have hq2_eq : q ^ 2 = Real.sqrt X := by nlinarith
  have hsqrtr_le : Real.sqrt r ≤ 2 * q := by nlinarith
  refine ⟨a, b, ?_, ?_⟩
  · push_cast
    nlinarith
  · push_cast
    linarith

end MATH_NT_NUM_0053_Upper

theorem BR.solution : Boundless.Problems.Curated.TwoSquaresShortInterval.Upper :=
  MATH_NT_NUM_0053_Upper.solution_proof
