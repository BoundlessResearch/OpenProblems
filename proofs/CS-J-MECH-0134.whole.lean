import Boundless.Problems.Curated.CsJMech0111AreWeightedEnvyFreeabilityAndMathrmWe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# CS-J-MECH-0134: weighted envy-freeability and WEF(1,1) are incompatible for three agents

We refute the target statement with an explicit instance with three agents and two goods.

* Entitlements: `w = (3, 1, 2)`.
* Valuations: agent `i` values each of the two goods at `i + 1`, so the values are 1, 2, 3.

Write `s_i` for the number of goods held by agent `i` and `r_i = s_i / w_i`. For two agents
`i, j` with `v_i < v_j`, the two weighted envy-freeness inequalities with subsidies add up to
`(v_j - v_i) * (r_j - r_i) ≥ 0`, which is a 2-cycle in the weighted envy graph. So a WEF-able
allocation needs `r_2 ≥ r_1 ≥ r_0`. With two goods, only "agent 2 takes both goods" satisfies
this, and that allocation is not WEF(1,1): agent 0 has weight 3 and nothing, agent 2 has weight 2
and two goods, and moving one good still leaves `(0 + 1) / 3 < (2 - 1) / 2`.

Each of the nine allocations is ruled out below, either by a 2-cycle of the subsidy inequalities
(`linarith`) or by the failing WEF(1,1) pair `(0, 2)`.
-/

open Boundless.Problems.Curated.WeightedEnvyFreeWEF11

namespace BR.WEF11Counterexample

/-- Three agents with entitlements `(3, 1, 2)`; agent `i` values each of two goods at `i + 1`. -/
noncomputable def inst : WeightedFairDivInstance 3 2 where
  weights := ![3, 1, 2]
  weights_pos := by
    intro i
    fin_cases i <;> norm_num
  val := fun i _ => ((i : ℕ) : ℝ) + 1
  val_nonneg := by
    intro i _
    positivity

lemma bundleVal_two (v : Fin 2 → ℝ) (alloc : Fin 2 → Fin 3) (o : Fin 3) :
    bundleVal v alloc o =
      (if alloc 0 = o then v 0 else 0) + (if alloc 1 = o then v 1 else 0) := by
  have h : List.finRange 2 = [0, 1] := by decide
  unfold bundleVal
  rw [h]
  simp only [List.foldl_cons, List.foldl_nil]
  split_ifs <;> ring

lemma weights_eq : inst.weights = ![3, 1, 2] := rfl

lemma val_eq (i : Fin 3) (g : Fin 2) : inst.val i g = ((i : ℕ) : ℝ) + 1 := rfl

/-- No allocation of the instance is both WEF-able and WEF(1,1). -/
theorem no_good_allocation (alloc : Fin 2 → Fin 3) :
    ¬ (IsWEFable inst alloc ∧ IsWEF11 inst alloc) := by
  rintro ⟨⟨p, _, hw⟩, h11⟩
  have e01 := hw 0 1
  have e10 := hw 1 0
  have e12 := hw 1 2
  have e21 := hw 2 1
  have f02 := h11 0 2
  simp only [bundleVal_two, weights_eq, val_eq] at e01 e10 e12 e21 f02
  obtain ⟨a, ha⟩ : ∃ a, alloc 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, alloc 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at e01 e10 e12 e21
  fin_cases a <;> fin_cases b <;> simp at e01 e10 e12 e21 <;> norm_num at e01 e10 e12 e21 <;>
    first
    | linarith
    | (simp only [Fin.exists_fin_two, ha, hb] at f02
       norm_num at f02)

end BR.WEF11Counterexample

theorem BR.solution : ¬ (Boundless.Problems.Curated.WeightedEnvyFreeWEF11.Goal) := by
  intro h
  obtain ⟨alloc, hwef, h11⟩ :=
    h 3 2 (le_refl 3) (by norm_num) BR.WEF11Counterexample.inst
  exact BR.WEF11Counterexample.no_good_allocation alloc ⟨hwef, h11⟩

