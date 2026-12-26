import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Plane
namespace Plane
def batch (j : ℕ) := (List.range 6).all fun i => check (6*j+i)
theorem group0 : batch 0 = true := by decide +kernel
theorem group1 : batch 1 = true := by decide +kernel
theorem group2 : batch 2 = true := by decide +kernel
theorem group3 : batch 3 = true := by decide +kernel
theorem group4 : batch 4 = true := by decide +kernel
theorem group5 : batch 5 = true := by decide +kernel
theorem group6 : batch 6 = true := by decide +kernel
theorem group7 : batch 7 = true := by decide +kernel
theorem group8 : batch 8 = true := by decide +kernel
theorem group9 : batch 9 = true := by decide +kernel
theorem group10 : batch 10 = true := by decide +kernel

theorem correct {k i : ℕ} (h : k < 66) (m : i < 1776) :
    (row k).testBit i = (Bank.column i).testBit k := by
  have b : ∀ j ∈ List.range 11, batch j = true := by
    rw [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide]
    intro j t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with t|t|t|t|t|t|t|t|t|t|t <;> subst j
    · exact group0
    · exact group1
    · exact group2
    · exact group3
    · exact group4
    · exact group5
    · exact group6
    · exact group7
    · exact group8
    · exact group9
    · exact group10

  have u := List.all_eq_true.mp (b (k/6) (List.mem_range.mpr (by omega))) (k%6)
    (List.mem_range.mpr (by omega))
  simp only [Nat.div_add_mod] at u
  exact lookup u m h
end Plane
