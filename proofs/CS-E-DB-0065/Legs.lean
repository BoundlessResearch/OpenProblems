import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Route
open Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Route
theorem line1 : stage 1 = true := by decide +kernel
theorem line2 : stage 2 = true := by decide +kernel
theorem line3 : stage 3 = true := by decide +kernel
theorem line4 : stage 4 = true := by decide +kernel
theorem line5 : stage 5 = true := by decide +kernel
theorem line6 : stage 6 = true := by decide +kernel
theorem line7 : stage 7 = true := by decide +kernel
theorem line8 : stage 8 = true := by decide +kernel
theorem line9 : stage 9 = true := by decide +kernel
theorem line10 : stage 10 = true := by decide +kernel
theorem line11 : stage 11 = true := by decide +kernel

theorem verified : Grid.covers gate = true := by
  apply combine
  rw [show (List.finRange 12).tail = [1,2,3,4,5,6,7,8,9,10,11] by decide]
  intro i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst i
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11

theorem narrowed (g : Goal) : ∃ w ∈ reps, w ≠ Slice.d ∧ Transfer.present w :=
  reduce verified g
end Route
