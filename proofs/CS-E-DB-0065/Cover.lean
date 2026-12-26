import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.GridWalk
import ComparatorSolution.Block
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Slice
def a : ℕ := 55358246671311987207
def b : ℕ := 10380939536443212289
def d : ℕ := 342344103676084488
def bin (r : ℕ) : List ℕ :=
  if r = 8192 then Block.left else
  if r = 34359738368 then Block.right else
  if r = 2 then (Block.rems[0]?).getD [] else
  if r = 4 then (Block.rems[1]?).getD [] else
  if r = 16384 then (Block.rems[2]?).getD [] else
  if r = 134217728 then (Block.rems[3]?).getD [] else
  if r = 18446744073709551616 then (Block.rems[4]?).getD [] else
  if r = 36893488147419103232 then (Block.rems[5]?).getD [] else
  []
def keys : List ℕ := [8192, 34359738368, 2, 4, 16384, 134217728, 18446744073709551616, 36893488147419103232]
def check (x : ℕ) :=
  let r := a &&& x
  !(keys.contains r) || !testX a b d r x || (bin r).contains x
def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then walk check 3 (rest t i j) (0 ||| triple 0 i j) else true
theorem combine (h : ∀ i ∈ (List.finRange 12).tail, stage i = true) : covers check = true :=
  List.all_eq_true.mpr h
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

theorem complete : Grid.covers check = true := by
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

end Slice
