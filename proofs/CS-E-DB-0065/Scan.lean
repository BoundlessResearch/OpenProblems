import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Bank
import ComparatorSolution.Route
open Rows Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Combined
def test (x : ℕ) := Bank.safe x && Route.gate x

def endScan (z : Index) (x : ℕ) : Free → Bool
  | [i,j] => decide (i<j) && test (x ||| triple z i j)
  | _ => false

def scan : ℕ → Free → ℕ → Bool
  | 0,_,x => test x
  | _+1,[],_ => true
  | k+1,z::L,x =>
    if k=0 then endScan z x L
    else L.all fun i => L.all fun j =>
      if i < j then scan k (rest L i j) (x ||| triple z i j) else true

theorem implies {p : ℕ → Bool} (h : ∀ x, test x = true → p x = true)
    (k : ℕ) (L : Free) (x : ℕ) (m : scan k L x = true) : walk p k L x = true := by
  induction k generalizing L x with
  | zero => exact h _ m
  | succ k ih =>
    cases L with
    | nil => rfl
    | cons z L =>
      rw [walk]
      rw [scan] at m
      split at m
      next e =>
        subst k
        unfold endScan at m
        split at m
        next i j =>
          obtain ⟨l,u⟩ := (iff_of_eq (Bool.and_eq_true _ _)).mp m
          have b := of_decide_eq_true l
          simp [b,not_lt.mpr b.le,walk,h _ u]
        next => contradiction
      next =>
        apply List.all_eq_true.mpr
        intro i a
        apply List.all_eq_true.mpr
        intro j b
        have v := List.all_eq_true.mp (List.all_eq_true.mp m i a) j b
        split
        next n => exact ih _ _ (by simpa [n] using v)
        next => rfl

def stage (i : Index) :=
  let t := (List.finRange 12).tail
  t.all fun j => if i < j then scan 3 (rest t i j) (0 ||| triple 0 i j) else true
theorem join (s : ∀ i ∈ (List.finRange 12).tail, stage i = true) :
    covers Bank.safe = true ∧ covers Route.gate = true := by
  have J : scan 4 (List.finRange 12) 0 = true := List.all_eq_true.mpr s
  exact ⟨implies (fun _ e => ((iff_of_eq (Bool.and_eq_true _ _)).mp e).1) _ _ _ J,
    implies (fun _ e => ((iff_of_eq (Bool.and_eq_true _ _)).mp e).2) _ _ _ J⟩

end Combined


open Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Combined
set_option maxHeartbeats 4000000
theorem block1 : stage 1 = true := by decide +kernel
theorem block2 : stage 2 = true := by decide +kernel
theorem block3 : stage 3 = true := by decide +kernel
theorem block4 : stage 4 = true := by decide +kernel
theorem block5 : stage 5 = true := by decide +kernel
theorem block6 : stage 6 = true := by decide +kernel
theorem block7 : stage 7 = true := by decide +kernel
theorem block8 : stage 8 = true := by decide +kernel
theorem block9 : stage 9 = true := by decide +kernel
theorem block10 : stage 10 = true := by decide +kernel
theorem block11 : stage 11 = true := by decide +kernel
theorem full : Grid.covers Bank.safe = true ∧ Grid.covers Route.gate = true := by
  apply Combined.join
  rw [show (List.finRange 12).tail = [1,2,3,4,5,6,7,8,9,10,11] by decide]
  intro i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst i
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
end Combined

namespace Bank
theorem verified : Grid.covers safe = true := Combined.full.1

theorem inside {T : Rows.Pattern} (m : T ∈ Rows.tiles 4 Finset.univ)
    (e : eligible (Packed.num T) = true) :
    lookup (Packed.num T) < 1776 ∧ column (lookup (Packed.num T)) = Packed.num T := by
  have g := Grid.covered verified m
  simpa only [safe,e,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using g
end Bank
