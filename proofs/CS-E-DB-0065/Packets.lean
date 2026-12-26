import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SparseFull
namespace Sparse
def result (z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i,q)::xs => if branch z i q = 1 then 2^i ||| result z xs else 0

theorem empty (z : ℕ) : covered z 0 := by simp [covered]
theorem validResult {z : ℕ} (xs : List (ℕ × ℕ)) : covered z (result z xs) := by
  induction xs with
  | nil => exact empty _
  | cons x xs ih =>
    obtain ⟨i,q⟩ := x
    rw [result]
    split
    next h => exact join (leaf h) ih
    next => exact empty _

theorem checked {z m : ℕ} {xs : List (ℕ × ℕ)} (e : result z xs = m) : covered z m :=
  e ▸ validResult xs
end Sparse
