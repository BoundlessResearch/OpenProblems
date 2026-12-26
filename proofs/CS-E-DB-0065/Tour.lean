import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Advance
open Bank Packed Plane Rows
namespace SIMD

def visit (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,m,q =>
    if m = 0 then q else
    visit f k (m ^^^ (2^m.log2)) (f m.log2 q)

def tour (z : ℕ) : ℕ → ℕ → Load → ℕ → ℕ
  | 0,_,_,_ => 0
  | n+1,U,s,q =>
    let r := q%128
    if r < 66 ∧ 2^r ∈ keys ∧ U.testBit r = false then
      visit (fun i => tour z n (U ||| column i) (step z s i)) 200
        (row r &&& cover s) (q/128)
    else 0
def checkTree (z q : ℕ) := tour z 8 (b ||| z) (start z) q

variable {f : ℕ → ℕ → ℕ} {m i r q k z U : ℕ}
theorem nullPlan (f : ℕ → ℕ → ℕ) (h : ∀ i, f i 0 = 0) (n t : ℕ) : visit f n t 0 = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [visit]
    split
    · rfl
    rw [h];exact ih _

theorem selected (u : ∀ i, f i 0 = 0) (a : visit f k m q ≠ 0) (h : m.testBit i = true) :
    ∃ p, f i p ≠ 0 := by
  induction k generalizing m q with
  | zero => exact False.elim (a rfl)
  | succ k ih =>
    rw [visit] at a
    split at a
    next t => simp [t] at h
    next =>
      by_cases e : m.log2 = i
      · subst i
        refine ⟨q,fun he => a ?_⟩
        rw [he,nullPlan f u]
      exact ih a (by rw [Nat.testBit_xor,Nat.testBit_two_pow,h,decide_eq_false e];rfl)
end SIMD
