import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.BranchSix
open Packed Plane Bank SIMD
namespace Sparse
variable {i j x n : ℕ}
theorem dropBit (e : x.testBit j = true) :
    tally 4 x = min 3 (tally 4 (x ^^^ 2^j)) + 1 := by
  induction j generalizing x with
  | zero =>
    have h := Nat.testBit_xor (x:=x) (y:=2^0) (i:=0)
    rw [e,Nat.testBit_two_pow_self] at h
    rw [Nat.testBit_zero,decide_eq_true_eq] at e
    rw [Nat.testBit_zero] at h
    have q : (x ^^^ 2^0) / 2 = x/2 := by rw [Nat.xor_div_two];simp
    have r : (x ^^^ 2^0)%2 ≠ 1 := by simpa using h
    rw [show x ^^^ 2^0 = 2*(x/2) by omega,even,← clip]
    have t := odd 3 (x/2)
    rwa [show 2*(x/2)+1=x by omega] at t
  | succ j ih =>
    rw [Nat.testBit_succ] at e
    have t := ih e
    have h := Nat.testBit_xor (x:=x) (y:=2^(j+1)) (i:=0)
    rw [Nat.testBit_two_pow_of_ne (by omega),Bool.xor_false,Nat.testBit_zero,Nat.testBit_zero] at h
    have q : (x ^^^ 2^(j+1))/2 = x/2 ^^^ 2^j := by
      rw [Nat.xor_div_two,pow_succ,Nat.mul_div_cancel _ (by decide)]
    have z := half x x
    have l := half (x ^^^ 2^(j+1)) (x ^^^ 2^(j+1))
    simp only [Nat.and_self,q,and_self] at z l
    simp only [decide_eq_decide] at h
    split_ifs at z l <;> omega

def pack : ℕ → ℕ → Masks
  | 0,x => if x = 0 then ⟨0,0,0,0⟩ else layers 66 0 x
  | n+1,x =>
    if x = 0 then ⟨0,0,0,0⟩ else
    add (pack n (x ^^^ 2^x.log2)) (row x.log2)

theorem describe (m : i < 1776) (e : x < 2^66) :
    describes (pack n x) i (tally 4 (x &&& column i)) := by
  induction n generalizing x with
  | zero =>
    rw [pack]
    split
    next h => simp [describes,h,tally]
    next => exact Plane.full i m e
  | succ n ih =>
    rw [pack]
    split
    next h => simp [describes,h,tally]
    next h =>
      have j := (Nat.log2_lt h).mpr e
      have t := bump (ih (Nat.xor_lt_two_pow e (Nat.pow_lt_pow_right (by decide) j))) (row x.log2)
      rw [correct j m,Nat.and_xor_distrib_right] at t
      cases b : (column i).testBit x.log2
      · rw [b,absent b,Nat.xor_zero] at t
        exact t
      · have u : 2^x.log2 &&& column i = 2^x.log2 := by
          apply Nat.eq_of_testBit_eq
          intro r
          by_cases f : x.log2 = r
          · subst r; simp [Nat.testBit_and,b]
          simp [Nat.testBit_and,f]
        simp only [b,u,↓reduceIte] at t
        rw [dropBit (j:=x.log2) (by rw [Nat.testBit_and,Nat.testBit_log2 h,b];rfl)]
        unfold describes at t ⊢
        rw [t.1,t.2.1,t.2.2.1,t.2.2.2]
        omega
end Sparse
