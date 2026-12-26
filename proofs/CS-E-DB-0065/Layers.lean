import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.AuditBitsProof
open Packed Bank
namespace Plane
structure Masks where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def add (s : Masks) (b : ℕ) : Masks :=
  ⟨s.one ||| b,s.two ||| (s.one &&& b),s.three ||| (s.two &&& b),s.four ||| (s.three &&& b)⟩
def layers : ℕ → ℕ → ℕ → Masks
  | 0,_,_ => ⟨0,0,0,0⟩
  | k+1,j,x =>
    let s := layers k (j+1) (x/2)
    if x%2=1 then add s (row j) else s
def describes (s : Masks) (i v : ℕ) :=
  (s.one.testBit i = true ↔ 1 ≤ v) ∧ (s.two.testBit i = true ↔ 2 ≤ v) ∧
  (s.three.testBit i = true ↔ 3 ≤ v) ∧ (s.four.testBit i = true ↔ 4 ≤ v)
variable {i v k j x y : ℕ} {s : Masks}
theorem bump (h : describes s i v) (b : ℕ) :
    describes (add s b) i (if b.testBit i then v+1 else v) := by
  obtain ⟨r,t,u,w⟩ := h
  simp only [describes,add,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,r,t,u,w]
  split <;> simp_all; omega

theorem clip (k a : ℕ) : tally k a = min k (tally (k+1) a) := by
  induction k generalizing a with
  | zero => simp [tally]
  | succ k ih =>
    by_cases z : a = 0
    · simp [z,tally]
    conv => lhs; rw [tally,ite_eq_right z]
    conv => rhs; arg 2; rw [tally,ite_eq_right z]
    have := ih (trim a)
    omega

theorem half (x y : ℕ) :
    tally 4 (x &&& y) =
      if x%2=1 ∧ y%2=1 then min 3 (tally 4 (x/2 &&& y/2))+1 else tally 4 (x/2 &&& y/2) := by
  simp only [← Nat.and_div_two,← Nat.and_mod_two_eq_one]
  generalize x &&& y = z
  split
  next h =>
    have e := odd 3 (z/2)
    rw [show 2*(z/2)+1=z by omega,clip 3] at e
    exact e
  next h =>
    have e := even 4 (z/2)
    rw [show 2*(z/2)=z by omega] at e
    exact e

theorem levels (m : i < 1776) (t : k+j ≤ 66) (e : x < 2^k) :
    describes (layers k j x) i (tally 4 (x &&& (column i >>> j))) := by
  induction k generalizing j x with
  | zero =>
    simp only [pow_zero] at e
    have : x=0 := by omega
    simp [this,describes,layers,tally]
  | succ k ih =>
    rw [pow_succ] at e
    have z := ih (x:=x/2) (j:=j+1) (by omega) (by omega)
    rw [Nat.shiftRight_add,Nat.shiftRight_one] at z
    rw [layers,half]
    split
    next lo =>
      have l := bump z (row j)
      have g := correct (k:=j) (by omega) m
      rw [← show (column i >>> j).testBit 0 = (column i).testBit j by
        rw [Nat.testBit_shiftRight,Nat.add_zero],Nat.testBit_zero] at g
      rw [g] at l
      simp only [lo,true_and,decide_eq_true_eq] at l ⊢
      unfold describes
      rw [l.1,l.2.1,l.2.2.1,l.2.2.2]
      split <;> omega
    next lo => simpa only [lo,false_and,ite_false] using z

theorem full {x : ℕ} (i : ℕ) (hi : i < 1776) (e : x < 2^66) :
    describes (layers 66 0 x) i (tally 4 (x &&& column i)) := by
  simpa using levels hi (k:=66) (j:=0) (by decide) e
end Plane
