import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.LoadMasks
import ComparatorSolution.Last79
open Bank Packed Plane Rows
namespace SIMD

def actual (F : Family) (z i : ℕ) := i < 1776 ∧ column i ∈ F.image num ∧
  ∃ k ∈ keys, k &&& (b ||| z) = 0 ∧ testX a b z k (column i) = true

def state (F : Family) (z : ℕ) (K : List ℕ) (s : Load) :=
  ∀ i, actual F z i → column i ∉ K → slot s i (cost K (column i))

def start (z : ℕ) :=
  let B := tags b
  let D := tags z
  let S := sum B D
  let T := if tally 4 (b &&& z) = 2 then allow S (B.lo &&& D.lo) else S
  clear T (layers 66 0 (b &&& z)).one

variable {F : Family} {i z k x y : ℕ} {K : List ℕ} {s : Load}
theorem width : ∀ z ∈ Route.reps, z < 2^66 ∧ 1 ≤ tally 4 (b &&& z) := by decide +kernel

theorem narrow (i : ℕ) : column i < 2^66 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem zero (h : 1 ≤ tally 4 x) : x ≠ 0 := by
  rintro rfl
  simp [tally] at h

theorem unusable (m : i < 1776) (e : x < 2^66) (n : x &&& column i = 0) :
    (layers 66 0 x).one.testBit i = false := by
  have h := (Plane.full i m e).1
  apply Bool.eq_false_iff.mpr
  exact fun j => zero (h.mp j) n

theorem slotZero (h : slot s i 0) : s.lo.testBit i = true := by
  simpa [slot] using h

theorem init (w : z ∈ Route.reps) : state F z [b,z] (start z) := by
  rintro i ⟨m,_,k,_,_,h⟩ u
  obtain ⟨_,n,l,r,j,v⟩ := of_decide_eq_true h
  obtain ⟨t,e⟩ := width z w
  have B := tag m (show b < 2^66 by decide) l (by omega)
  have D := tag m t r (by omega)
  have f : cost [b,z] (column i) = tally 4 (b &&& column i)-1 + (tally 4 (z &&& column i)-1) := by
    have p : b ≠ z := (vetted _ w).2.2.symm
    have g : column i ≠ b := fun e => u (by simp [e])
    have q : column i ≠ z := fun e => u (by simp [e])
    rw [cost,List.dedup_cons_of_notMem (by simp [p])]
    simp [fee,g,q,Nat.and_comm (column i),zero l,zero r]
  rw [start,f]
  apply delete _ (unusable m (Nat.and_lt_two_pow b t) n)
  have H := plus B D (by omega)
  split
  next eq =>
    rw [show tally 4 (b &&& column i)-1=0 by omega] at B
    rw [show tally 4 (z &&& column i)-1=0 by omega] at D
    exact keep H (by rw [Nat.testBit_and,slotZero B,slotZero D];rfl)
  next => exact H
end SIMD
