import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Packed
open Rows Finset
namespace Packed

theorem sub {X Y : Pattern} (h : small X) : small (X ∩ Y) :=
  Subset.trans inter_subset_left h

theorem inj {X Y : Pattern} (a : small X) (b : small Y) (e : num X = num Y) : X = Y := by
  have c : num (X ∩ Y) = num Y := by rw [← mask,e,Nat.and_self]
  let k := X.card + Y.card + 1
  have h := size (sub (Y:=Y) a) k
  have t := size a k
  rw [c,size b] at h
  rw [e,size b] at t
  unfold k at h t
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

def testD (a b d : ℕ) := decide
  (tally 3 (a &&& d) = 2 ∧ 1 ≤ tally 3 (b &&& d) ∧ tally 3 (b &&& d) ≤ 2 ∧
   a &&& b &&& d = 0)

def testX (a b d r v : ℕ) := decide
  (a &&& v = r ∧ b &&& d &&& v = 0 ∧ 1 ≤ tally 4 (b &&& v) ∧ 1 ≤ tally 4 (d &&& v) ∧
   tally 4 (b &&& v) + tally 4 (b &&& d) ≤ 3 ∧ tally 4 (d &&& v) + tally 4 (b &&& d) ≤ 3)

theorem exactD {D : Pattern} (m : D ∈ tiles 4 univ) :
    testD (num fixedA) (num fixedB) (num D) = true ↔ domainD D := by
  have a : small fixedA := labels first
  have b : small fixedB := labels second
  simp only [testD,decide_eq_true_eq,mask,size (sub a),size (sub b),null (sub (sub a)),
    domainD,m,true_and,disjoint_iff_inter_eq_empty]
  unfold fixedA fixedB
  by_cases t : eqPairs first ∩ eqPairs second ∩ D = ∅ <;> simp [t] <;> omega

theorem exactX {D X : Pattern} {R : Piece} (m : D ∈ tiles 4 univ)
    (u : X ∈ tiles 4 univ) (p : R ∈ cells D) :
    testX (num fixedA) (num fixedB) (num D) (num {R}) (num X) = true ↔ validAt D R X := by
  have a : small fixedA := labels first
  have b : small fixedB := labels second
  have z : small {R} := singleton_subset_iff.mpr (a (mem_sdiff.mp p).1)
  have e : num (fixedA ∩ X) = num {R} ↔ fixedA ∩ X = {R} :=
    ⟨inj (sub a) z,congrArg num⟩
  change R ∈ pos fixedA fixedB D at p
  simp only [testX,decide_eq_true_eq,mask,e,size (sub b),size (sub (tile m)),null (sub (sub b)),
    validAt,candidate,u,p,true_and,disjoint_iff_inter_eq_empty,inter_comm D fixedB]
  have s := Classical.em (fixedA ∩ X = {R})
  have t := Classical.em (fixedB ∩ D ∩ X = ∅)
  rcases s with s|s <;> rcases t with t|t <;> simp [s,t] <;> omega
end Packed
