import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Band
import ComparatorSolution.Six
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Bank Packed
namespace Six
def S0 : Finset Index := {0,1,2,6,7,8}
def test (x : ℕ) := tally 5 (x &&& 0xc78e38007)
theorem key : S0.card = 6 ∧ num (S0.powersetCard 2) = 0xc78e38007 ∧
    charge S0 fixedA = 6 ∧ charge S0 fixedB = 4 := by decide +kernel

theorem length {X : Pattern} (t : X ∈ tiles 4 univ) :
    test (num X) = min 5 (charge S0 X) := by
  rw [test,← key.2.1,mask,size (sub (tile t))]
  rfl

def shallow := Band.hard.filter fun z => test z == 4
def deep := Band.hard.filter fun z => test z != 4
theorem counts : shallow.length = 13 ∧ deep.length = 45 := by decide +kernel

theorem restriction {P : Col → Pattern} (h : feasible P) {i j k : Col}
    (r : P i = fixedA) (s : P j = fixedB) (u : num (P k) ∈ shallow)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {l : Col} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    test (num (P l)) = 2 := by
  have v := beq_iff_eq.mp (List.mem_filter.mp u).2
  rw [length (h.1 k)] at v
  have t : score S0 (P k) = 2 := by unfold score;omega
  have e : ∑ m ∈ ({i,j,k} : Finset Col), score S0 (P m) = 8 := by
    rw [sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton,t,r,s,
      score,score,key.2.2.1,key.2.2.2]
    decide
  rw [length (h.1 l),saturated key.1 h _ e (by simp [li,lj,lk])]
  decide
end Six
