import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Scan
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Bank
variable {D X : Pattern} {R : Piece} {k z : ℕ}

theorem entry (u : domainD D) (h : validAt D R X) : eligible (num X) = true := by
  have left : small fixedA := labels first
  have right : small fixedB := labels second
  obtain ⟨_,e,r,_,w,_,t,_⟩ := h
  have n : fixedA ∩ fixedB ∩ X = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨j,l⟩ := mem_inter.mp hy
    obtain ⟨m,o⟩ := mem_inter.mp j
    have g : y = R := mem_singleton.mp (e ▸ (mem_inter.mpr ⟨m,l⟩ : y ∈ fixedA ∩ X))
    exact (mem_sdiff.mp r).2 (mem_union_left _ (g ▸ o))
  have v : 1 ≤ (fixedB ∩ D).card := u.2.2.1
  have aa : a = num fixedA := anchors.1.symm
  have bb : b = num fixedB := anchors.2.symm
  rw [eligible,decide_eq_true_eq,aa,bb,mask,mask,mask,mask,size (sub left),size (sub right),null (sub (sub left))]
  rw [e,card_singleton]
  exact ⟨rfl,n,by omega,by omega⟩

def keys : List ℕ := [2,4,8192,16384,134217728,17179869184,34359738368,18014398509481984,
  18446744073709551616,36893488147419103232]

theorem rowKeys : ∀ r ∈ keys, ∃ S ∈ fixedA, num {S} = r ∧ r ≠ 0 := by decide +kernel

theorem position (e : num D = z) (h : k ∈ keys) (y : k &&& (b ||| z) = 0) :
    ∃ S ∈ cells D, num {S} = k := by
  obtain ⟨S,m,t,n⟩ := rowKeys k h
  refine ⟨S,mem_sdiff.mpr ⟨m,?_⟩,t⟩
  intro l
  have r : ({S} : Pattern) ∩ (fixedB ∪ D) = {S} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr l)
  have u := mask {S} (fixedB ∪ D)
  rw [r,← unionNum,anchors.2,e,t] at u
  exact n (u.symm.trans y)

def full (z : ℕ) (F : Family) := ∀ k ∈ keys, k &&& (b ||| z) = 0 →
  ∃ i, i < 1776 ∧ testX a b z k (column i) = true ∧ column i ∈ F.image num

theorem stock (m : domainD D) (e : num D = z) {P : Col → Pattern}
    (u : ∀ S ∈ cells D, ∃ l, validAt D S (P l)) : full z (univ.image P) := by
  intro k h y
  obtain ⟨S,r,w⟩ := position e h y
  obtain ⟨l,g⟩ := u S r
  obtain ⟨t,j⟩ := inside g.1 (entry m g)
  refine ⟨_,t,?_,?_⟩
  · have x := (exactX m.1 g.1 r).mpr g
    rw [anchors.1,anchors.2,e,w] at x
    rw [j]
    exact x
  rw [j]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ l))
end Bank
