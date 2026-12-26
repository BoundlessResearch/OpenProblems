import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Transfer
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid Slice
namespace Transfer
def hits (f : Col → Label) (x : ℕ) := ∃ i, num (eqPairs (f i)) = x
def present (z : ℕ) := ∃ f, goodTable f ∧ hits f a ∧ hits f b ∧ hits f z

theorem existsThird (g : Goal) : ∃ z, testD a b z = true ∧ present z := by
  obtain ⟨P,i,j,k,h,r,s,_,_,_,u⟩ := catalogGoal.mp g
  obtain ⟨f,q,e⟩ := (reprIff _).mp h
  have z := (exactD u.1).mpr u
  rw [anchors.1,anchors.2] at z
  exact ⟨_,z,f,q,⟨i,by rw [e,r];exact anchors.1⟩,⟨j,by rw [e,s];exact anchors.2⟩,k,congrArg num (e k)⟩

def rename (p : Equiv.Perm Index) (f : Col → Label) := fun i => ren p (Equiv.refl Sym) (f i)
theorem take (p : Equiv.Perm Index) (s : E) {f : Col → Label} (t : hits f (code p s)) :
    hits (rename p f) (code id s) := by
  obtain ⟨i,e⟩ := t
  have r := inj (labels (f i)) (tiny p s) (e.trans (numeric p s).symm)
  have j : send p (eqPairs (rename p f i)) = send p (patt s) :=
    (renEdges p (Equiv.refl Sym) (f i)).trans r
  have k : eqPairs (rename p f i) = patt s := Finset.map_injective _ j
  exact ⟨i,(congrArg num k).trans (each s)⟩
end Transfer
