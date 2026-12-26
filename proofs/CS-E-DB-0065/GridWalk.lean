import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Trio
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
abbrev Free := List Index
def rest (L : Free) (i j : Index) := L.filter fun t => t != i && t != j

def walk (p : ℕ → Bool) : ℕ → Free → ℕ → Bool
  | 0,_,x => p x
  | _+1,[],_ => true
  | k+1,z::L,x => L.all fun i => L.all fun j =>
      if i < j then walk p k (rest L i j) (x ||| triple z i j) else true

variable {p : ℕ → Bool} {S : Piece} {L : Free} {k x : ℕ} {X : Pattern}

theorem descend (e : walk p k L x = true) (c : ∀ y, y ∈ S ↔ y ∈ L)
    (a : L.Pairwise (· < ·)) (h : X ∈ tiles k S) : p (x ||| num X) = true := by
  induction k generalizing S L x X with
  | zero =>
    rw [tiles] at h
    split at h
    · simp only [List.mem_singleton] at h
      rw [h,empty,Nat.or_zero]
      exact e
    · simp at h
  | succ k ih =>
    rw [tiles] at h
    split at h
    next g =>
      cases L with
      | nil =>
        obtain ⟨z,u⟩ := g
        exact False.elim (List.not_mem_nil ((c z).mp u))
      | cons z L =>
        obtain ⟨b,d⟩ := List.pairwise_cons.mp a
        have r : S.min' g = z := by
          refine (min'_eq_iff S g z).mpr ⟨(c z).mpr (by simp),?_⟩
          intro y hy
          rcases List.mem_cons.mp ((c y).mp hy) with rfl|t
          · exact le_rfl
          exact (b y t).le
        rw [r] at h
        obtain ⟨A,o,q⟩ := List.mem_flatMap.mp h
        simp only [options,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
          decide_eq_true_eq] at o
        obtain ⟨i,j,⟨fi,fj,zi,zj,ij⟩,rfl⟩ := o
        obtain ⟨T,t,rfl⟩ := List.mem_map.mp q
        have il := (List.mem_cons.mp ((c i).mp fi)).resolve_left zi.symm
        have jl := (List.mem_cons.mp ((c j).mp fj)).resolve_left zj.symm
        rw [walk] at e
        have ee := List.all_eq_true.mp (List.all_eq_true.mp e i il) j jl
        rw [ite_eq_left ij] at ee
        rw [← unionNum,three z i j (b i il) ij,← Nat.or_assoc]
        refine ih ee ?_ (d.filter _) t
        intro y
        by_cases h : y = z
        · subst y
          have n : z ∉ L := fun l => (b z l).false
          simp [rest,n]
        simp [rest,c,h]
    next => simp at h

def covers (p : ℕ → Bool) := walk p 4 (List.finRange 12) 0

theorem covered (e : covers p = true) (h : X ∈ tiles 4 univ) : p (num X) = true := by
  have t := descend (k:=4) (x:=0) (L:=List.finRange 12) e (fun y => by simp)
    (List.sortedLT_finRange 12).pairwise h
  simpa using t
end Grid
