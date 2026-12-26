import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Anchors
import ComparatorSolution.NatTools

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

def forkAt (C : Finset Word) (i j k : Col) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ overlap C i j = 2 ∧ overlap C i k = 2

theorem budget (h : IsArmstrong C) (m : C.card = 12) (i : Col) (S : Finset Col) :
    (∑ j ∈ S, extra C i j) ≤ 2 := by
  rw [← extraSum h m i]
  exact sum_le_sum_of_subset (subset_univ S)

theorem extremal (g : Goal) (rank : Finset Word → Col → Col → Col → ℕ) :
    ∃ C : Finset Word, IsArmstrong C ∧ C.card = 12 ∧
      ∃ a b d, forkAt C a b d ∧
      (∀ i j k, forkAt C i j k → rank C a b d ≤ rank C i j k) ∧
      (∀ j : Col, j ≠ a → j ≠ b → j ≠ d →
        overlap C a j = 1 ∧
        (overlap C b j = 2 → rank C a b d ≤ rank C b a j) ∧
        (overlap C d j = 2 → rank C a b d ≤ rank C d a j)) := by
  classical
  obtain ⟨C,h,m⟩ := reduction.mp g
  obtain ⟨a,b,c,ab,ac,bc,u,v,_⟩ := anchors h m
  let P := fun n => ∃ i j k, forkAt C i j k ∧ rank C i j k = n
  have hp : ∃ n, P n := ⟨_,a,b,c,⟨ab,ac,bc,u,v⟩,rfl⟩
  obtain ⟨x,y,z,f,e⟩ := Nat.find_spec hp
  have least (i j k) (t : forkAt C i j k) : rank C x y z ≤ rank C i j k := by
    rw [e]
    exact Nat.find_min' hp ⟨i,j,k,t,rfl⟩
  refine ⟨C,h,m,x,y,z,f,least,?_⟩
  obtain ⟨xy,xz,yz,s,t⟩ := f
  intro j jx jy jz
  have bd := budget h m x {y,z,j}
  have a1 : extra C x y = 1 := by simp [extra,xy.symm,s]
  have a2 : extra C x z = 1 := by simp [extra,xz.symm,t]
  simp [yz,jy.symm,jz.symm,a1,a2] at bd
  have pos := positive h jx.symm
  rw [extra,ite_eq_right jx] at bd
  have symm (i k) : overlap C i k = overlap C k i := by rw [overlap,inter_comm,overlap]
  exact ⟨by omega, fun d => least y x j ⟨xy.symm,jy.symm,jx.symm,(symm y x).trans s,d⟩,
    fun d => least z x j ⟨xz.symm,jz.symm,jx.symm,(symm z x).trans t,d⟩⟩

theorem window (h : IsArmstrong C) (m : C.card = 12) (i : Col) (S : Finset Col)
    (j : Col) (hj : j ∈ S) (L H : Col → ℕ)
    (lo : ∀ k ∈ S.erase j, L k ≤ extra C i k)
    (hi : ∀ k ∈ S.erase j, extra C i k ≤ H k) :
    (∑ k ∈ Sᶜ, extra C i k) + extra C i j + (∑ k ∈ S.erase j, L k) ≤ 2 ∧
    2 ≤ (∑ k ∈ Sᶜ, extra C i k) + extra C i j + (∑ k ∈ S.erase j, H k) := by
  have e := sum_add_sum_compl S (extra C i)
  rw [extraSum h m, ← sum_erase_add S _ hj] at e
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  omega

theorem available (h : IsArmstrong C) (m : C.card = 12) (i : Col)
    (S : Finset Col) (j : Col) (hj : j ∉ S) (ne : i ≠ j) :
    (∑ k ∈ S, extra C i k) + overlap C i j ≤ 3 := by
  have w := budget h m i (insert j S)
  rw [sum_insert hj,extra,ite_eq_right ne.symm] at w
  omega

theorem needsNeighbor (h : IsArmstrong C) (m : C.card = 12) (x y z : Col)
    (f : forkAt C x y z) (low : overlap C y z = 1) :
    ∃ j, j ≠ x ∧ j ≠ y ∧ j ≠ z ∧ forkAt C y x j := by
  obtain ⟨xy,_,yz,d,_⟩ := f
  have u : overlap C y x = 2 := by rw [overlap, inter_comm];exact d
  have k := rest h m xy.symm u
  obtain ⟨j,hj,n⟩ := exists_ne_zero_of_sum_ne_zero (by rw [k]; decide :
    ∑ j ∈ (univ.erase y).erase x, extra C y j ≠ 0)
  have jx := (mem_erase.mp hj).1
  have jy := (mem_erase.mp (mem_erase.mp hj).2).1
  have pos := single_le_sum (f:=extra C y) (fun _ _ => Nat.zero_le _) hj
  rw [k] at pos
  rw [extra,ite_eq_right jy] at n pos
  have v : overlap C y j = 2 := by omega
  have jz : j ≠ z := by rintro rfl; omega
  exact ⟨j,jx,jy,jz,xy.symm,jy.symm,jx.symm,u,v⟩
end Rows
