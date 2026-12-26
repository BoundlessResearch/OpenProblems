import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Root
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

theorem twoDebits (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (i j k : Col) (nj : j ∉ S) (nk : k ∉ S) (jk : j ≠ k) :
    (∑ x ∈ S, extra C i x) + extra C i j + extra C i k ≤ 2 := by
  have v := budget h m i (insert j (insert k S))
  rw [sum_insert (by simp [jk,nj]),sum_insert nk] at v
  omega

theorem threeWindow (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (a i j k : Col) (ni : i ∉ S) (nj : j ∉ S) (nk : k ∉ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (L H : Col → ℕ)
    (l : ∀ x ∈ (insert i (insert j (insert k S)))ᶜ, L x ≤ extra C a x)
    (u : ∀ x ∈ (insert i (insert j (insert k S)))ᶜ, extra C a x ≤ H x) :
    let R := (insert i (insert j (insert k S)))ᶜ
    let v := (∑ x ∈ S, extra C a x) + extra C a i + extra C a j + extra C a k
    v + (∑ x ∈ R, L x) ≤ 2 ∧ 2 ≤ v + (∑ x ∈ R, H x) := by
  dsimp only
  have z := sum_add_sum_compl (insert i (insert j (insert k S))) (extra C a)
  rw [extraSum h m,sum_insert (by simp [ij,ik,ni]),sum_insert (by simp [jk,nj]),
    sum_insert nk] at z
  have := sum_le_sum l
  have up := sum_le_sum u
  omega

def pairOK (C : Finset Word) (S : Finset Col) (i j : Col) :=
  1 ≤ overlap C i j ∧ ∀ x ∈ S, Disjoint (edges C i ∩ edges C j) (edges C x)

theorem meetFree (h : IsArmstrong C) (S : Finset Col) (i j : Col)
    (ni : i ∉ S) (nj : j ∉ S) (ij : i ≠ j) : pairOK C S i j := by
  refine ⟨positive h ij, fun x hx => noTriple h i j x ij ?_ ?_⟩
  · exact fun e => ni (e.symm ▸ hx)
  · exact fun e => nj (e.symm ▸ hx)

theorem thirdSupport (h : IsArmstrong C) (m : C.card = 12) (S : Finset Col)
    (i j k : Col) (ni : i ∉ S) (nj : j ∉ S) (nk : k ∉ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (F : Col → Finset (Finset (Finset Word))) (fk : edges C k ∈ F k) :
    ∃ w ∈ F k, w = edges C k ∧ Disjoint (edges C i ∩ edges C j) w ∧
    pairOK C S i j ∧ pairOK C S i k ∧ pairOK C S j k ∧
    (∑ x ∈ S, extra C i x) + extra C i j + extra C i k ≤ 2 ∧
    (∑ x ∈ S, extra C j x) + extra C j i + extra C j k ≤ 2 ∧
    (∑ x ∈ S, extra C k x) + extra C k i + extra C k j ≤ 2 := by
  exact ⟨_,fk,rfl,noTriple h i j k ij ik jk,meetFree h S i j ni nj ij,
    meetFree h S i k ni nk ik,meetFree h S j k nj nk jk,
    twoDebits h m S i j k nj nk jk,twoDebits h m S j i k ni nk ik,
    twoDebits h m S k i j ni nj ij⟩
end Rows
