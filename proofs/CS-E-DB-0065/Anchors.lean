import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Double

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

theorem noTriple (h : IsArmstrong C) (a b c : Col) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Disjoint (edges C a ∩ edges C b) (edges C c) := by
  apply disjoint_left.mpr
  intro R hr hs
  obtain ⟨ha,hb⟩ := mem_inter.mp hr
  have sub : ({a,b,c} : Finset Col) ⊆ univ.filter fun j => R ∈ edges C j := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [*]
  have z := card_le_card sub
  rw [incidence h ha] at z
  simp [ab,ac,bc] at z

theorem rest (h : IsArmstrong C) (m : C.card = 12) {a b : Col}
    (ab : a ≠ b) (db : overlap C a b = 2) :
    ∑ j ∈ (univ.erase a).erase b, extra C a j = 1 := by
  have q := extraSum h m a
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ _
    (mem_erase.mpr ⟨ab.symm,mem_univ b⟩)] at q
  have z : extra C a a = 0 := by simp [extra]
  have o : extra C a b = 1 := by simp [extra,ab.symm,db]
  omega

theorem anchors (h : IsArmstrong C) (m : C.card = 12) :
    ∃ a b c : Col, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ overlap C a b = 2 ∧ overlap C a c = 2 ∧
      overlap C b c ≤ 2 ∧ Disjoint (edges C a ∩ edges C b) (edges C c) ∧
      ∀ j : Col, j ≠ a → j ≠ b → j ≠ c →
        overlap C a j = 1 ∧ overlap C b j + overlap C b c ≤ 3 ∧
          overlap C c j + overlap C c b ≤ 3 := by
  obtain ⟨a,b,ab,db⟩ := double h m
  have er := rest h m ab db
  obtain ⟨c,hc,nc⟩ := exists_ne_zero_of_sum_ne_zero (by rw [er]; decide :
    ∑ j ∈ (univ.erase a).erase b, extra C a j ≠ 0)
  obtain ⟨cb,hca⟩ := mem_erase.mp hc
  have ca := (mem_erase.mp hca).1
  have ec := single_le_sum (f:=extra C a) (fun j _ => Nat.zero_le _) hc
  rw [er] at ec
  have dc : overlap C a c = 2 := by
    rw [extra,ite_eq_right ca] at nc ec
    omega
  have sym (i j : Col) : overlap C i j = overlap C j i := by rw [overlap,inter_comm,overlap]
  have bound (u v : Col) (ua : u ≠ a) (du : overlap C a u = 2) (va : v ≠ a) (vu : v ≠ u) :
      overlap C u v ≤ 2 ∧ ∀ j, j ≠ a → j ≠ u → j ≠ v → overlap C u j + overlap C u v ≤ 3 := by
    have e := rest h m ua ((sym u a).trans du)
    have mem : v ∈ (univ.erase u).erase a := by simp [va,vu]
    rw [← sum_erase_add _ _ mem,extra,ite_eq_right vu] at e
    refine ⟨by omega,?_⟩
    intro j ja ju jv
    have lim := single_le_sum (f:=extra C u) (fun k _ => Nat.zero_le _)
      (show j ∈ ((univ.erase u).erase a).erase v by simp [ja,ju,jv])
    rw [extra,ite_eq_right ju] at lim
    omega
  obtain ⟨le,lb⟩ := bound b c ab.symm db ca cb
  have lc := (bound c b ca dc ab.symm cb.symm).2
  refine ⟨a,b,c,ab,ca.symm,cb.symm,db,dc,le,noTriple h a b c ab ca.symm cb.symm,?_⟩
  intro j ja jb jc
  refine ⟨?_,lb j ja jb jc,lc j ja jc jb⟩
  rw [← sum_erase_add _ _ hc] at er
  have lim := single_le_sum (f:=extra C a) (fun k _ => Nat.zero_le _)
    (show j ∈ ((univ.erase a).erase b).erase c by simp [ja,jb,jc])
  rw [extra,ite_eq_right ja] at lim
  have pos := positive h ja.symm
  omega
end Rows
