import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Positions
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Family := Finset Pattern
variable {P : Col → Pattern}

def passes (F : Family) : Bool :=
  decide (∀ X ∈ F,
    (∑ Y ∈ F, if Y = X then 0 else (X ∩ Y).card - 1) ≤ 2 ∧
    ∀ Y ∈ F, X ≠ Y → 1 ≤ (X ∩ Y).card ∧
    ∀ Z ∈ F, X ≠ Z → Y ≠ Z → X ∩ Y ∩ Z = ∅)

theorem different (h : feasible P) : Function.Injective P := by
  intro i j e
  by_contra n
  obtain ⟨C,u,m,t⟩ := realize h
  have v := budget u m i {j}
  simp only [sum_singleton,extra,ite_eq_right (Ne.symm n)] at v
  have z : overlap C i j = overlap C i i := by rw [t,t,e]
  rw [z,overlap,inter_self,edgeCount u m] at v
  omega

theorem passAll (h : feasible P) (F : Family) (sub : F ⊆ univ.image P) :
    passes F = true := by
  unfold passes
  apply decide_eq_true
  intro X hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
  constructor
  · apply le_trans (sum_le_sum_of_subset sub)
    rw [sum_image (different h).injOn]
    obtain ⟨C,u,m,t⟩ := realize h
    apply le_trans (le_of_eq ?_) (budget u m i univ)
    apply sum_congr rfl
    intro j _
    simp only [extra,t,(different h).eq_iff]
  intro Y hy n
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub hy)
  have ij : i ≠ j := fun e => n (congrArg P e)
  refine ⟨h.2.2 _ _ ij,?_⟩
  intro Z hz ik jk
  obtain ⟨k,_,rfl⟩ := mem_image.mp (sub hz)
  exact disjoint_iff_inter_eq_empty.mp (noThree h i j k ij (fun e => ik (congrArg P e))
    (fun e => jk (congrArg P e)))

theorem ownerAt (h : feasible P) (a b d : Col) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (x : (P a ∩ P b).card = 2) (y : (P a ∩ P d).card = 2)
    (R : Piece) (hr : R ∈ pos (P a) (P b) (P d)) :
    ∃ j, candidate (P a) (P b) (P d) R (P j) := by
  obtain ⟨ra,out⟩ := mem_sdiff.mp hr
  obtain ⟨f,_,e⟩ := (tilesIff _).mp (h.1 a)
  have u := ra
  rw [← e] at u
  obtain ⟨_,_,m⟩ := mem_biUnion.mp u
  obtain ⟨r,s,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
  let R : Piece := {r,s}
  have ah : a ∈ univ.filter (fun j => R ∈ P j) := mem_filter.mpr ⟨mem_univ _,ra⟩
  have size : 0 < ((univ.filter fun j => R ∈ P j).erase a).card := by
    rw [card_erase_of_mem ah,h.2.1 r s n];decide
  obtain ⟨j,mj⟩ := card_pos.mp size
  obtain ⟨ja,w⟩ := mem_erase.mp mj
  have rj := (mem_filter.mp w).2
  have jb : j ≠ b := by rintro rfl;exact out (mem_union_left _ rj)
  have jd : j ≠ d := by rintro rfl;exact out (mem_union_right _ rj)
  obtain ⟨T,p⟩ := inSlot h a b d j ab ad bd ja jb jd x y
  have eq : R = T := mem_singleton.mp (p.2.1 ▸ (mem_inter.mpr ⟨ra,rj⟩ : R ∈ P a ∩ P j))
  rw [← eq] at p
  exact ⟨j,p⟩

def fixedA := eqPairs first
def fixedB := eqPairs second
def cells (D : Pattern) := pos fixedA fixedB D
def validAt (D : Pattern) (R : Piece) (W : Pattern) : Prop := candidate fixedA fixedB D R W

theorem setGoal (g : Goal) :
    ∃ D : Pattern, domainD D ∧ ∃ F : Family,
      fixedA ∈ F ∧ fixedB ∈ F ∧ D ∈ F ∧
      (∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) ∧
      ∀ K ⊆ F, passes K = true := by
  obtain ⟨P,a,b,d,h,l,r,ab,ad,bd,u⟩ := catalogGoal.mp g
  have x : (P a ∩ P b).card = 2 := by rw [l,r];decide
  have y : (P a ∩ P d).card = 2 := by rw [l];exact u.2.1
  have ea : fixedA = P a := l.symm
  have eb : fixedB = P b := r.symm
  refine ⟨P d,u,univ.image P,ea.symm ▸ mem_image_of_mem P (mem_univ a),
    eb.symm ▸ mem_image_of_mem P (mem_univ b),mem_image_of_mem P (mem_univ d),?_,passAll h⟩
  unfold cells validAt
  rw [ea,eb]
  intro R hr
  obtain ⟨j,t⟩ := ownerAt h a b d ab ad bd x y R hr
  exact ⟨_,mem_image_of_mem P (mem_univ j),t⟩
end Rows
