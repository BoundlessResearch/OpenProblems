import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Tiles
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

def domainD (T : Pattern) : Prop :=
  T ∈ tiles 4 univ ∧ (eqPairs first ∩ T).card = 2 ∧
  1 ≤ (eqPairs second ∩ T).card ∧ (eqPairs second ∩ T).card ≤ 2 ∧
  Disjoint (eqPairs first ∩ eqPairs second) T

def feasible (P : Col → Pattern) :=
  (∀ i, P i ∈ tiles 4 univ) ∧
  (∀ r s : Index, r ≠ s → (univ.filter fun i => ({r,s} : Piece) ∈ P i).card = 2) ∧
  (∀ i j, i ≠ j → 1 ≤ (P i ∩ P j).card)

theorem reprIff (P : Col → Pattern) :
    feasible P ↔ ∃ f : Col → Label, goodTable f ∧ ∀ i, eqPairs (f i) = P i := by
  constructor
  · rintro ⟨mem,twice,pos⟩
    choose f h e using fun i => (tilesIff (P i)).mp (mem i)
    refine ⟨f,⟨h,?_,?_⟩,e⟩
    · intro r s n
      rw [← twice r s n]
      apply congrArg Finset.card
      apply filter_congr
      intro i _
      rw [← e i,pairMeaning _ n]
    · intro i j n
      rw [meet,e,e]
      exact pos i j n
  · rintro ⟨f,⟨h,twice,pos⟩,e⟩
    refine ⟨fun i => (tilesIff _).mpr ⟨f i,h i,e i⟩,?_,?_⟩
    · intro r s n
      rw [← twice r s n]
      apply congrArg Finset.card
      apply filter_congr
      intro i _
      rw [← e i,pairMeaning _ n]
    · intro i j n
      rw [← e i,← e j]
      exact pos i j n

theorem noThree {P : Col → Pattern} (h : feasible P) (i j k : Col)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Disjoint (P i ∩ P j) (P k) := by
  apply disjoint_left.mpr
  intro R hr hk
  obtain ⟨hi,hj⟩ := mem_inter.mp hr
  obtain ⟨f,_,e⟩ := (tilesIff _).mp (h.1 i)
  have u := hi
  rw [← e] at u
  obtain ⟨y,_,m⟩ := mem_biUnion.mp u
  obtain ⟨r,s,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
  have sub : ({i,j,k} : Finset Col) ⊆ univ.filter fun a => ({r,s} : Piece) ∈ P a := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [*]
  have t := card_le_card sub
  rw [h.2.1 r s n] at t
  simp [ij,ik,jk] at t

theorem catalogGoal : Goal ↔ ∃ (P : Col → Pattern) (a b d : Col),
    feasible P ∧ P a = eqPairs first ∧ P b = eqPairs second ∧
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ domainD (P d) := by
  constructor
  · intro g
    obtain ⟨f,a,b,d,h,x,y,ab,ad,bd,s,t⟩ := canonGoal.mp g
    let P := fun i => eqPairs (f i)
    have u : feasible P := (reprIff _).mpr ⟨f,h,fun _ => rfl⟩
    have l : P a = eqPairs first := congrArg eqPairs x
    have r : P b = eqPairs second := congrArg eqPairs y
    have p := u.2.2 b d bd
    have z := noThree u a b d ab ad bd
    rw [l,r] at z
    rw [r] at p
    exact ⟨P,a,b,d,u,l,r,ab,ad,bd,u.1 d,s,p,t,z⟩
  · rintro ⟨P,_,_,_,h,_⟩
    obtain ⟨f,q,_⟩ := (reprIff P).mp h
    exact ofTable f q
end Rows
