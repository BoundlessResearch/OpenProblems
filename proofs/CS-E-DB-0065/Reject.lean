import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.SetFit
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev OptionsAt := Piece → List Pattern
def entries (D : Pattern) (R : Piece) : List Pattern :=
  (tiles 4 univ).filter fun X => decide (fixedA ∩ X = {R} ∧
    (fixedB ∩ D) ∩ X = ∅ ∧ 1 ≤ (fixedB ∩ X).card ∧ 1 ≤ (D ∩ X).card ∧
    (fixedB ∩ X).card + (fixedB ∩ D).card ≤ 3 ∧ (D ∩ X).card + (D ∩ fixedB).card ≤ 3)

def coveredAt (D : Pattern) (F : Family) (L : OptionsAt) :=
  ∀ i ∈ cells D, ∃ X ∈ F, X ∈ L i

def sweep (D : Pattern) (K : Family) (L : OptionsAt) (k : Piece) : OptionsAt :=
  fun i => if i = k then (L i).filter fun X =>
    passes (insert X K) && decide (∀ j ∈ cells D,
      (L j).any (fun Y => passes (insert Y (insert X K))) = true)
  else L i

def emptyAt (D : Pattern) (L : OptionsAt) : Bool :=
  decide (∃ k ∈ cells D, L k = [])

def clears (D : Pattern) (i j : Piece) (ks : List Piece) : Bool :=
  (entries D i).all fun X => (entries D j).all fun Y =>
    let K : Family := {fixedA,fixedB,D,X,Y}
    !passes K || emptyAt D (ks.foldl (sweep D K) (entries D))

variable {D : Pattern} {F K : Family} {L : OptionsAt}

theorem starts (s : ∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) : coveredAt D F (entries D) := by
  intro R hr
  obtain ⟨X,hX,h,a,_,b,c⟩ := s R hr
  exact ⟨X,hX,List.mem_filter.mpr ⟨h,decide_eq_true ⟨a,disjoint_iff_inter_eq_empty.mp b,c⟩⟩⟩

theorem survivesSweep (s : ∀ W ⊆ F, passes W = true) (h : K ⊆ F) (p : coveredAt D F L)
    (ks : List Piece) : coveredAt D F (ks.foldl (sweep D K) L) := by
  induction ks generalizing L with
  | nil => exact p
  | cons k ks ih =>
    apply ih
    intro i hi
    obtain ⟨X,hX,q⟩ := p i hi
    refine ⟨X,hX,?_⟩
    unfold sweep
    split
    · have sub := insert_subset hX h
      refine List.mem_filter.mpr ⟨q,(Bool.and_eq_true _ _).mpr ⟨s _ sub,decide_eq_true ?_⟩⟩
      intro j hj
      obtain ⟨Y,hY,r⟩ := p j hj
      exact List.any_eq_true.mpr ⟨Y,r,s _ (insert_subset hY sub)⟩
    · exact q

theorem refutation (cert : ∀ D, domainD D → ∃ i ∈ cells D, ∃ j ∈ cells D,
    ∃ ks, clears D i j ks = true) : ¬ Goal := by
  intro g
  obtain ⟨D,d,F,a,b,c,u,v⟩ := setGoal g
  obtain ⟨i,hi,j,hj,ks,t⟩ := cert D d
  have p := starts u
  obtain ⟨X,x,m⟩ := p i hi
  obtain ⟨Y,y,n⟩ := p j hj
  have h : ({fixedA,fixedB,D,X,Y} : Family) ⊆ F :=
    insert_subset a (insert_subset b (insert_subset c (insert_subset x (singleton_subset_iff.mpr y))))
  unfold clears at t
  have e := List.all_eq_true.mp (List.all_eq_true.mp t X m) Y n
  simp only [v _ h,Bool.not_true,Bool.false_or,emptyAt,decide_eq_true_eq] at e
  obtain ⟨k,hk,z⟩ := e
  obtain ⟨W,_,w⟩ := survivesSweep v h p ks k hk
  rw [z] at w
  exact List.not_mem_nil w
end Rows
