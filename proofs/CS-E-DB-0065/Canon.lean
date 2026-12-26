import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Orbit
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

def ren (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) : Label :=
  fun x => q.symm (f (p x))

theorem renFiber (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) (y : Sym) :
    (univ.filter fun x => ren p q f x = y).map p.toEmbedding =
      univ.filter fun x => f x = q y := by
  ext x
  simp only [mem_map,mem_filter,mem_univ,true_and,ren,Equiv.symm_apply_eq,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k,e,rfl⟩;exact e
  · intro h;exact ⟨p.symm x,by simpa using h,p.apply_symm_apply x⟩

theorem renEdges (p : Equiv.Perm Index) (q : Equiv.Perm Sym) (f : Label) :
    (eqPairs (ren p q f)).map (mapEmbedding p.toEmbedding).toEmbedding = eqPairs f := by
  ext S
  simp only [eqPairs,mem_map,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨T,⟨y,h⟩,rfl⟩
    refine ⟨q y,?_⟩
    rw [← renFiber p q f,powersetCard_map]
    exact mem_map_of_mem _ h
  · rintro ⟨y,h⟩
    obtain ⟨k,rfl⟩ := q.surjective y
    rw [← renFiber p q f,powersetCard_map] at h
    obtain ⟨T,t,e⟩ := mem_map.mp h
    exact ⟨T,⟨k,t⟩,e⟩

theorem renMeet (p : Equiv.Perm Index) (q s : Equiv.Perm Sym) (f g : Label) :
    meet (ren p q f) (ren p s g) = meet f g := by
  unfold meet
  rw [← renEdges p q f,← renEdges p s g,← map_inter,card_map]

theorem renGood (p : Equiv.Perm Index) (q : Col → Equiv.Perm Sym)
    (f : Col → Label) (h : goodTable f) : goodTable (fun i => ren p (q i) (f i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i y
    rw [← card_map (f:=p.toEmbedding),renFiber,h.1]
  · intro x y n
    simp only [ren,Equiv.apply_eq_iff_eq]
    exact h.2.1 _ _ (p.injective.ne n)
  · intro i j n
    rw [renMeet]
    exact h.2.2 i j n

theorem canonGoal : Goal ↔ ∃ (f : Col → Label) (a b d : Col),
    goodTable f ∧ f a = first ∧ f b = second ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    meet first (f d) = 2 ∧ meet second (f d) ≤ 2 := by
  constructor
  · intro g
    obtain ⟨f,a,b,d,h,fa,ab,ad,bd,x,y,z⟩ := numberedGoal.mp g
    rw [← fa] at x y
    have r (i : Sym) := (margins (f a) (f b) i).trans (h.1 a i)
    have s (j : Sym) : ∑ i, tab (f a) (f b) i j = 3 := by
      rw [← h.1 b j,← margins (f b) (f a) j]
      apply sum_congr rfl
      intro i _
      rw [tab,tab,inter_comm]
    obtain ⟨u,v,t⟩ := shape _ r s ((meetFormula _ _).symm.trans x)
    have m (i j : Sym) : tab first second i j =
        tab (fun k => u.symm (f a k)) (fun k => v.symm (f b k)) i j := by
      rw [← t i j]
      simp only [tab,Equiv.symm_apply_eq]
    obtain ⟨p,hp⟩ := pairAlign _ _ _ _ m
    let q := fun i : Col => if i = a then u else v
    have a0 : ren p (q a) (f a) = first := by
      simp only [q,ite_true];exact funext fun i => (hp i).1
    have b0 : ren p (q b) (f b) = second := by
      simp only [q,ite_eq_right ab.symm];exact funext fun i => (hp i).2
    refine ⟨_,a,b,d,renGood p q f h,a0,b0,ab,ad,bd,?_,?_⟩
    · rw [← a0,renMeet];exact y
    · rw [← b0,renMeet];exact z
  · rintro ⟨f,_,_,_,h,_⟩
    exact ofTable f h
end Rows
