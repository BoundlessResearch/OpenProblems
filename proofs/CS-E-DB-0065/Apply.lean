import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Cover
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed Grid
namespace Slice
variable {D : Pattern} {k : ℕ} {F : Family}
theorem rowKeys : ∀ r ∈ keys, ∃ R ∈ fixedA,
    num {R} = r ∧ r &&& (b ||| d) = 0 ∧ r ≠ 0 := by decide +kernel

theorem position (e : num D = d) (h : k ∈ keys) :
    ∃ R ∈ cells D, num {R} = k := by
  obtain ⟨R,m,t,y,n⟩ := rowKeys k h
  refine ⟨R,mem_sdiff.mpr ⟨m,?_⟩,t⟩
  intro z
  have r : ({R} : Pattern) ∩ (fixedB ∪ D) = {R} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr z)
  have u := mask {R} (fixedB ∪ D)
  rw [r,← unionNum,anchors.2,e,t] at u
  exact n (u.symm.trans y)

open scoped Classical
def populated (F : Family) (s : List ℕ) := ∃ x ∈ s, x ∈ F.image num

theorem populate (e : num D = d) (m : domainD D)
    (u : ∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) (h : k ∈ keys) :
    populated (F.filter small) (bin k) := by
  obtain ⟨R,r,w⟩ := position e h
  obtain ⟨X,j,y⟩ := u R r
  have t := (exactX m.1 y.1 r).mpr y
  rw [anchors.1,anchors.2,e,w] at t
  have t1 : testX a b d k (num X) = true := t
  have eq : a &&& num X = k := (of_decide_eq_true t1).1
  have c := covered complete y.1
  simp only [check,eq,List.contains_iff_mem.mpr h,t1,Bool.not_true,Bool.false_or] at c
  exact ⟨_,List.contains_iff_mem.mp c,mem_image_of_mem _ (mem_filter.mpr ⟨j,tile y.1⟩)⟩

theorem removed (e : num D = d) (m : domainD D)
    (f : fixedA ∈ F) (g : fixedB ∈ F) (t : D ∈ F)
    (u : ∀ R ∈ cells D, ∃ X ∈ F, validAt D R X)
    (v : ∀ K ⊆ F, passes K = true) : False := by
  let H := F.filter small
  have ok : good H := ⟨fun _ j => (mem_filter.mp j).2,v H (filter_subset _ _)⟩
  have anc : within H [num fixedA,num fixedB,num D] :=
    extend (mem_image_of_mem _ (mem_filter.mpr ⟨f,labels first⟩))
      (extend (mem_image_of_mem _ (mem_filter.mpr ⟨g,labels second⟩))
        (extend (mem_image_of_mem _ (mem_filter.mpr ⟨t,tile m.1⟩)) (by simp [within])))
  rw [anchors.1,anchors.2,e] at anc
  have l : ∀ s ∈ keys.map bin, populated H s := by
    intro s h
    obtain ⟨k,kh,rfl⟩ := List.mem_map.mp h
    exact populate e m u kh
  have eq : keys.map bin = Block.left :: Block.right :: Block.rems := by rfl
  rw [eq] at l
  apply Cached.protectedPair ok (A:=Block.anchor) anc (U:=Block.rems) _
    (l _ (List.mem_cons_self ..)) (l _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) 6 Block.test
  exact fun s h => l s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

theorem residual (goal : Goal) :
    ∃ D : Pattern, domainD D ∧ num D ≠ d ∧ ∃ F : Family,
      fixedA ∈ F ∧ fixedB ∈ F ∧ D ∈ F ∧
      (∀ R ∈ cells D, ∃ X ∈ F, validAt D R X) ∧
      ∀ K ⊆ F, passes K = true := by
  obtain ⟨D,m,F,f,g,t,u,v⟩ := setGoal goal
  exact ⟨D,m,fun e => removed e m f g t u v,F,f,g,t,u,v⟩
end Slice
