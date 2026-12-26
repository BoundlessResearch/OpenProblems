import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Fast
open Rows Finset
namespace Packed

def fee (x y : ℕ) :=
  if x = y then 0 else if x &&& y = 0 then 3 else tally 4 (x &&& y) - 1

def tri (x y z : ℕ) := decide (x = y ∨ x = z ∨ y = z ∨ x &&& y &&& z = 0)

def accept (base L : List ℕ) :=
  L.all (fun x => decide ((L.dedup.map (fee x)).sum ≤ 2)) &&
  base.all (fun x => L.all (fun y => L.all (tri x y)))

variable {F : Family}
def good (F : Family) := (∀ X ∈ F, small X) ∧ passes F = true

theorem bound (g : good F) {X : Pattern} (h : X ∈ F) :
    ∑ y ∈ F.image num, fee (num X) y ≤ 2 := by
  have e : Set.InjOn num F := fun _ u _ v => inj (g.1 _ u) (g.1 _ v)
  have a := of_decide_eq_true g.2 X h
  rw [sum_image e]
  refine le_trans (sum_le_sum ?_) a.1
  intro Y k
  by_cases t : Y = X
  · simp [fee,t]
  have n : num X ≠ num Y := fun r => t (inj (g.1 _ h) (g.1 _ k) r).symm
  have m := (a.2 Y k (Ne.symm t)).1
  have z : X ∩ Y ≠ ∅ := card_pos.mp m |>.ne_empty
  have w := sub (Y:=Y) (g.1 X h)
  rw [fee,ite_eq_right n,mask,ite_eq_right (mt (null w).mp z),size w,ite_eq_right t]
  omega

theorem three (g : good F) {x y z : ℕ} (a : x ∈ F.image num)
    (b : y ∈ F.image num) (c : z ∈ F.image num) : tri x y z = true := by
  obtain ⟨X,h,rfl⟩ := mem_image.mp a
  obtain ⟨Y,k,rfl⟩ := mem_image.mp b
  obtain ⟨Z,l,rfl⟩ := mem_image.mp c
  apply decide_eq_true
  by_cases u : X = Y
  · exact Or.inl (congrArg num u)
  by_cases v : X = Z
  · exact Or.inr (Or.inl (congrArg num v))
  by_cases w : Y = Z
  · exact Or.inr (Or.inr (Or.inl (congrArg num w)))
  refine Or.inr (Or.inr (Or.inr ?_))
  rw [mask,mask,null (sub (sub (g.1 X h)))]
  exact (of_decide_eq_true g.2 X h).2 Y k u |>.2 Z l v w

def within (F : Family) (L : List ℕ) := ∀ x ∈ L, x ∈ F.image num

theorem accepts (g : good F) {base L : List ℕ} (a : within F base)
    (b : within F L) : accept base L = true := by
  rw [accept,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · intro x hx
    obtain ⟨X,h,rfl⟩ := mem_image.mp (b x hx)
    apply decide_eq_true
    rw [← List.sum_toFinset _ (List.nodup_dedup L)]
    apply le_trans _ (bound g h)
    apply sum_le_sum_of_subset
    intro y hy
    exact b y (List.mem_dedup.mp (List.mem_toFinset.mp hy))
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  exact List.all_eq_true.mpr fun z hz => three g (a x hx) (b y hy) (b z hz)
end Packed
