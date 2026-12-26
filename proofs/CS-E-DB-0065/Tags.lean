import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.IndexGate
open Rows Finset
namespace Packed
def cost (K : List ℕ) (x : ℕ) := (K.dedup.map (fee x)).sum
structure Tag where
  val : ℕ
  load : ℕ
  seen : Bool
  marks : List ℕ

def tag (K C : List ℕ) (x : ℕ) : Tag :=
  ⟨x,cost K x,decide (x ∈ K),C.map fun c => fee c x⟩

def room : List ℕ → List ℕ → List ℕ → Bool
  | t::ts,h::hs,j::js => decide (t+h+j ≤ 2) && room ts hs js
  | _,_,_ => true

def link (A limits : List ℕ) (x y : Tag) :=
  x.seen || y.seen || x.val == y.val ||
  (decide (x.load + fee x.val y.val ≤ 2 ∧ y.load + fee y.val x.val ≤ 2) &&
   room limits x.marks y.marks && A.all fun a => tri a x.val y.val)

variable {F : Family} {A K C : List ℕ} {x y : ℕ}

theorem capacity (g : good F) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num)
    (nx : x ∉ K) (ny : y ∉ K) (n : x ≠ y) (z : ℕ) (h : z ∈ x::y::K) :
    cost K z + fee z x + fee z y ≤ 2 := by
  have e := accepts g (base:=K) w (extend u (extend v w))
  rw [accept,Bool.and_eq_true] at e
  have r := of_decide_eq_true (List.all_eq_true.mp e.1 z h)
  rw [List.dedup_cons_of_notMem (by simp [n,nx]),List.dedup_cons_of_notMem ny,
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at r
  unfold cost
  omega

theorem enough (g : good F) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num)
    (nx : x ∉ K) (ny : y ∉ K) (n : x ≠ y) (s : C ⊆ K) :
    room (C.map (cost K)) (C.map fun c => fee c x) (C.map fun c => fee c y) = true := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,room,Bool.and_eq_true]
    exact ⟨decide_eq_true (capacity g w u v nx ny n c
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (List.mem_cons_self ..))))),
      ih (fun _ h => s (List.mem_cons_of_mem _ h))⟩

theorem linked (g : good F) (a : within F A) (w : within F K)
    (u : x ∈ F.image num) (v : y ∈ F.image num) (s : C ⊆ K) :
    link A (C.map (cost K)) (tag K C x) (tag K C y) = true := by
  by_cases nx : x ∈ K
  · simp [link,tag,nx]
  by_cases ny : y ∈ K
  · simp [link,tag,ny]
  by_cases n : x = y
  · simp [link,tag,n]
  have p := capacity g w u v nx ny n x (by simp)
  have q := capacity g w u v nx ny n y (by simp)
  have fx : fee x x = 0 := by simp [fee]
  have fy : fee y y = 0 := by simp [fee]
  simp only [link,tag,decide_eq_false nx,decide_eq_false ny,Bool.false_or,
    beq_eq_false_iff_ne.mpr n,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,enough g w u v nx ny n s⟩,List.all_eq_true.mpr fun r h => three g (a r h) u v⟩
end Packed
