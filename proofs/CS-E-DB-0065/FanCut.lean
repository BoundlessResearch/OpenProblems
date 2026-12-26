import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Quota
open Packed Rows Plane Grid Finset
namespace Quota
def star (i : Index) : List Index → ℕ
  | [] => 0
  | j :: L => single i j ||| star i L
def keyOf : List Index → ℕ
  | [] => 0
  | i :: L => star i L ||| keyOf L

theorem star_correct (i : Index) (L : List Index) (e : ∀ j ∈ L, i < j) :
    star i L = num (L.toFinset.image fun j => ({i,j} : Piece)) := by
  induction L with
  | nil => simp [star,Grid.empty]
  | cons j L ih =>
    rw [star,← Grid.unit i j (e j (by simp)),ih (fun l m => e l (by simp [m])),unionNum,
      List.toFinset_cons,image_insert,singleton_union]

theorem key_correct (L : List Index) (e : L.Pairwise (· < ·)) :
    keyOf L = num (L.toFinset.powersetCard 2) := by
  induction L with
  | nil =>
    have t : (∅ : Piece).powersetCard 2 = ∅ := by
      ext R
      simp [mem_powersetCard]
      rintro rfl;decide
    rw [keyOf,List.toFinset_nil,t,Grid.empty]
  | cons i L ih =>
    obtain ⟨k,q⟩ := List.pairwise_cons.mp e
    rw [keyOf,star_correct i L k,ih q,unionNum,List.toFinset_cons]
    congr 1
    ext R
    rw [mem_union,mem_image,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro (⟨j,h,rfl⟩ | ⟨a,b⟩)
      · have n := (k j (List.mem_toFinset.mp h)).ne
        exact ⟨by simp [h],by simp [n]⟩
      exact ⟨a.trans (subset_insert _ _),b⟩
    rintro ⟨a,b⟩
    by_cases m : i ∈ R
    · obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp b
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact .inl ⟨y,(mem_insert.mp (a (by simp))).resolve_left n.symm,rfl⟩
      exact .inl ⟨x,(mem_insert.mp (a (by simp))).resolve_left n,pair_comm _ _⟩
    exact .inr ⟨fun j h => (mem_insert.mp (a h)).resolve_left (by rintro rfl;exact m h),b⟩

def make (L : List Index) (w u v : ℕ) (h : L.Pairwise (· < ·) ∧ L.length = 6 ∧
    w = keyOf L ∧ w < 2^66 ∧ u = (layers 66 0 w).three ∧ v = (layers 66 0 w).four) : Cut :=
  ⟨w,u,v,L.toFinset,by
    rw [List.toFinset_card_of_nodup (h.1.imp (fun t => ne_of_lt t)),h.2.1],
    h.2.2.1.trans (key_correct L h.1),h.2.2.2⟩
end Quota
