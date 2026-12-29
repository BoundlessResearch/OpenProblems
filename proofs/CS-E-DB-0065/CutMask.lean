import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Band
import ComparatorSolution.Six
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Bank Packed
open Grid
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

end Quota
namespace Six
def S0 : Finset Index := {0,1,2,6,7,8}
def test (x : ℕ) := tally 5 (x &&& 0xc78e38007)
theorem packedKey : num (S0.powersetCard 2) = 0xc78e38007 := by
  let l : List Index := [0,1,2,6,7,8]
  have h : l.Pairwise (· < ·) := by decide +revert
  have f : l.toFinset = S0 := by decide +revert
  rw [← f, ← Quota.key_correct l h]
  decide +revert

theorem key : S0.card = 6 ∧ num (S0.powersetCard 2) = 0xc78e38007 ∧
    charge S0 fixedA = 6 ∧ charge S0 fixedB = 4 := by
  have c : S0.card = 6 := by decide
  have eq (X : Pattern) (h : small X) :
      charge S0 X = tally 66 (num X &&& 0xc78e38007) := by
    have u : (S0.powersetCard 2).card ≤ 66 := by rw [card_powersetCard,c];decide
    rw [← packedKey,mask,size (sub h),min_eq_right ((card_le_card inter_subset_right).trans u)]
    rfl
  refine ⟨c,packedKey,?_⟩
  rw [eq fixedA (labels first),eq fixedB (labels second),Grid.anchors.1,Grid.anchors.2]
  decide

theorem length {X : Pattern} (t : X ∈ tiles 4 univ) :
    test (num X) = min 5 (charge S0 X) := by
  rw [test,← key.2.1,mask,size (sub (tile t))]
  rfl

def shallow := Band.hard.filter fun z => test z == 4
def deep := Band.hard.filter fun z => test z != 4
theorem counts : shallow.length = 13 ∧ deep.length = 45 := by decide +kernel

theorem restriction {P : Col → Pattern} (h : feasible P) {i j k : Col}
    (r : P i = fixedA) (s : P j = fixedB) (u : num (P k) ∈ shallow)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {l : Col} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    test (num (P l)) = 2 := by
  have v := beq_iff_eq.mp (List.mem_filter.mp u).2
  rw [length (h.1 k)] at v
  have t : score S0 (P k) = 2 := by unfold score;omega
  have e : ∑ m ∈ ({i,j,k} : Finset Col), score S0 (P m) = 8 := by
    rw [sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton,t,r,s,
      score,score,key.2.2.1,key.2.2.2]
    decide
  rw [length (h.1 l),saturated key.1 h _ e (by simp [li,lj,lk])]
  decide
end Six
