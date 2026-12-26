import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Plan
open Rows Finset
namespace Packed
def enc (T : Pattern) : List Piece → ℕ
  | [] => 0
  | r::rs => 2 * enc T rs + (if r ∈ T then 1 else 0)

def num (T : Pattern) := enc T codes.dedup
def small (T : Pattern) := T ⊆ codes.dedup.toFinset

theorem labels (f : Label) : small (eqPairs f) := by
  intro R h
  obtain ⟨y,_,r⟩ := mem_biUnion.mp h
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp r).2
  simp only [List.mem_toFinset,List.mem_dedup,codes,List.mem_flatMap,List.mem_finRange,
    true_and,List.mem_map,List.mem_filter,decide_eq_true_eq]
  rcases lt_or_gt_of_ne n with g|g
  · exact ⟨j,i,g,rfl⟩
  · exact ⟨i,j,g,by rw [pair_comm]⟩

theorem tile {T : Pattern} (h : T ∈ tiles 4 univ) : small T := by
  obtain ⟨f,_,rfl⟩ := (tilesIff _).mp h
  exact labels f

theorem mulBit (a b : ℕ) (s t : Prop) [Decidable s] [Decidable t] :
    (2*a + (if s then 1 else 0)) &&& (2*b + (if t then 1 else 0)) =
    2*(a &&& b) + (if s ∧ t then 1 else 0) := by
  have mid := Nat.and_div_two (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  have low := Nat.and_mod_two_eq_one (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  by_cases hs : s <;> by_cases ht : t <;> simp only [hs,ht,ite_true,ite_false,
    and_true,and_false,Nat.add_zero] at mid low ⊢ <;>
    simp only [show 2*a/2=a by omega,show 2*b/2=b by omega,show (2*a+1)/2=a by omega,
      show (2*b+1)/2=b by omega] at mid <;> omega

theorem mask (T U : Pattern) : num T &&& num U = num (T ∩ U) := by
  unfold num
  induction codes.dedup with
  | nil => simp [enc]
  | cons r l ih => simp only [enc,mem_inter,mulBit,ih]

theorem zero (T : Pattern) (l : List Piece) : enc T l = 0 ↔ T ∩ l.toFinset = ∅ := by
  induction l with
  | nil => simp [enc]
  | cons r l ih =>
    by_cases h : r ∈ T
    · simp [List.toFinset_cons,inter_insert_of_mem h,enc,h]
    · simp [enc,h,inter_insert_of_notMem h,ih]

theorem null {T : Pattern} (h : small T) : num T = 0 ↔ T = ∅ := by
  rw [num,zero,inter_eq_left.mpr h]

def trim (n : ℕ) := n &&& (n-1)
def tally : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => if n = 0 then 0 else tally k (trim n) + 1

theorem even (k a : ℕ) : tally k (2*a) = tally k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    by_cases h : a=0
    · simp [h]
    have m : trim (2*a) = 2 * trim a := by
      unfold trim
      have lo := Nat.and_mod_two_eq_one (a:=2*a) (b:=2*a-1)
      have mid := Nat.and_div_two (a:=2*a) (b:=2*a-1)
      rw [show 2*a/2=a by omega,show (2*a-1)/2=a-1 by omega] at mid
      omega
    rw [tally,tally,m,ih]
    simp [h]

theorem odd (k a : ℕ) : tally (k+1) (2*a+1) = tally k a + 1 := by
  have m : trim (2*a+1) = 2*a := by
    unfold trim
    rw [Nat.add_sub_cancel]
    have lo := Nat.and_mod_two_eq_one (a:=2*a+1) (b:=2*a)
    have mid := Nat.and_div_two (a:=2*a+1) (b:=2*a)
    rw [show (2*a+1)/2=a by omega,show 2*a/2=a by omega,Nat.and_self] at mid
    omega
  rw [tally,ite_eq_right (by omega),m,even]

theorem weight (T : Pattern) (l : List Piece) (h : l.Nodup) (k : ℕ) :
    tally k (enc T l) = min k (T ∩ l.toFinset).card := by
  induction l generalizing k with
  | nil => cases k <;> simp [enc,tally]
  | cons r l ih =>
    obtain ⟨n,w⟩ := List.nodup_cons.mp h
    rw [enc,List.toFinset_cons]
    by_cases y : r ∈ T
    · have m : r ∉ T ∩ l.toFinset := by simp [n]
      rw [inter_insert_of_mem y,card_insert_of_notMem m,ite_eq_left y]
      cases k with
      | zero => simp [tally]
      | succ k => rw [odd,ih w];omega
    · rw [inter_insert_of_notMem y,ite_eq_right y,Nat.add_zero,even,ih w]

theorem size {T : Pattern} (h : small T) (k : ℕ) :
    tally k (num T) = min k T.card := by
  rw [num,weight T _ (List.nodup_dedup _),inter_eq_left.mpr h]
end Packed
