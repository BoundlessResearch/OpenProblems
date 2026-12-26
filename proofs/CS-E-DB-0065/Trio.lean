import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Edges12
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree Packed
namespace Grid
theorem orBit (a b : ℕ) (s t : Prop) [Decidable s] [Decidable t] :
    (2*a + (if s then 1 else 0)) ||| (2*b + (if t then 1 else 0)) =
    2*(a ||| b) + (if s ∨ t then 1 else 0) := by
  have mid := Nat.or_div_two (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  have low := Nat.or_mod_two_eq_one (a:=2*a + (if s then 1 else 0)) (b:=2*b + (if t then 1 else 0))
  by_cases hs : s <;> by_cases ht : t <;> simp only [hs,ht,ite_true,ite_false,
    or_true,or_false,Nat.add_zero] at mid low ⊢ <;>
    simp only [show 2*a/2=a by omega,show 2*b/2=b by omega,show (2*a+1)/2=a by omega,
      show (2*b+1)/2=b by omega] at mid <;> omega

theorem unionNum (T U : Pattern) : num T ||| num U = num (T ∪ U) := by
  unfold num
  induction codes.dedup with
  | nil => simp [enc]
  | cons r l ih => simp only [enc,mem_union,orBit,ih]

def triple (z i j : Index) := single z i ||| single z j ||| single i j

theorem three (z i j : Index) (m : z < i) (n : i < j) :
    num (({z,i,j} : Piece).powersetCard 2) = triple z i j := by
  have e : ({z,i,j} : Piece).powersetCard 2 =
      ({{z,i}} ∪ {{z,j}} ∪ {{i,j}} : Pattern) := by
    ext R
    simp only [mem_powersetCard,mem_union,mem_singleton]
    constructor
    · rintro ⟨g,h⟩
      obtain ⟨x,y,t,rfl⟩ := card_eq_two.mp h
      have a := g (show x ∈ ({x,y}:Piece) by simp)
      have b := g (show y ∈ ({x,y}:Piece) by simp)
      simp only [mem_insert,mem_singleton] at a b
      rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp_all [pair_comm]
    · rintro ((rfl|rfl)|rfl) <;> simp [m.ne,n.ne,(m.trans n).ne]
  rw [e,← unionNum,← unionNum,unit z i m,unit z j (m.trans n),unit i j n]
  rfl

theorem empty : num ∅ = 0 := (null (show small ∅ from empty_subset _)).mpr rfl
end Grid
