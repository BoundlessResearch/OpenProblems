import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Swift
open Rows Finset Packed Grid Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Adaptive
open Six
variable {P : Col → Pattern} {S : Finset Index} {X : Pattern}
theorem leastFive (s : S.card = 5) (m : X ∈ tiles 4 univ) : 1 ≤ charge S X := by
  obtain ⟨f,_,rfl⟩ := (tilesIff _).mp m
  have h := sum_card_fiberwise_eq_card_filter S univ f
  simp only [mem_univ,filter_true,s] at h
  rw [charge,splitEdges]
  have d : 5 ≤ ∑ i : Sym, (((univ.filter fun x => f x = i).powersetCard 2 ∩
      S.powersetCard 2).card + 1) := by
    rw [← h]
    apply sum_le_sum
    intro i _
    rw [← powersetCard_inter,card_powersetCard]
    have z : (univ.filter fun x => f x = i) ∩ S = S.filter fun x => f x = i := by
      ext x
      simp [and_comm]
    rw [z]
    have e := card_le_card (filter_subset (fun x => f x = i) S)
    have u : ∀ n : Fin 7, n.val ≤ n.val.choose 2 + 1 := by decide
    exact u ⟨(S.filter fun x => f x = i).card,by omega⟩
  rw [sum_add_distrib] at d
  rw [sum_const,show (univ : Finset Rows.Sym).card = 4 by decide,smul_eq_mul,mul_one] at d
  exact Nat.le_of_add_le_add_right (show 1 + 4 ≤ _ + 4 from d)

theorem totalFive (s : S.card = 5) (h : feasible P) : ∑ i, charge S (P i) = 20 := by
  have e (i : Col) : charge S (P i) =
      ∑ R ∈ S.powersetCard 2, if R ∈ P i then 1 else 0 := by
    rw [charge,inter_comm,← sum_filter]
    simp [filter_mem_eq_inter]
  simp_rw [e]
  rw [sum_comm]
  have d (R : Piece) (k : R ∈ S.powersetCard 2) :
      (∑ i : Col, if R ∈ P i then 1 else 0) = 2 := by
    obtain ⟨r,t,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp k).2
    rw [← sum_filter,sum_const,h.2.1 r t n]
    decide
  rw [sum_congr rfl d,sum_const,card_powersetCard,s]
  decide


def unitCost (S : Finset Index) (x : ℕ) :=
  tally 66 (x &&& num (S.powersetCard 2)) - (S.card-4)

theorem underestimate (m : X ∈ tiles 4 univ) :
    unitCost S (num X) ≤ charge S X - (S.card-4) := by
  rw [unitCost,mask,Packed.size (sub (tile m)),charge]
  omega

theorem totalBound (s : S.card = 5 ∨ S.card = 6) (h : feasible P) :
    ∑ i, unitCost S (num (P i)) ≤ 14-S.card := by
  have v : (∑ i, unitCost S (num (P i))) + ∑ _i : Col, (S.card-4) ≤ ∑ i, charge S (P i) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have t := underestimate (S:=S) (h.1 i)
    rcases s with a|a
    · have m := leastFive a (h.1 i)
      omega
    · have m := Six.least a (h.1 i)
      omega
  rw [sum_const,show (univ : Finset Col).card = 11 by decide,smul_eq_mul] at v
  rcases s with a|a
  · rw [totalFive a h] at v
    omega
  · rw [Six.total a h] at v
    omega

def spend (S : Finset Index) (K : List ℕ) := ∑ x ∈ K.toFinset, unitCost S x

theorem partialBound (s : S.card = 5 ∨ S.card = 6) (h : feasible P)
    {K : List ℕ} (v : within (univ.image P) K) :
    spend S K ≤ 14-S.card := by
  let f := fun i => num (P i)
  have y : K.toFinset ⊆ univ.image f := by
    intro x hx
    obtain ⟨X,u,rfl⟩ := mem_image.mp (v x (List.mem_toFinset.mp hx))
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  unfold spend
  apply le_trans (sum_le_sum_of_subset (f:=unitCost S) y)
  apply le_trans _ (totalBound s h)
  change (∑ x ∈ univ.image f, unitCost S x) ≤ ∑ i : Col, unitCost S (f i)
  suffices ∀ T : Finset Col, (∑ x ∈ T.image f, unitCost S x) ≤ ∑ i ∈ T, unitCost S (f i) from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T n ih =>
    rw [image_insert,sum_insert n]
    by_cases t : f i ∈ T.image f
    · rw [insert_eq_of_mem t]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert t]
    exact Nat.add_le_add_left ih _

theorem filterStep (s : S.card = 5 ∨ S.card = 6) (h : feasible P)
    {K : List ℕ} (v : within (univ.image P) K) {x : ℕ} (u : x ∈ (univ.image P).image num)
    (n : x ∉ K) : spend S K + unitCost S x ≤ 14-S.card := by
  have p := partialBound s h (extend u v)
  rw [spend,List.toFinset_cons,sum_insert (by simpa),Nat.add_comm] at p
  exact p
end Adaptive
