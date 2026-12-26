import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Deficit
open Rows Finset Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Six
def charge (S : Finset Index) (X : Pattern) := (X ∩ S.powersetCard 2).card
def score (S : Finset Index) (X : Pattern) := charge S X - 2

variable {P : Col → Pattern} {S : Finset Index} {X : Pattern}
theorem least (s : S.card = 6) (m : X ∈ tiles 4 univ) : 2 ≤ charge S X := by
  obtain ⟨f,_,rfl⟩ := (tilesIff _).mp m
  have h := sum_card_fiberwise_eq_card_filter S univ f
  simp only [mem_univ,filter_true,s] at h
  rw [charge,splitEdges]
  have d : 6 ≤ ∑ i : Sym, (((univ.filter fun x => f x = i).powersetCard 2 ∩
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
  exact Nat.le_of_add_le_add_right (show 2 + 4 ≤ _ + 4 from d)

theorem total (s : S.card = 6) (h : feasible P) : ∑ i, charge S (P i) = 30 := by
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

theorem budget (s : S.card = 6) (h : feasible P) : ∑ i, score S (P i) = 8 := by
  have e (i : Col) : charge S (P i) = score S (P i) + 2 :=
    (Nat.sub_add_cancel (least s (h.1 i))).symm
  have v := total s h
  simp_rw [e] at v
  rw [sum_add_distrib,sum_const] at v
  have d : (univ : Finset Col).card • (2:ℕ) = 22 := by decide
  omega

theorem saturated (s : S.card = 6) (h : feasible P) (K : Finset Col)
    (v : ∑ i ∈ K, score S (P i) = 8) {i : Col} (u : i ∉ K) : charge S (P i) = 2 := by
  have e := sum_le_sum_of_subset (f:=fun l => score S (P l)) (subset_univ (insert i K))
  rw [sum_insert u,v,budget s h,score] at e
  have d := least s (h.1 i)
  omega
end Six
