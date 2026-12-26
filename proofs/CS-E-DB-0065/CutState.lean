import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Adaptive
open Rows Finset Packed Grid Missing Six Boundless.Problems.Curated.ArmstrongCodeFourThree
namespace Adaptive
variable {P : Col → Pattern} {S : Finset Index} {K : List ℕ} {x : ℕ}
def measured (S : Finset Index) (x : ℕ) := tally 66 (x &&& num (S.powersetCard 2))
theorem counts (s : S.card = 5 ∨ S.card = 6) {X : Pattern} (m : small X) :
    measured S (num X) = charge S X := by
  have e : (S.powersetCard 2).card ≤ 66 := by
    rw [card_powersetCard]
    rcases s with t|t <;> rw [t] <;> decide
  rw [measured,mask,Packed.size (sub m),min_eq_right ((card_le_card inter_subset_right).trans e),charge]

theorem exposure (s : S.card = 5 ∨ S.card = 6) (h : feasible P)
    (v : within (univ.image P) K) (d : K.Nodup) :
    ∃ U V, small U ∧ small V ∧ used K = num U ∧ both K = num V ∧
      charge S U + charge S V ≤ spend S K + K.length * (S.card-4) := by
  induction K with
  | nil =>
    refine ⟨∅,∅,empty_subset _,empty_subset _,Grid.empty.symm,Grid.empty.symm,?_⟩
    simp [charge]
  | cons x L ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp d
    obtain ⟨X,m,rfl⟩ := mem_image.mp (v x (by simp))
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have a := tile (h.1 i)
    obtain ⟨U,V,u,w,e,f,g⟩ := ih (fun y t => v y (List.mem_cons_of_mem _ t)) nd
    refine ⟨U ∪ P i,V ∪ (U ∩ P i),union_subset u a,union_subset w (sub u),?_,?_,?_⟩
    · rw [used,e,unionNum]
    · rw [both,f,e,mask,unionNum]
    have eq : charge S (U ∪ P i) + charge S (U ∩ P i) = charge S U + charge S (P i) := by
      unfold charge
      rw [union_inter_distrib_right,show U ∩ P i ∩ S.powersetCard 2 =
          U ∩ S.powersetCard 2 ∩ (P i ∩ S.powersetCard 2) by ext; simp]
      exact card_union_add_card_inter _ _
    have ab : charge S (V ∪ (U ∩ P i)) ≤ charge S V + charge S (U ∩ P i) := by
      unfold charge
      rw [union_inter_distrib_right]
      exact card_union_le _ _
    have t : spend S (num (P i)::L) = unitCost S (num (P i)) + spend S L := by
      rw [spend,List.toFinset_cons,sum_insert (by simpa),spend]
    have b : unitCost S (num (P i)) = charge S (P i) - (S.card-4) := by
      rw [← counts s a];rfl
    rw [t,b,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem remaining (s : S.card = 5 ∨ S.card = 6) (h : feasible P)
    (v : within (univ.image P) K) (d : K.Nodup)
    (u : x ∈ (univ.image P).image num) (n : x ∉ K) :
    measured S (used K) + measured S (both K) + unitCost S x ≤
      14-S.card + K.length * (S.card-4) := by
  obtain ⟨U,V,a,b,e,f,g⟩ := exposure s h v d
  rw [e,f,counts s a,counts s b]
  have k := filterStep s h v u n
  omega
end Adaptive
