import ComparatorSolution.Rows

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows

theorem triples {C : Finset Word} (h : IsArmstrong C) (m : C.card = 12)
    (i : Fin 11) (b : Fin 4) : count C i b = 3 := by
  have le : ∀ x ∈ (univ : Finset (Fin 4)), count C i x ≤ 3 := by
    intro x _
    rcases balanced h i x with l|l <;> omega
  exact (sum_eq_sum_iff_of_le le).mp (by simp [total,m]) b (mem_univ _)

theorem normalized : Goal ↔ ∃ D : Finset Word, D.card = 12 ∧
    (∀ i b, count D i b = 3) ∧
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → (agree u v).card = 2) ∧
    ∀ T : Finset (Fin 11), T.card = 2 →
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ agree u v = T := by
  rw [reduction]
  constructor
  · rintro ⟨D,h,m⟩
    exact ⟨D,m,triples h m,exactly h,h.2⟩
  · rintro ⟨D,m,_,pairs,covers⟩
    exact ⟨D,⟨fun u hu v hv ne => (pairs u hu v hv ne).le,covers⟩,m⟩
end Rows
