import Boundless.Problems.Curated.KsSatFive
import Mathlib

namespace KsSatFiveLower

open Boundless.Problems.Curated.KsSatFive Finset

lemma exists_injective_var {V m : ℕ} (F : Fin m → Clause V) (hmax : MaxOcc F 5) :
    ∃ f : Fin m → Fin V, Function.Injective f ∧ ∀ j : Fin m, ∃ i : Fin 5, (F j).var i = f j := by
  classical
  let t : Fin m → Finset (Fin V) := fun j => Finset.univ.image (F j).var
  have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
    intro s
    have hcard_t : ∀ j : Fin m, (t j).card = 5 := by
      intro j
      simp [t, Finset.card_image_of_injective _ (F j).inj]
    have hsum1 : ∑ j ∈ s, (t j).card = 5 * s.card := by
      simp [hcard_t, mul_comm]
    have hdouble :
        ∑ j ∈ s, (t j).card =
          ∑ v ∈ s.biUnion t, (s.filter fun j => v ∈ t j).card := by
      calc
        ∑ j ∈ s, (t j).card
            = ∑ j ∈ s, ∑ v ∈ s.biUnion t, if v ∈ t j then 1 else 0 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [← Finset.card_filter]
                congr 1
                ext v
                simp only [Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun hv => ⟨⟨j, hj, hv⟩, hv⟩, fun h => h.2⟩
        _ = ∑ v ∈ s.biUnion t, ∑ j ∈ s, if v ∈ t j then 1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ s.biUnion t, (s.filter fun j => v ∈ t j).card := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.card_filter]
    have hbound :
        ∑ v ∈ s.biUnion t, (s.filter fun j => v ∈ t j).card ≤ 5 * (s.biUnion t).card := by
      calc
        ∑ v ∈ s.biUnion t, (s.filter fun j => v ∈ t j).card
            ≤ ∑ _v ∈ s.biUnion t, 5 := by
                refine Finset.sum_le_sum fun v _ => ?_
                have hsub :
                    s.filter (fun j => v ∈ t j) ⊆
                      Finset.univ.filter (fun j => ∃ i, (F j).var i = v) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, Finset.mem_image] at hj ⊢
                  exact hj.2
                exact (Finset.card_le_card hsub).trans (hmax v)
        _ = 5 * (s.biUnion t).card := by simp [mul_comm]
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨f, hfinj, fun j => ?_⟩
  have hj := hfmem j
  simp only [t, Finset.mem_image, Finset.mem_univ, true_and] at hj
  exact hj

theorem lower_proof : Boundless.Problems.Curated.KsSatFive.Lower := by
  classical
  intro V m F hmax
  obtain ⟨f, hfinj, hfmem⟩ := exists_injective_var F hmax
  refine ⟨fun v =>
    if h : ∃ j : Fin m, f j = v then
      (F h.choose).sign (hfmem h.choose).choose
    else
      false, fun j => ?_⟩
  refine ⟨(hfmem j).choose, ?_⟩
  have hvar : (F j).var (hfmem j).choose = f j := (hfmem j).choose_spec
  rw [hvar]
  dsimp only
  split_ifs with h
  · have heq : h.choose = j := hfinj h.choose_spec
    simp [heq]
  · exfalso
    exact h ⟨j, rfl⟩

end KsSatFiveLower

theorem BR.solution : Boundless.Problems.Curated.KsSatFive.Lower :=
  KsSatFiveLower.lower_proof
