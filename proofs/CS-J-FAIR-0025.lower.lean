import Boundless.Problems.Fair.FairClusteringCost
import Mathlib.Tactic

namespace BR

open Finset Set Boundless.Problems.Fair.FairClusteringCost

private lemma kmeansCost_nonneg (x : Fin 2 → ℝ) (c : Fin 2 → Fin 2) (m : Fin 2 → ℝ) :
    0 ≤ kmeansCost x c m := by
  unfold kmeansCost
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma balanced_eq (c : Fin 2 → Fin 2) (h : Balanced c) : c 0 = c 1 := by
  have hj := h (c 0)
  have h0 : (Finset.univ.filter fun i : Fin 2 => c i = c 0 ∧ i = 0).card = 1 := by
    have heq : (Finset.univ.filter fun i : Fin 2 => c i = c 0 ∧ i = 0) = ({0} : Finset (Fin 2)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => hi.2, fun hi => ⟨hi ▸ rfl, hi⟩⟩
    rw [heq]
    simp
  rw [h0] at hj
  have hne : (Finset.univ.filter fun i : Fin 2 => c i = c 0 ∧ i = 1).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne with ⟨i, hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [← hi.2]
  exact hi.1.symm

private lemma balanced_cost_ge (x : Fin 2 → ℝ) (c : Fin 2 → Fin 2) (m : Fin 2 → ℝ)
    (h : Balanced c) : (x 0 - x 1) ^ 2 / 2 ≤ kmeansCost x c m := by
  have hc : c 0 = c 1 := balanced_eq c h
  unfold kmeansCost
  rw [Fin.sum_univ_two, hc]
  nlinarith [sq_nonneg (x 0 + x 1 - 2 * m (c 1))]

theorem solution : Boundless.Problems.Fair.FairClusteringCost.Goal := by
  intro x hne
  constructor
  · unfold optCost
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨⟨c, m⟩, rfl⟩
        exact kmeansCost_nonneg x c m
      · refine ⟨(id, x), ?_⟩
        unfold kmeansCost
        simp
    · apply le_csInf
      · exact ⟨kmeansCost x id x, (id, x), rfl⟩
      · rintro _ ⟨⟨c, m⟩, rfl⟩
        exact kmeansCost_nonneg x c m
  · unfold fairCost
    have hpos : 0 < (x 0 - x 1) ^ 2 / 2 := by
      have hsub : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have hbal0 : Balanced (fun _ => (0 : Fin 2)) := by
      intro j
      fin_cases j <;> decide
    have hle : (x 0 - x 1) ^ 2 / 2 ≤
        sInf ((fun cm : (Fin 2 → Fin 2) × (Fin 2 → ℝ) => kmeansCost x cm.1 cm.2) ''
          {cm | Balanced cm.1}) := by
      apply le_csInf
      · exact ⟨kmeansCost x (fun _ => 0) x, ((fun _ => 0), x), hbal0, rfl⟩
      · rintro _ ⟨⟨c, m⟩, hbal, rfl⟩
        exact balanced_cost_ge x c m hbal
    linarith

end BR
