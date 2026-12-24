import Boundless.Problems.Fair.CostOfGroupBlindness
import Mathlib.Tactic

namespace BR

open Finset Boundless.Problems.Fair.CostOfGroupBlindness

private def u0 : Fin 4 → ℝ := ![4, 3, 2, 1]

private def prot0 : Finset (Fin 4) := {2}

theorem solution : Boundless.Problems.Fair.CostOfGroupBlindness.Goal := by
  refine ⟨u0, prot0, ?_, ?_⟩
  · refine ⟨({0, 2} : Finset (Fin 4)), ?_, ?_⟩
    · decide
    · decide
  · intro θ hcard
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    have hx2 : x = 2 := by
      simpa [prot0] using hx.2
    subst hx2
    have h2 : θ ≤ u0 2 := by
      have hm := hx.1
      unfold threshold at hm
      simp at hm
      exact hm
    have h0 : (0 : Fin 4) ∈ threshold u0 θ := by
      unfold threshold
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : u0 2 ≤ u0 0 := by norm_num [u0]
      linarith
    have h1 : (1 : Fin 4) ∈ threshold u0 θ := by
      unfold threshold
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : u0 2 ≤ u0 1 := by norm_num [u0]
      linarith
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ threshold u0 θ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact hx.1
    have hle : ({0, 1, 2} : Finset (Fin 4)).card ≤ (threshold u0 θ).card :=
      Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    omega

end BR
