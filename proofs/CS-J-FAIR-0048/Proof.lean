import Boundless.Problems.Fair.ThreeConstraintFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Boundless.Problems.Fair.ThreeConstraintFrontier

/-- Complete proof of `CS-J-FAIR-0048` (`ThreeConstraintFrontier.Goal`):
when base rates differ (`p false ≠ p true`), equalised odds collapses both
demographic parity and accuracy parity into two linear equations in the
shared `(tpr, fpr)` whose unique solution is `(1/2, 1/2)`, giving accuracy
`1/2` in both groups, and the constant chance rule attains all three. -/
theorem BR.solution : Boundless.Problems.Fair.ThreeConstraintFrontier.Goal := by
  intro P hne
  refine ⟨?_, ?_⟩
  · intro r hdp heo hap
    have hdp_eq : (P.p false - P.p true) * (r.tpr false - r.fpr false) = 0 := by
      have h1 : posRate P r false = posRate P r true := hdp
      unfold posRate at h1
      rw [← heo.1, ← heo.2] at h1
      calc
        (P.p false - P.p true) * (r.tpr false - r.fpr false)
            = (P.p false * r.tpr false + (1 - P.p false) * r.fpr false) -
              (P.p true * r.tpr false + (1 - P.p true) * r.fpr false) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    have hap_eq : (P.p false - P.p true) * (r.tpr false + r.fpr false - 1) = 0 := by
      have h2 : acc P r false = acc P r true := hap
      unfold acc at h2
      rw [← heo.1, ← heo.2] at h2
      calc
        (P.p false - P.p true) * (r.tpr false + r.fpr false - 1)
            = (P.p false * r.tpr false + (1 - P.p false) * (1 - r.fpr false)) -
              (P.p true * r.tpr false + (1 - P.p true) * (1 - r.fpr false)) := by ring
        _ = 0 := sub_eq_zero.mpr h2
    have hp_sub : P.p false - P.p true ≠ 0 := sub_ne_zero.mpr hne
    have htf : r.tpr false - r.fpr false = 0 :=
      (mul_eq_zero.mp hdp_eq).resolve_left hp_sub
    have hsum : r.tpr false + r.fpr false - 1 = 0 :=
      (mul_eq_zero.mp hap_eq).resolve_left hp_sub
    have ht0 : r.tpr false = 1 / 2 := by linarith
    have hf0 : r.fpr false = 1 / 2 := by linarith
    have ht1 : r.tpr true = 1 / 2 := by linarith [heo.1]
    have hf1 : r.fpr true = 1 / 2 := by linarith [heo.2]
    intro a
    cases a
    · refine ⟨ht0, hf0, ?_⟩
      unfold acc
      rw [ht0, hf0]
      ring
    · refine ⟨ht1, hf1, ?_⟩
      unfold acc
      rw [ht1, hf1]
      ring
  · refine ⟨{
      tpr := fun _ => 1 / 2
      fpr := fun _ => 1 / 2
      tpr_mem := fun _ => ⟨by linarith, by linarith⟩
      fpr_mem := fun _ => ⟨by linarith, by linarith⟩
    }, ?_, ?_, ?_, ?_⟩
    · unfold DP posRate
      ring
    · exact ⟨rfl, rfl⟩
    · unfold AP acc
      ring
    · intro a
      exact ⟨rfl, rfl⟩
