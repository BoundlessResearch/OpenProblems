import Boundless.Problems.FL.ErrorFeedbackResidual

namespace Boundless.Problems.FL.ErrorFeedbackResidual

open Finset

private lemma iter_telescoping {E : Type} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (g c : ℕ → E) (x₀ e₀ : E) (T : ℕ) :
    iter η g c x₀ e₀ (T + 1) =
      x₀ - η • (∑ t ∈ range (T + 1), g t) - η • (e₀ - resid g c e₀ (T + 1)) := by
  induction T with
  | zero =>
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one]
    simp only [iter, resid, smul_add, smul_sub]
    abel
  | succ T ih =>
    have hiter : iter η g c x₀ e₀ (T + 2) =
        iter η g c x₀ e₀ (T + 1) - η • (c (T + 1) + resid g c e₀ (T + 1)) := rfl
    have hres : resid g c e₀ (T + 2) = g (T + 1) - c (T + 1) := rfl
    rw [hiter, ih, hres, Finset.sum_range_succ g (T + 1)]
    simp only [smul_add, smul_sub]
    abel

/-- Complete proof of `Goal`: exact endpoint telescoping identity for Error Feedback. -/
theorem goal_true : Goal :=
  fun _ _ _ η g c x₀ e₀ T => iter_telescoping η g c x₀ e₀ T

end Boundless.Problems.FL.ErrorFeedbackResidual

theorem BR.solution : Boundless.Problems.FL.ErrorFeedbackResidual.Goal :=
  Boundless.Problems.FL.ErrorFeedbackResidual.goal_true
