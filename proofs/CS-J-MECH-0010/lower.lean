import Boundless.Featured.Targets

open AnonymousPricing

theorem BR.solution : Boundless.Targets.AnonymousPricing_lower := by
  refine ⟨by decide, [1, 2], rfl, ?_, by decide, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide
