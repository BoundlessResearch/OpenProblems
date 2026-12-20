import Boundless.Featured.Targets

open AnonymousPricing

theorem BR.solution : Boundless.Targets.AnonymousPricing_upper := by
  refine ⟨by decide, ?_⟩
  intro v hlen _
  match v, hlen with
  | [a, b], _ =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul]
    unfold bestPriceRevenue revenue
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.filter_cons, List.filter_nil]
    by_cases h1 : a ≤ b
    · by_cases h2 : b ≤ a
      · have hab : a = b := Nat.le_antisymm h1 h2
        subst hab
        simp
        omega
      · simp [h1, h2]
        omega
    · have h2 : b ≤ a := Nat.le_of_not_ge h1
      simp [h1, h2]
      omega
