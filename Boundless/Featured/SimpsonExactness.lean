import Std

namespace BoundlessResearch.Simpson

-- On x^k, multiply both moments by 6 * 2^k * (k+1).
-- The endpoint and midpoint contributions use 0^0 = 1.
def ExactMoment (k : Nat) : Prop :=
  ((0^k + 1) * 2^k + 4) * (k+1) = 6 * 2^k

def Goal : Prop := (∀ i : Fin 4, ExactMoment i.val) ∧ ¬ ExactMoment 4

theorem exactness : Goal := by
  unfold Goal ExactMoment
  decide

end BoundlessResearch.Simpson
