import Std

namespace BoundlessResearch.SerialParallelWork

def feasible (s q p time : Nat) : Prop :=
  s ≤ time ∧ ∃ loads : List Nat,
    loads.length = time - s ∧ loads.sum = q ∧ ∀ load ∈ loads, load ≤ p

def Target : Prop :=
  ∀ s q p : Nat, 0 < p →
    let optimum := s + (q + p - 1) / p
    feasible s q p optimum ∧ ∀ time, feasible s q p time → optimum ≤ time

end BoundlessResearch.SerialParallelWork
