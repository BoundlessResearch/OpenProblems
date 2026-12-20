import Std

namespace BoundlessResearch.PinwheelDensity

def Target : Prop :=
  ∀ n : Nat, 0 < n → ∀ period : Fin n → Nat,
    (∀ i, 0 < period i) →
    let periods := (List.finRange n).map period
    let scale := periods.prod
    6 * (periods.map (fun a => scale / a)).sum ≤ 5 * scale →
      ∃ serve : Nat → Fin n, ∀ i start,
        ∃ offset, offset < period i ∧ serve (start + offset) = i

end BoundlessResearch.PinwheelDensity
