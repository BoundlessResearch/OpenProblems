import Std

namespace BoundlessResearch.CernyReset

def resets {n k : Nat} (step : Fin n → Fin k → Fin n)
    (word : List (Fin k)) : Prop :=
  ∃ q : Fin n, ∀ start, word.foldl step start = q

def Target : Prop :=
  ∀ n k : Nat, 0 < n →
    ∀ step : Fin n → Fin k → Fin n,
      (∃ word, resets step word) →
        ∃ word, resets step word ∧ word.length ≤ (n - 1)^2

end BoundlessResearch.CernyReset
