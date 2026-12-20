import Std

namespace BoundlessResearch.PairwiseTestSuite

abbrev TestCase := Fin 3 → Bool

def covers (suite : List TestCase) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool,
    ∃ test ∈ suite, test i = a ∧ test j = b

def Target : Prop :=
  (∀ suite, covers suite → 4 ≤ suite.length) ∧
    ∃ suite, covers suite ∧ suite.length = 4

end BoundlessResearch.PairwiseTestSuite
