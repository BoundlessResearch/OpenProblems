import Std

namespace BoundlessResearch.MagicSquare

abbrev Signs := Fin 3 → Fin 3 → Bool

-- true represents a negative eigenvalue.
def oddNegatives (row : Fin 3 → Bool) : Bool :=
  xor (xor (row 0) (row 1)) (row 2)

def score (s : Signs) : Nat :=
  ((List.finRange 3).filter fun i => !(oddNegatives (s i))).length +
  ((List.finRange 3).filter fun j =>
    oddNegatives (fun i => s i j) == (j == 2)).length

def Goal : Prop := (∃ s, score s = 5) ∧ (∀ s, score s ≤ 5)

end BoundlessResearch.MagicSquare
