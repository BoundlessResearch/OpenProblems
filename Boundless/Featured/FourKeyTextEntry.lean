import Std

namespace BoundlessResearch.FourKeyTextEntry

abbrev Code := Fin 64 → List (Fin 4)

def prefixFree (c : Code) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ tail, c j = c i ++ tail

def Target : Prop :=
  (∀ c : Code, prefixFree c → ∃ i, 3 ≤ (c i).length) ∧
  ∃ c : Code, prefixFree c ∧ ∀ i, (c i).length ≤ 3

end BoundlessResearch.FourKeyTextEntry
