import Std

namespace BoundlessResearch.FiveStateSynchronization

abbrev Cell := Fin 5
abbrev Rule := Option Cell → Cell → Option Cell → Cell

def row (rule : Rule) (n : Nat) : Nat → Nat → Cell
  | 0, i => if i = 0 then 1 else 0
  | t + 1, i =>
    rule (if i = 0 then none else some (row rule n t (i-1)))
      (row rule n t i)
      (if i+1 < n then some (row rule n t (i+1)) else none)

def Target : Prop :=
  ∃ rule : Rule,
    rule (some 0) 0 (some 0) = 0 ∧ rule (some 0) 0 none = 0 ∧
    ∀ n, 2 ≤ n → ∀ i, i < n →
      row rule n (2*n-2) i = 2 ∧
      ∀ t, t < 2*n-2 → row rule n t i ≠ 2

end BoundlessResearch.FiveStateSynchronization
