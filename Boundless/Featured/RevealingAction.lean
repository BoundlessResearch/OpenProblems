import Std

namespace RevealingAction

abbrev Policy (s : Nat) := Fin s → List (Option Bool) → Bool

-- false reveals the identity of the optimal action; true returns none.
def play (choose : List (Option Bool) → Bool) (best : Bool) :
    Nat → List (Option Bool) → Nat
  | 0, _ => 0
  | t + 1, h =>
    let a := choose h
    let obs := if a then none else some best
    (if a = best then 0 else 1) + play choose best t (obs :: h)

def regret (T s : Nat) (p : Policy s) (best : Bool) : Rat :=
  (((List.finRange s).map (fun i => play (p i) best T [])).sum : Rat) / s

def UpperBound (T : Nat) (u : Rat) : Prop :=
  ∃ s, 0 < s ∧ ∃ p : Policy s, ∀ b, regret T s p b ≤ u

def LowerBound (T : Nat) (l : Rat) : Prop :=
  ∀ s, 0 < s → ∀ p : Policy s, ∃ b, l ≤ regret T s p b

def Benchmark : Prop := ∀ T, 0 < T → LowerBound T (1/2) ∧ UpperBound T 1

end RevealingAction
