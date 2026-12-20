import Std

namespace BoundlessResearch.SevenCycle

abbrev Word (n : Nat) := Fin n → Fin 7

def Confusable (a b : Fin 7) : Prop :=
  a = b ∨ (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

def HasCode (n m : Nat) : Prop :=
  ∃ word : Fin m → Word n, ∀ i j, i ≠ j →
    ∃ t : Fin n, ¬ Confusable (word i t) (word j t)

def Beats (p q : Nat) : Prop :=
  0 < q ∧ ∃ n m : Nat, 0 < n ∧ HasCode n m ∧ p^n < m*q^n

def UpperBound (p q : Nat) : Prop :=
  0 < q ∧ ∀ n m : Nat, 0 < n → HasCode n m → m*q^n ≤ p^n

def Goal : Prop := Beats 163 50

end BoundlessResearch.SevenCycle
