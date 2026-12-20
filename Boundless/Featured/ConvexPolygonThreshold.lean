import Std

namespace BoundlessResearch.ConvexPolygon

abbrev Point := Int × Int

def orient (a b c : Point) : Int :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def General {N : Nat} (p : Fin N → Point) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0

def Forces (N n : Nat) : Prop :=
  ∀ p : Fin N → Point, General p →
    ∃ pick : Fin n → Fin N,
      (∀ i j, pick i = pick j → i = j) ∧
      ∀ i, ∃ a b : Int, ∀ j, i ≠ j →
        a*(p (pick j)).1 + b*(p (pick j)).2 <
        a*(p (pick i)).1 + b*(p (pick i)).2

def Goal : Prop := ∀ n : Nat, 3 ≤ n → Forces (2^(n-2) + 1) n

end BoundlessResearch.ConvexPolygon
