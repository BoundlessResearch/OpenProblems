import Std
import Boundless.Framework.Bounds

namespace BoundlessResearch.RationalMatrixRank

abbrev I := Fin 3
abbrev Form := I → I → Rat

def HasScheme (r : Nat) : Prop :=
  ∃ u v w : Fin r → Form,
    ∀ a b c d i j : I,
      ((List.finRange r).map fun s =>
        u s a b * v s c d * w s i j).sum =
        (if b = c ∧ a = i ∧ d = j then 1 else 0)

def UpperBound (k : Nat) : Prop := ∃ r, r ≤ k ∧ HasScheme r
def LowerBound (k : Nat) : Prop := ∀ r, HasScheme r → k ≤ r
def Goal : Prop := UpperBound 22

theorem UpperBound_closed : Boundless.Bounds.UpperClosed UpperBound :=
  fun _ _ hab ⟨r, hr, hs⟩ => ⟨r, Nat.le_trans hr hab, hs⟩

theorem LowerBound_closed : Boundless.Bounds.LowerClosed LowerBound :=
  fun _ _ hba ha r hs => Nat.le_trans hba (ha r hs)

def UpperTarget : Prop := UpperBound 22

def LowerTarget : Prop := LowerBound 19

end BoundlessResearch.RationalMatrixRank
