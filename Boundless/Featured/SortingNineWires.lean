import Std
import Boundless.Framework.Bounds

namespace BoundlessResearch.SortingNine

abbrev Bits := Fin 9 → Bool
structure Gate where
  i : Fin 9
  j : Fin 9
  ordered : i < j

def compareSwap (x : Bits) (g : Gate) : Bits := fun k =>
  if k = g.i then x g.i && x g.j
  else if k = g.j then x g.i || x g.j else x k

def Sorts (gates : List Gate) : Prop :=
  ∀ (x : Bits) (i j : Fin 9), i < j →
    gates.foldl compareSwap x i = true → gates.foldl compareSwap x j = true

def UpperBound (k : Nat) : Prop :=
  ∃ net : List Gate, net.length ≤ k ∧ Sorts net

def LowerBound (k : Nat) : Prop :=
  ∀ net : List Gate, Sorts net → k ≤ net.length

def Goal : Prop := LowerBound 25 ∧ UpperBound 25

theorem UpperBound_closed : Boundless.Bounds.UpperClosed UpperBound :=
  fun _ _ hab ⟨net, hlen, hs⟩ => ⟨net, Nat.le_trans hlen hab, hs⟩

theorem LowerBound_closed : Boundless.Bounds.LowerClosed LowerBound :=
  fun _ _ hba ha net hs => Nat.le_trans hba (ha net hs)

def UpperTarget : Prop := UpperBound 25

def LowerTarget : Prop := LowerBound 25

end BoundlessResearch.SortingNine
