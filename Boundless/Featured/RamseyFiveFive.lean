import Std
import Boundless.Framework.Bounds

namespace BoundlessResearch.RamseyFive

def ForcesFive (n : Nat) : Prop :=
  ∀ edge : Fin n → Fin n → Bool,
    (∀ i j, edge i j = edge j i) →
    ∃ (vertex : Fin 5 → Fin n) (color : Bool),
      (∀ i j, vertex i = vertex j → i = j) ∧
      ∀ i j, i ≠ j → edge (vertex i) (vertex j) = color

def UpperBound (n : Nat) : Prop := ForcesFive n
def LowerBound (n : Nat) : Prop := ∀ m, m < n → ¬ ForcesFive m
def Goal : Prop := ForcesFive 43

/-- Forcing a monochromatic five-clique persists on larger vertex sets: restrict the colouring to the
first `n` vertices and map the clique back. -/
theorem UpperBound_closed : Boundless.Bounds.UpperClosed UpperBound := by
  intro n m h hn edge hsym
  obtain ⟨v, c, hinj, hcol⟩ :=
    hn (fun i j => edge (Fin.castLE h i) (Fin.castLE h j)) (fun i j => hsym _ _)
  refine ⟨fun i => Fin.castLE h (v i), c, ?_, fun i j hne => hcol i j hne⟩
  intro i j hij
  exact hinj i j (Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val hij))

theorem LowerBound_closed : Boundless.Bounds.LowerClosed LowerBound :=
  fun _ _ hba ha m hm => ha m (Nat.lt_of_lt_of_le hm hba)

def UpperTarget : Prop := UpperBound 43

end BoundlessResearch.RamseyFive
