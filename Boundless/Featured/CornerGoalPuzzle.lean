import Std

namespace BoundlessResearch.CornerGoalPuzzle

abbrev Board := Fin 16 → Fin 16

def neighbors (a b : Fin 16) : Prop :=
  let x := a.val
  let y := b.val
  (x / 4 = y / 4 ∧ (x+1 = y ∨ y+1 = x)) ∨
    x+4 = y ∨ y+4 = x

def move (s t : Board) : Prop :=
  ∃ a b, s a = 0 ∧ neighbors a b ∧
    ∀ i, t i = (if i = a then s b else if i = b then s a else s i)

inductive Walk : Nat → Board → Prop where
  | start : Walk 0 (fun i => i)
  | step {k s t} : Walk k s → move s t → Walk (k+1) t

def Target : Prop :=
  (∀ s, (∃ k, Walk k s) → ∃ k, k ≤ 80 ∧ Walk k s) ∧
  ∃ s, Walk 80 s ∧ ∀ k, Walk k s → 80 ≤ k

end BoundlessResearch.CornerGoalPuzzle
