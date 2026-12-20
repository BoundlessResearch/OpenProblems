import Std

namespace BoundlessResearch.PversusNP

abbrev Cell := Option Bool
structure Tape where
  left : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

def Recognized (branching : Bool) (L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (m : Table q) (c k : Nat), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (c * (x.length + 1)^k)
        0 ⟨[], x.map some⟩ = true

def Goal : Prop := ∃ L, Recognized true L ∧ ¬ Recognized false L

end BoundlessResearch.PversusNP
