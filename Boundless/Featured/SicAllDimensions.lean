import Std

namespace BoundlessResearch.SICExistence

abbrev Vec (d : Nat) := Fin d → Rat × Rat

def sum {d : Nat} (f : Fin d → Rat) : Rat :=
  ((List.finRange d).map f).sum

def normSq {d : Nat} (u : Vec d) : Rat :=
  sum (fun i => (u i).1^2 + (u i).2^2)

def overlapSq {d : Nat} (u v : Vec d) : Rat :=
  let re := sum (fun i => (u i).1*(v i).1 + (u i).2*(v i).2)
  let im := sum (fun i => (u i).1*(v i).2 - (u i).2*(v i).1)
  re^2 + im^2

def close (a b e : Rat) : Prop := b-e ≤ a ∧ a ≤ b+e

def ExistsFrame (d m : Nat) : Prop :=
  ∀ k : Nat, ∃ v : Fin m → Vec d,
    let e : Rat := 1 / ((k : Rat) + 1)
    (∀ i, close (normSq (v i)) 1 e) ∧
    ∀ i j, i ≠ j → close (overlapSq (v i) (v j)) (1 / ((d : Rat)+1)) e

def Goal : Prop := ∀ d : Nat, 2 ≤ d → ExistsFrame d (d^2)

end BoundlessResearch.SICExistence
