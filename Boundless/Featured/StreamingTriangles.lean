import Std

namespace StreamingTriangles

abbrev Update (n : Nat) := Fin n × Fin n × Bool
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def applyUpdate {n} (g : Graph n) (u : Update n) : Graph n :=
  fun i j => if i = j then false else
    if (i = u.1 ∧ j = u.2.1) ∨ (j = u.1 ∧ i = u.2.1) then u.2.2 else g i j

def triangles {n} (g : Graph n) : Nat :=
  let vs := List.finRange n
  (vs.flatMap (fun i => vs.flatMap (fun j => vs.filter (fun k =>
    decide (i < j ∧ j < k) && g i j && g j k && g i k)))).length

def Sufficient (n bits : Nat) : Prop :=
  ∃ (start : Fin (2^bits)) (step : Fin (2^bits) → Update n → Fin (2^bits))
    (answer : Fin (2^bits) → Nat), ∀ xs : List (Update n),
    answer (xs.foldl step start) = triangles (xs.foldl applyUpdate (fun _ _ => false))

def Baseline : Prop :=
  ∀ n, 3 ≤ n → (∀ s, Sufficient n s → 1 ≤ s) ∧ Sufficient n (n*n)

end StreamingTriangles
