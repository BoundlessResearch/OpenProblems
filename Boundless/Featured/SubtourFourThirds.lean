import Std

namespace BoundlessResearch.FourThirds

abbrev Weights (n : Nat) := Fin n → Fin n → Rat

def total {n : Nat} (f : Fin n → Rat) : Rat :=
  ((List.finRange n).map f).sum

def Metric {n : Nat} (c : Weights n) : Prop :=
  (∀ i, c i i = 0) ∧ (∀ i j, 0 ≤ c i j ∧ c i j = c j i) ∧
  ∀ i j k, c i k ≤ c i j + c j k

def Feasible {n : Nat} (x : Weights n) : Prop :=
  (∀ i, x i i = 0 ∧ total (x i) = 2) ∧
  (∀ i j, x i j = x j i ∧ 0 ≤ x i j ∧ x i j ≤ 1) ∧
  ∀ s : Fin n → Bool, (∃ i, s i = true) → (∃ i, s i = false) →
    2 ≤ total (fun i => total (fun j =>
      if s i && !(s j) then x i j else 0))

def Goal : Prop :=
  ∀ (n : Nat) (hn : 0 < n), 3 ≤ n →
    ∀ c x : Weights n, Metric c → Feasible x →
    ∃ tour : Fin n → Fin n, (∀ i j, tour i = tour j → i = j) ∧
      3 * total (fun i => c (tour i)
        (tour ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) ≤
      2 * total (fun i => total (fun j => c i j * x i j))

end BoundlessResearch.FourThirds
