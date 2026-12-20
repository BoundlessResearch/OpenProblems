import Std

namespace PrefixFactorization

def total (n : Nat) (f : Fin n → Rat) : Rat :=
  ((List.finRange n).map f).sum

def prefixEntry {n : Nat} (i j : Fin n) : Rat :=
  if j ≤ i then 1 else 0

def Feasible (n : Nat) (cost : Rat) : Prop :=
  ∃ (w : Nat) (L : Fin n → Fin w → Rat) (R : Fin w → Fin n → Rat)
    (rowSq colSq : Rat),
    0 ≤ rowSq ∧ 0 ≤ colSq ∧ rowSq * colSq ≤ cost ∧
    (∀ i j, total w (fun h => L i h * R h j) = prefixEntry i j) ∧
    (∀ i, total w (fun h => L i h * L i h) ≤ rowSq) ∧
    (∀ j, total w (fun h => R h j * R h j) ≤ colSq)

def UpperBound (n : Nat) (u : Rat) : Prop := Feasible n u
def LowerBound (n : Nat) (l : Rat) : Prop :=
  ∀ c, Feasible n c → l ≤ c

def Baseline : Prop :=
  ∀ n, 0 < n → LowerBound n 1 ∧ UpperBound n (n : Rat)

end PrefixFactorization
