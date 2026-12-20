import Std

namespace AnonymousPricing

def revenue (v : List Nat) (p : Nat) : Nat :=
  p * (v.filter (fun x => decide (p ≤ x))).length

def bestPriceRevenue (v : List Nat) : Nat :=
  (v.map (revenue v)).foldl max 0

def RatioUpper (n num den : Nat) : Prop :=
  0 < den ∧ ∀ v : List Nat, v.length = n → (∀ x ∈ v, 0 < x) →
    den * v.sum ≤ num * bestPriceRevenue v

def RatioWitness (n num den : Nat) : Prop :=
  0 < den ∧ ∃ v : List Nat, v.length = n ∧ (∀ x ∈ v, 0 < x) ∧
    0 < bestPriceRevenue v ∧ num * bestPriceRevenue v ≤ den * v.sum

theorem twoBuyerExample :
    bestPriceRevenue [1, 2] = 2 ∧ ([1, 2] : List Nat).sum = 3 := by decide

end AnonymousPricing
