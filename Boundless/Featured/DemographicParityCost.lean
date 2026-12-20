import Std

namespace DemographicParityCost

def difference (a b : Nat) := a - b + (b - a)

def changes (a b k : Nat) := difference a k + difference b k

def OptimalEdits (n a b v : Nat) : Prop :=
  (∀ k, k ≤ n → v ≤ changes a b k) ∧
  ∃ k, k ≤ n ∧ changes a b k = v

theorem exactCost (n a b : Nat) (_hn : 0 < n)
    (ha : a ≤ n) (_hb : b ≤ n) :
    OptimalEdits n a b (difference a b) := by
  constructor
  · intro k _
    unfold changes difference
    omega
  · refine ⟨a, ha, ?_⟩
    unfold changes difference
    omega

end DemographicParityCost
