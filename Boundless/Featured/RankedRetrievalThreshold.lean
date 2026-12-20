import Std

namespace BoundlessResearch.RankedRetrievalThreshold

def Target : Prop :=
  ∀ n k : Nat, 0 < k →
    ∀ (a b : Fin n → Nat) (seen leaders : List (Fin n)) (u v : Nat),
    leaders.Nodup → leaders.length = k → (∀ i ∈ leaders, i ∈ seen) →
    (∀ j, j ∉ seen → a j ≤ u ∧ b j ≤ v) →
    (∀ i ∈ leaders, u+v ≤ a i+b i) →
    (∀ i ∈ leaders, ∀ j ∈ seen, j ∉ leaders → a j+b j ≤ a i+b i) →
    ∀ i ∈ leaders, ∀ j, j ∉ leaders → a j+b j ≤ a i+b i

end BoundlessResearch.RankedRetrievalThreshold
