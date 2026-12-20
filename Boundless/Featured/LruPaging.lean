import Std

namespace BoundlessResearch.LruPaging

def miss (cache : List Nat) (page : Nat) : Nat :=
  if page ∈ cache then 0 else 1

def lru (k : Nat) (cache : List Nat) : List Nat → Nat
  | [] => 0
  | page :: tail =>
    miss cache page + lru k ((page :: cache.erase page).take k) tail

inductive Offline (k : Nat) : List Nat → List Nat → Nat → Prop where
  | done (cache) : Offline k cache [] 0
  | serve {cache next tail : List Nat} {page cost : Nat} :
    next.Nodup → next.length ≤ k → page ∈ next →
    (∀ p ∈ next, p = page ∨ p ∈ cache) → Offline k next tail cost →
    Offline k cache (page :: tail) (miss cache page + cost)

def Target : Prop :=
  ∀ k : Nat, 0 < k → ∃ b : Nat, ∀ trace cost,
    Offline k [] trace cost → lru k [] trace ≤ k*cost + b

end BoundlessResearch.LruPaging
