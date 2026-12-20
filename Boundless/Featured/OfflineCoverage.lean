import Std

namespace OfflineCoverage

def value {n : Nat} (p r : Fin n → Rat) : Rat :=
  ((List.finRange n).map (fun a => p a * r a)).sum

def Fits {n : Nat} (seen : Fin n → Bool) (logged r : Fin n → Rat) : Prop :=
  ∀ a, 0 ≤ r a ∧ r a ≤ 1 ∧ (seen a = true → r a = logged a)

def SharpCoverage : Prop :=
  ∀ (n : Nat) (p logged : Fin n → Rat) (seen : Fin n → Bool),
    (∀ a, 0 ≤ p a) → ((List.finRange n).map p).sum = 1 →
    (∀ a, seen a = true → 0 ≤ logged a ∧ logged a ≤ 1) →
    let low := fun a => if seen a then logged a else 0
    let high := fun a => if seen a then logged a else 1
    Fits seen logged low ∧ Fits seen logged high ∧
      ∀ r, Fits seen logged r → value p low ≤ value p r ∧ value p r ≤ value p high

end OfflineCoverage
