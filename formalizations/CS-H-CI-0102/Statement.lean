import Init

/-! CS-H-CI-0102. One randomized text per representation-matched pair. -/
namespace Boundless.Curated.CS_H_CI_0102

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def sum : (n : Nat) → (Bits n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))

def xorBits : (n : Nat) → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, (x,xs), (y,ys) => (xor x y, xorBits n xs ys)

-- Each pair has a fixed binary label for each of its two versions.
def observe : (n : Nat) → Bits n → Bits n → Bits n → Bits n
  | 0, _, _, _ => ()
  | n+1, (a,u), (b,v), (x,xs) => (if x then b else a, observe n u v xs)

abbrev Test (n : Nat) := Bits n → Bits n → Nat

def legal (n d : Nat) (t : Test n) := ∀ x y, t x y ≤ d

-- Rejection probabilities use denominator d. Error sums use d times 2^n.
def sizeBound (n : Nat) (t : Test n) (a : Nat) :=
  ∀ y, sum n (fun x => t x (observe n y y x)) ≤ a

def missBound (n d : Nat) (t : Test n) (b : Nat) :=
  ∀ u v, u ≠ v → sum n (fun x => d - t x (observe n u v x)) ≤ b

-- Every pair changes label. The orientation vector belongs to S.
def restricted (n d : Nat) (s : Bits n → Bool) (t : Test n) (b : Nat) :=
  ∀ z, s z = true → sum n (fun x => d - t x (xorBits n x z)) ≤ b

def count (n : Nat) (s : Bits n → Bool) := sum n (fun z => if s z then 1 else 0)

-- A known random orientation independent of assignment, with integer weights.
def overlap (n : Nat) (w : Bits n → Nat) :=
  sum n (fun z => min (sum n w) (2^n * w z))

def miss (n d : Nat) (w : Bits n → Nat) (t : Test n) :=
  sum n (fun x => sum n (fun z => w z * (d - t x (xorBits n x z))))

def randomRisk (n d : Nat) : Prop :=
  ∀ w : Bits n → Nat, 0 < sum n w →
    (∀ a t, legal n d t → sizeBound n t a →
      d * overlap n w ≤ sum n w * a + miss n d w t) ∧
    (∃ t a, legal n d t ∧ sizeBound n t a ∧
      d * overlap n w = sum n w * a + miss n d w t)

def OpenProblem : Prop :=
  ∀ n d : Nat, 0 < n → 0 < d →
    (∀ a b t, legal n d t → sizeBound n t a → missBound n d t b →
      d * 2^n ≤ a+b) ∧
    (∃ t, legal n d t ∧ sizeBound n t 0 ∧ missBound n d t (d * 2^n)) ∧
    randomRisk n d ∧
    ∀ s : Bits n → Bool,
      (∀ a b t, legal n d t → sizeBound n t a → restricted n d s t b →
        d * count n s ≤ a+b) ∧
      (∃ t, legal n d t ∧ sizeBound n t (d * count n s) ∧ restricted n d s t 0)

end Boundless.Curated.CS_H_CI_0102
