import Init

/-! CS-H-CI-0102. Testing sufficiency on a held-out randomized text panel.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_H_CI_0102

abbrev Text := List Bool
abbrev Bits (n : Nat) := Fin n → Bool
abbrev World := Text → Rat
def prob (x : Rat) := 0 ≤ x ∧ x ≤ 1
def valid (p : World) := ∀ x, prob (p x)

structure Panel (n : Nat) where
  repr : Text → Nat
  text : Fin n → Bool → Text
  distinct : ∀ i a j b, text i a = text j b → i = j ∧ a = b
  collision : ∀ i a j b, repr (text i a) = repr (text j b) ↔ i = j
  block : Fin n → Fin n
  gap : Fin n → Rat
  signal : ∀ i, 0 < gap i ∧ gap i ≤ 1

variable {n : Nat}

def sufficient (d : Panel n) (p : World) :=
  ∃ f : Nat → Rat, ∀ i a, p (d.text i a) = f (d.repr (d.text i a))

def effect (d : Panel n) (p : World) (i : Fin n) :=
  p (d.text i true) - p (d.text i false)

-- The block direction is unknown. Magnitudes are either specified or
-- bounded below, with no restriction on the nuisance means beyond validity.
def alternative (d : Panel n) (exactGap : Bool) (p : World) :=
  ∃ s : Bits n, ∀ i,
    let z := if s (d.block i) then effect d p i else -effect d p i
    if exactGap then z = d.gap i else d.gap i ≤ z

def sumBits : (n : Nat) → (Bits n → Rat) → Rat
  | 0,f => f (fun _ => false)
  | m+1,f => sumBits m (fun b => f (Fin.cases false b)) +
             sumBits m (fun b => f (Fin.cases true b))

def product (f : Fin n → Rat) := ((List.finRange n).map f).prod
def total (f : Fin n → Rat) := ((List.finRange n).map f).sum
def bern (b : Bool) (p : Rat) := if b then p else 1-p

-- Independent assignment bits x and conditionally independent human labels y.
abbrev Test (n : Nat) := Bits n → Bits n → Rat
def legal (t : Test n) := ∀ x y, prob (t x y)
def reject (d : Panel n) (p : World) (t : Test n) :=
  sumBits n (fun x => sumBits n (fun y =>
    t x y * product (fun i => bern (y i) (p (d.text i (x i)))))) / 2^n

def controls (d : Panel n) (alt : World → Prop) (t : Test n) (a b : Rat) :=
  legal t ∧ (∀ p, valid p → sufficient d p → reject d p t ≤ a) ∧
    (∀ p, valid p → alt p → 1 - reject d p t ≤ b)

def minimax (d : Panel n) (alt : World → Prop) (v : Rat) :=
  (∃ t a b, controls d alt t a b ∧ a+b = v) ∧
  ∀ t a b, controls d alt t a b → v ≤ a+b

-- Reference mixture for the exact-gap minimax identity only.
def mixture (d : Panel n) (z : Bits n) :=
  sumBits n (fun s => product (fun i =>
    if z i = s (d.block i) then (1+d.gap i)/2 else (1-d.gap i)/2)) / 2^n

def overlap (d : Panel n) :=
  sumBits n (fun z => min (1/2^n) (mixture d z))

def pairs (d : Panel n) (f : Fin n → Fin n → Rat) :=
  total fun i => total fun j =>
    if i.val < j.val ∧ d.block i = d.block j then f i j else 0

def information (d : Panel n) :=
  pairs d (fun i j => (d.gap i * d.gap j)^2)

def signed (x y : Bits n) (i : Fin n) : Rat := if x i = y i then 1 else -1

def quadratic (d : Panel n) : Test n := fun x y =>
  let z := signed x y
  let u := pairs d (fun i j => d.gap i * d.gap j * z i * z j)
  if information d ≤ 2*u then 1 else 0

/-- Worst-case type-I plus worst-case type-II error. Constants are
uniform over all held-out representations, partitions and signal profiles. -/
def OpenProblem : Prop :=
  let c : Rat := 1/16
  let C : Rat := 4096
  ∀ n : Nat, 0 < n → ∀ d : Panel n,
    (∀ p, sufficient d p ↔ ∀ i, effect d p i = 0) ∧
    minimax d (fun p => ¬ sufficient d p) 1 ∧
    minimax d (alternative d true) (overlap d) ∧
    ((∀ i j, d.block i = d.block j → i = j) →
      minimax d (alternative d false) 1) ∧
    (information d ≤ c →
      ∀ t a b, controls d (alternative d false) t a b → 3/4 ≤ a+b) ∧
    (C ≤ information d →
      ∃ a b, controls d (alternative d false) (quadratic d) a b ∧ a+b ≤ 1/4)

end Boundless.Curated.CS_H_CI_0102
