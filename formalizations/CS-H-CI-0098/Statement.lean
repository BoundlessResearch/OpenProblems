import Init

/-! CS-H-CI-0098. Matched experimental design for causal judgments. -/
namespace Boundless.Curated.CS_H_CI_0098

def Cell : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cell n

def corner : (n : Nat) → Bool → Cell n
  | 0, _ => ()
  | n+1, b => (b, corner n b)

abbrev Table (n : Nat) := Cell n → Int

-- A true bit selects a difference. False holds the factor at baseline.
def effects : (n : Nat) → Table n → Table n
  | 0, f => f
  | n+1, f => fun (b,x) =>
    if b then effects n (fun y => f (true,y) - f (false,y)) x
    else effects n (fun y => f (false,y)) x

def reconstruct : (n : Nat) → Table n → Table n
  | 0, c => c
  | n+1, c => fun (b,x) =>
    reconstruct n (fun y => c (false,y)) x +
      if b then reconstruct n (fun y => c (true,y)) x else 0

def total : (n : Nat) → Table n → Int
  | 0, c => c ()
  | n+1, c => total n (fun x => c (false,x)) + total n (fun x => c (true,x))

-- Each output batch is scored twice. The first bit never reaches the generator.
structure Paired where
  proxy : Int
  expert : Int

-- Role, wording, knowledge, reasoning, prior in that order.
abbrev Panel := Cell 5 → Paired

def score (p : Panel) : Table 6 := fun (g,x) =>
  if g then (p x).expert else (p x).proxy

def sameEffects (p q : Panel) : Prop :=
  ∀ x, x ≠ corner 6 false → effects 6 (score p) x = effects 6 (score q) x

/-- Exact recovery, attribution of the endpoint gap and a necessary and
sufficient observation design for identifying all nonconstant effects. -/
def OpenProblem : Prop :=
  (∀ p : Panel, reconstruct 6 (effects 6 (score p)) = score p ∧
    score p (corner 6 true) - score p (corner 6 false) =
      total 6 (effects 6 (score p)) - effects 6 (score p) (corner 6 false)) ∧
  (∀ p q : Panel, sameEffects p q ↔ ∃ k : Int, ∀ x, score p x = score q x + k) ∧
  (∀ observed : Cell 6 → Prop,
    (∀ p q : Panel, (∀ x, observed x → score p x = score q x) → sameEffects p q) ↔
    ∀ x, observed x)

end Boundless.Curated.CS_H_CI_0098
