import Init

/-! CS-J-FAIR-0032. Robust opinion alignment for ordered language-model answers. -/
namespace Boundless.Curated.CS_J_FAIR_0032

-- Counts divided by mass form a CDF on the ordered answers 0 through last.
def cdf (mass last : Nat) (f : Nat → Nat) : Prop :=
  (∀ k, f k ≤ mass) ∧ (∀ k l, k ≤ l → f k ≤ f l) ∧ f last = mass

structure Task (X I : Type) where
  mass : Nat
  last : Nat
  prompt : I → X
  target : I → Nat → Nat
  tolerance : I → Nat
  drift : X → X → Nat

-- I indexes group, prompt and plausible population law jointly.
def valid {X I : Type} (t : Task X I) : Prop :=
  0 < t.mass ∧ (∀ i, cdf t.mass t.last (t.target i)) ∧
  (∀ x, t.drift x x = 0) ∧ (∀ x y, t.drift x y = t.drift y x) ∧
  ∀ x y z, t.drift x z ≤ t.drift x y + t.drift y z

-- One response law per prompt, independent of the group being evaluated.
def fair {X I : Type} (t : Task X I) (f : X → Nat → Nat) : Prop :=
  (∀ x, cdf t.mass t.last (f x)) ∧
  (∀ x y k, f x k ≤ f y k + t.drift x y) ∧
  ∀ i k, t.target i k ≤ f (t.prompt i) k + t.tolerance i ∧
    f (t.prompt i) k ≤ t.target i k + t.tolerance i

def compatible {X I : Type} (t : Task X I) : Prop :=
  ∀ i j k, t.target i k ≤ t.target j k + t.tolerance j +
    t.drift (t.prompt i) (t.prompt j) + t.tolerance i

/-- Pairwise feasibility and a simultaneously sharp lower CDF envelope,
including prompts without a reference group. -/
def OpenProblem : Prop :=
  ∀ (X I : Type) (t : Task X I), valid t →
    ((∃ f, fair t f) ↔ compatible t) ∧
    (compatible t → ∃ f, fair t f ∧ ∀ g, fair t g → ∀ x k, f x k ≤ g x k)

end Boundless.Curated.CS_J_FAIR_0032
