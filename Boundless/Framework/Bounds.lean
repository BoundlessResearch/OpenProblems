/-
Boundless Research — shared monotonicity predicates for upper/lower bound families.
-/

namespace Boundless.Bounds

/-- An upper-bound family `P` is closed upwards: if `a ≤ b` and `P a`, then `P b`. -/
def UpperClosed {α : Type u} [LE α] (P : α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, a ≤ b → P a → P b

/-- A lower-bound family `P` is closed downwards: if `b ≤ a` and `P a`, then `P b`. -/
def LowerClosed {α : Type u} [LE α] (P : α → Prop) : Prop :=
  ∀ ⦃a b : α⦄, b ≤ a → P a → P b

end Boundless.Bounds
