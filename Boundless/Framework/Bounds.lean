/-
Boundless.Framework.Bounds — bound families with a proved orientation.

A problem whose answer is a value in an ordered set states two families of propositions:
`Upper b` ("the value is at most b") and `Lower b` ("the value is at least b"). A bound record proof
certifies one member of a family, and the checker accepts it only when it strictly improves the
record (a smaller upper bound, a larger lower bound). That rule is sound only if weakening a bound
preserves truth: `Upper` must be closed upwards and `Lower` closed downwards. Every record family on
the site comes with a proof of this, `<family>_closed`, checked against the definitions below
(tools/validate_problem.py pins it with `example : UpperClosed <family> := <theorem>`).

Core Lean only, so the featured problem files (which import only `Std`) can use it.
-/

namespace Boundless.Bounds

/-- An upper-bound family: if the value is at most `a`, it is at most every `b ≥ a`. -/
def UpperClosed {α : Type} [LE α] (P : α → Prop) : Prop :=
  ∀ a b : α, a ≤ b → P a → P b

/-- A lower-bound family: if the value is at least `a`, it is at least every `b ≤ a`. -/
def LowerClosed {α : Type} [LE α] (P : α → Prop) : Prop :=
  ∀ a b : α, b ≤ a → P a → P b

end Boundless.Bounds
