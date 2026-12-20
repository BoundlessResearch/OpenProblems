import Std

namespace BinaryResponse

/-- Rows describe binary outputs with a shared positive denominator.
    err0 and err1 count the wrong output in each row. -/
structure Channel where
  den : Nat
  err0 : Nat
  err1 : Nat
  positive : 0 < den
  valid0 : err0 ≤ den
  valid1 : err1 ≤ den

/-- Pointwise privacy in both directions, with likelihood ratio at most 3. -/
def private3 (c : Channel) : Prop :=
  c.den - c.err0 ≤ 3 * c.err1 ∧ c.err1 ≤ 3 * (c.den - c.err0) ∧
  c.den - c.err1 ≤ 3 * c.err0 ∧ c.err0 ≤ 3 * (c.den - c.err1)

def worst (c : Channel) : Nat := max c.err0 c.err1

def LowerBound : Prop := ∀ c : Channel, private3 c → c.den ≤ 4 * worst c
def UpperBound : Prop := ∃ c : Channel, private3 c ∧ 4 * worst c ≤ c.den

theorem lower : LowerBound := by
  intro c hc
  have hp := hc.1
  have h0 := Nat.le_max_left c.err0 c.err1
  have h1 := Nat.le_max_right c.err0 c.err1
  unfold worst
  omega

theorem upper : UpperBound := by
  exact ⟨⟨4, 1, 1, by decide, by decide, by decide⟩, by unfold private3; decide, by decide⟩

end BinaryResponse
