/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BetrothedNumbers.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.BetrothedNumbers

open scoped ArithmeticFunction.sigma

/-- Two natural numbers `m` and `n` are betrothed if `σ(m) = σ(n) = m + n + 1`. -/
structure IsBetrothed (m n : ℕ) : Prop where
  left : σ 1 m = m + n + 1
  right : σ 1 n = m + n + 1

/-- Infinitude of betrothed (quasi-amicable) number pairs. -/
def Goal : Prop :=
  {p : ℕ × ℕ | p.1 < p.2 ∧ IsBetrothed p.1 p.2}.Infinite

end Boundless.Problems.FormalConjectures.BetrothedNumbers
