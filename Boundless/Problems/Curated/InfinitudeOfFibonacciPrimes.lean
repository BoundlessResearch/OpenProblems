/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FibonacciPrimes.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.FibonacciPrimes

/-- There are infinitely many Fibonacci numbers that are prime. -/
def Goal : Prop :=
  {n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite

end Boundless.Problems.FormalConjectures.FibonacciPrimes
