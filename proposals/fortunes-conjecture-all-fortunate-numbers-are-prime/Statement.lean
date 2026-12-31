/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/FortuneConjecture.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.FortuneConjecture

open Nat

lemma exists_one_lt_prime_add (N : ℕ) : ∃ m, 1 < m ∧ Nat.Prime (N + m) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 2)
  refine ⟨p - N, by omega, ?_⟩
  have hsum : N + (p - N) = p := by omega
  rw [hsum]
  exact hp_prime

/-- The `n`-th Fortunate number (0-indexed): least `m > 1` with `p_{n+1}# + m` prime. -/
noncomputable def fortunateNumber (n : ℕ) : ℕ :=
  Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime n)))

/-- Fortune's conjecture: every Fortunate number is prime. -/
def Goal : Prop :=
  ∀ n : ℕ, (fortunateNumber n).Prime

end Boundless.Problems.FormalConjectures.FortuneConjecture
