/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.EswarathasanLevine

/-- Positive indices `n` whose `n`-th harmonic number `H_n` has reduced numerator divisible by `p`. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- Eswarathasan–Levine finiteness conjecture: `J_p` is finite for every prime `p`. -/
def Goal : Prop :=
  ∀ p : ℕ, p.Prime → (harmonicNumDivisibleSet p).Finite

end Boundless.Problems.FormalConjectures.EswarathasanLevine
