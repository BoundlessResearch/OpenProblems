/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Dickson.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.Dickson

/-- Dickson's conjecture: every admissible finite set of linear forms `a_i * n + b_i` (`a_i ≥ 1`)
    simultaneously takes prime values for infinitely many `n : ℕ`. -/
def Goal : Prop :=
  ∀ fs : Finset (ℕ × ℤ),
    (∀ ab ∈ fs, 1 ≤ ab.1) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ ab ∈ fs, ¬((p : ℤ) ∣ (ab.1 : ℤ) * n + ab.2)) →
    {n : ℕ | ∀ ab ∈ fs,
      0 < (ab.1 : ℤ) * n + ab.2 ∧ ((ab.1 : ℤ) * n + ab.2).natAbs.Prime}.Infinite

end Boundless.Problems.FormalConjectures.Dickson
