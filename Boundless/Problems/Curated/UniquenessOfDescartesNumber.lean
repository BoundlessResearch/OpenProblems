/-
Formalized open problem adapted from Google DeepMind's Formal Conjectures (Apache-2.0):
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/DescartesNumber.lean
-/
import Mathlib

namespace Boundless.Problems.FormalConjectures.DescartesNumber

open scoped ArithmeticFunction.sigma

/-- Descartes's 1638 example `3^2 * 7^2 * 11^2 * 13^2 * 22021 = 198585576189`. -/
def descartesExample : ℕ := 198585576189

/-- `(m, w)` is a Descartes factorization if `w` is composite, `m * w` is odd,
    `gcd(m, w) = 1`, and `σ(m) * (w + 1) = 2 * m * w`. -/
def IsDescartesFactorization (m w : ℕ) : Prop :=
  1 < w ∧ ¬w.Prime ∧ Odd (m * w) ∧ Nat.Coprime m w ∧ σ 1 m * (w + 1) = 2 * m * w

/-- `n` is a Descartes number if it admits a Descartes factorization. -/
def IsDescartesNumber (n : ℕ) : Prop :=
  ∃ m w : ℕ, n = m * w ∧ IsDescartesFactorization m w

/-- Uniqueness conjecture: Descartes's 1638 number is the only Descartes number. -/
def Goal : Prop :=
  ∀ n : ℕ, IsDescartesNumber n → n = descartesExample

end Boundless.Problems.FormalConjectures.DescartesNumber
