/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B153fm-FM503): the Chen–Zhu
sandwich for primes of the form `a x + b y` below the Frobenius number.

Question (Yong-Gao Chen and Hui Zhu, "Primes of the form ax+by", arXiv:2506.03620): for coprime
positive integers `a, b` let `T(a,b) = {a x + b y : x, y ∈ ℤ_{≥0}}` and `s(a,b) = a b - a - b`, and let
`π(a,b)` be the number of primes in `T(a,b)` that are `≤ s(a,b)`. The paper proves
`π(a,b) > 0.005 s(a,b)/log s(a,b)` for `b > a ≥ 3` and conjectures
`(13/66) π(s(a,b)) ≤ π(a,b) ≤ (1/2) π(s(a,b))` for all coprime `b > a ≥ 3`.

What `Goal` states: for all coprime `3 ≤ a < b`, both inequalities hold, with `π(s(a,b))` the
ordinary prime-counting function at `s(a,b)`.

Modelling choices:
* `frobeniusNumber a b = a*b - a - b` in `ℕ`; truncated subtraction is harmless because
  `a ≥ 3`, `b > a` give `a*b ≥ a + b`.
* `inSemigroup a b n` is `∃ x y : ℕ, a*x + b*y = n`, membership in `T(a,b)`; decidability is
  taken classically (the counting Finsets are noncomputable).
* `primeCount N` counts primes `≤ N`; `semigroupPrimeCount a b` counts primes `p ≤ s(a,b)` in
  `T(a,b)`, exactly the paper's `π(a,b)`.
* The numerical check over coprime `3 ≤ a < b < 90` (not a proof) found minimum ratio
  `π(a,b)/π(s(a,b)) = 0.2` at `(3,16)` and maximum `0.5` at `(3,5)`.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.PrimesAxBySandwich

open Classical

/-- Frobenius number `s(a, b) = a * b - a - b`. -/
def frobeniusNumber (a b : ℕ) : ℕ := a * b - a - b

/-- `n` belongs to the numerical semigroup `T(a, b) = {a*x + b*y : x, y ≥ 0}`. -/
def inSemigroup (a b n : ℕ) : Prop :=
  ∃ x y : ℕ, a * x + b * y = n

/-- Prime-counting function `π(N)`: the number of primes `≤ N`. -/
noncomputable def primeCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter Nat.Prime).card

/-- `π(a, b)`: the number of primes `p ≤ s(a, b)` lying in `T(a, b)`. -/
noncomputable def semigroupPrimeCount (a b : ℕ) : ℕ :=
  ((Finset.range (frobeniusNumber a b + 1)).filter
    (fun p => Nat.Prime p ∧ inSemigroup a b p)).card

/-- Chen–Zhu conjecture: `(13/66) π(s(a,b)) ≤ π(a,b) ≤ (1/2) π(s(a,b))` for coprime `3 ≤ a < b`. -/
def Goal : Prop :=
  ∀ a b : ℕ, 3 ≤ a → a < b → Nat.Coprime a b →
    (13 : ℝ) / 66 * (primeCount (frobeniusNumber a b) : ℝ) ≤ (semigroupPrimeCount a b : ℝ) ∧
    (semigroupPrimeCount a b : ℝ) ≤ (1 : ℝ) / 2 * (primeCount (frobeniusNumber a b) : ℝ)

end Boundless.Problems.Curated.PrimesAxBySandwich
