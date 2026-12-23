/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B145fm-FM486): must a
primitive non-deficient number have a prime-power component below twice its radical?

Question (Joshua Zelinsky, "Must a primitive non-deficient number have a component not much larger
than its radical?", arXiv:2005.12115; Journal of Integer Sequences, Vol. 29 (2026): "We conjecture
that in fact one can always find an i such that p_i^{a_i+1} < 2p_1p_2p_3...p_k"). Zelinsky proves
the weaker bound p_i^{a_i+1} < 2k·rad(N); the sharpening to 2·rad(N) is checked only in special
cases (e.g. k = 3, 4) and is open.

What `Goal` states: for every primitive non-deficient number `N` there is a prime `p` dividing `N`
with exact exponent `a = v_p(N)` (i.e. `p^a ∣ N` and `¬ p^{a+1} ∣ N`) such that
`p^{a+1} < 2 · rad(N)`, where `rad(N)` is the product of the distinct primes dividing `N`.

Modelling choices:
* `sumDivisors n = ∑_{d ∣ n} d` (`σ(n)`); `IsNonDeficient n` is `2 ≤ n ∧ 2n ≤ σ(n)`.
* `IsPrimitiveNonDeficient n`: `n` is non-deficient and every proper divisor is deficient
  (`σ(d) < 2d`).
* `radical n` is the product of the distinct primes dividing `n` (via `Nat.divisors`).
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.PrimitiveNonDeficientRadical

/-- Sum of positive divisors `σ(n)` of a natural number `n`. -/
def sumDivisors (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- `n ≥ 2` is non-deficient if `σ(n) ≥ 2n`. -/
def IsNonDeficient (n : ℕ) : Prop :=
  2 ≤ n ∧ 2 * n ≤ sumDivisors n

/-- `n` is primitive non-deficient if it is non-deficient and every proper divisor `d` is
    deficient (`σ(d) < 2d`). -/
def IsPrimitiveNonDeficient (n : ℕ) : Prop :=
  IsNonDeficient n ∧ ∀ d ∈ Nat.properDivisors n, sumDivisors d < 2 * d

/-- Radical `rad(n) = ∏_{p ∣ n, p prime} p` of a natural number `n`. -/
def radical (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter Nat.Prime).prod id

/-- **Open problem** (Zelinsky, arXiv:2005.12115): for every primitive non-deficient number
`N = p₁^{a₁} ⋯ p_k^{a_k}`, there is a prime factor `p ∣ N` with exact exponent `a = v_p(N)` such
that `p^{a+1} < 2 · rad(N)` (sharpening the proved bound `p^{a+1} < 2k · rad(N)`). -/
def Goal : Prop :=
  ∀ N : ℕ, IsPrimitiveNonDeficient N →
    ∃ p a : ℕ, Nat.Prime p ∧ 1 ≤ a ∧ p ^ a ∣ N ∧ ¬ (p ^ (a + 1) ∣ N) ∧
      p ^ (a + 1) < 2 * radical N

end Boundless.Problems.Curated.PrimitiveNonDeficientRadical
