/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B156fm-FM509): the generalized
Erdős–Sierpiński conjecture for the sum-of-divisors function.

Source: A. Fatehizadeh and F. Luca, On the Divisibility Relation `σ(n) ∣ σ(n+h)` and a Generalized
Erdős–Sierpiński Conjecture (arXiv:2609.04980, 2026), abstract and Section 5.3: "We conjecture that
`σ(n+h) = kσ(n)` has infinitely many positive integer solutions for every fixed `h, k ≥ 1`."
The case `h = k = 1` is the classical question of Erdős and Sierpiński whether `σ(n) = σ(n+1)` for
infinitely many `n`, which is open; the paper proves that the solutions of `σ(n+h) = λσ(n)` have
density zero and, under Schinzel's Hypothesis H, gives infinitely many solutions of
`σ(n+1) = 2σ(n)`.

What `Goal` states: for all integers `h ≥ 1` and `k ≥ 1` the set of positive integers `n` with
`σ(n+h) = k·σ(n)` is infinite (unbounded). It is the full generalized conjecture, which is stronger
than the classical case `h = k = 1`.

Formalisation choices: `σ` is Mathlib's `ArithmeticFunction.sigma 1`; "infinitely many" is written
as "for every `N` there is a solution `n ≥ N`".
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Boundless.Problems.Curated.GeneralizedErdosSierpinskiSigma

open ArithmeticFunction

/-- The generalized Erdős–Sierpiński conjecture: `σ(n+h) = k σ(n)` has infinitely many solutions
for every `h, k ≥ 1`. -/
def Goal : Prop :=
  ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ sigma 1 (n + h) = k * sigma 1 n

end Boundless.Problems.Curated.GeneralizedErdosSierpinskiSigma
