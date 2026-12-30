/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B177ai-AS1498): Frobenius's
Uniqueness Conjecture for Markov numbers — the largest member of a Markov triple
`x² + y² + z² = 3xyz` determines the triple up to permutation.

Source: Yasuaki Gyoda, "An Introduction to the Lagrange and Markov Spectra through the Lens of
Generalized Markov Numbers", arXiv:2609.28097v1 (23 Sep 2026), Conjecture 1.1.20 (originally
G. Frobenius, 1913). Verbatim: "For any Markov number c, a positive integer solution of the Markov
equation whose largest component is c is uniquely determined up to permutation of its components."

Open status: this Sep-2026 survey states the conjecture "remains open in full generality".

CAVEAT (import as OPEN): an UNREFEREED preprint by R. A. Gore, arXiv:2506.04299 (Jun 2025), CLAIMS a
resolution, but it is not accepted and the Sep-2026 primary source above postdates it and still
treats the conjecture as open; Tao–Yang (arXiv:2510.10151) only prove non-partition-regularity, not
uniqueness. The problem is therefore recorded as open with this note.

What `Goal` states: a normalized Markov triple is `(a, b, c)` with `0 < a ≤ b ≤ c` solving
`a² + b² + c² = 3abc`; given the largest coordinate `c`, the smaller two `(a, b)` are unique.

Modelling choices:
* Uniqueness "up to permutation" is captured by normalizing to `a ≤ b ≤ c`: two normalized triples
  with the same `c` must agree in `a` and `b`.
* Positivity `0 < a` excludes the degenerate all-zero solution; `a ≤ b ≤ c` fixes the ordering.
-/
import Mathlib.Data.Nat.Basic

namespace Boundless.Problems.Curated.FrobeniusMarkovUniqueness

/-- A normalized Markov triple `(a, b, c)` of positive integers with `a ≤ b ≤ c` satisfying the
Markov Diophantine equation `a² + b² + c² = 3 * a * b * c`. -/
def IsMarkovTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- Frobenius's Uniqueness Conjecture: the largest coordinate `c` of a normalized Markov triple
determines the triple `(a, b, c)` uniquely. -/
def Goal : Prop :=
  ∀ a₁ b₁ a₂ b₂ c : ℕ,
    IsMarkovTriple a₁ b₁ c → IsMarkovTriple a₂ b₂ c → a₁ = a₂ ∧ b₁ = b₂

end Boundless.Problems.Curated.FrobeniusMarkovUniqueness
