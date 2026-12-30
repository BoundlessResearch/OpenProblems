import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hadamard-like {-1, 0, 1}-orthogonal matrices with an all-ones column (Conjecture 2)

Primary source: Nathaniel Johnston and Sarah Plosker,
"Laplacian {-1,0,1}- and {-1,1}-diagonalizable graphs",
arXiv:2308.15611v2 (26 Oct 2024), Theorem 3 and Conjecture 2.

Statement: By Theorem 3, an `n`-vertex connected graph (or `K_n`) has `{-1, 0, 1}`-bandwidth 1
if and only if there exists an `n × n` matrix `P` with entries in `{-1, 0, 1}`, all columns
nonzero and mutually orthogonal (hence `P` is invertible), and at least one column equal to
the all-ones vector `1`. Conjecture 2 asserts that such a matrix exists if and only if
`n = 1`, `n = 2`, or `4 ∣ n` (for `n ≥ 1`).

Modelling: columns are indexed by `Fin n`, entries are integers, and the all-ones column is
required to exist (at any position), as in Theorem 3(a). `Goal` is the full iff statement
(both directions are open). Small cases agree: `n = 1, 2` have examples, `n = 3` has none.
-/

namespace Boundless.Problems.Curated.TernaryOrthogonalOnesColumn

open Finset

/-- `P` is an `n × n` matrix over `ℤ` with entries in `{-1, 0, 1}`, nonzero mutually
orthogonal columns, and column `0` equal to the all-ones vector (without loss of generality
by column permutation). -/
def IsTernaryOrthWithOnes {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, P i j = -1 ∨ P i j = 0 ∨ P i j = 1) ∧
  (∀ j : Fin n, ∃ i : Fin n, P i j ≠ 0) ∧
  (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∑ i : Fin n, P i j₁ * P i j₂ = 0) ∧
  (∃ j₀ : Fin n, ∀ i : Fin n, P i j₀ = 1)

/-- Conjecture 2: for every positive integer `n ≥ 1`, there exists an `n × n` `{-1, 0, 1}`-matrix
with nonzero mutually orthogonal columns and an all-ones column if and only if
`n = 1`, `n = 2`, or `4 ∣ n`. -/
def Goal : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ P : Matrix (Fin n) (Fin n) ℤ, IsTernaryOrthWithOnes P) ↔
      (n = 1 ∨ n = 2 ∨ 4 ∣ n)

end Boundless.Problems.Curated.TernaryOrthogonalOnesColumn
