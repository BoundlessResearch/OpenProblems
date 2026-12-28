/-
Boundless Curated (Drive, B189ai-AS1548): is there an infinite arithmetic progression of Hadamard
orders `4(a + b k)`?

Source: R. Egan, I. S. Kotsireas, S. London and P. Ó Catháin, Recent progress in the construction of
Hadamard matrices, arXiv:2610.27175 (v1, v2), Problem 12: "Is there an infinite arithmetic progression
`{a + b k : k ≥ 0}` of positive integers such that a Hadamard matrix of order `4(a + b k)` exists for
every `k`?" The Hadamard conjecture would imply a positive answer; no positive-density family of known
Hadamard orders exists (de Launey–Gordon density-zero bounds). Alexeev–Jasper–Mixon give an arithmetic
progression only for APPROXIMATE Hadamard matrices, which is a different question.

`Goal`: there are `a, b ≥ 1` such that for every `k` some `4(a + bk) × 4(a + bk)` integer `±1` matrix
`H` satisfies `H Hᵀ = 4(a + bk) · I` exactly over `ℤ`. The guards `a, b ≥ 1` exclude the degenerate
constant (`b = 0`) and zero-order (`a = 0`) progressions.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

open scoped Matrix

namespace Boundless.Problems.Curated.HadamardArithmeticProgression

/-- Some infinite arithmetic progression `a + b k` has a Hadamard matrix of order `4(a + b k)` for
every `k ≥ 0`. -/
def Goal : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ k : ℕ, ∃ H : Matrix (Fin (4 * (a + b * k))) (Fin (4 * (a + b * k))) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * Hᵀ = ((4 * (a + b * k) : ℕ) : ℤ) •
        (1 : Matrix (Fin (4 * (a + b * k))) (Fin (4 * (a + b * k))) ℤ)

end Boundless.Problems.Curated.HadamardArithmeticProgression
