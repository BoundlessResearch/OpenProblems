/-
Boundless Curated (Drive, B189ai-AS1547): does a 128-modular Hadamard matrix exist at every order
divisible by 4?

Source: R. Egan, I. S. Kotsireas, S. London and P. Ó Catháin, Recent progress in the construction of
Hadamard matrices, arXiv:2610.27175 (v1, v2), Problem 10: "Does a 128-modular Hadamard matrix exist at
every order divisible by 4?" Following Marrero and Butson, an `m`-modular Hadamard matrix of order `N`
is an `N × N` `{±1}`-matrix `H` with `H Hᵀ ≡ N I (mod m)` entrywise. Sibling: Problem 11 (`m = 7`).

`Goal`: for every `n ≥ 1` there is a `4n × 4n` integer `±1` matrix `H` with
`(H Hᵀ) i j ≡ 4n · [i = j] (mod 128)` for all `i j`. The congruence is `Int.ModEq` written with the
scoped notation `[ZMOD 128]` (hence `open Int`).
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

open scoped Matrix
open Int

namespace Boundless.Problems.Curated.ModularHadamard128

/-- A `128`-modular Hadamard matrix exists at every order `4n`, `n ≥ 1`. -/
def Goal : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (H * Hᵀ) i j ≡ (if i = j then (4 * n : ℤ) else 0) [ZMOD 128]

end Boundless.Problems.Curated.ModularHadamard128
