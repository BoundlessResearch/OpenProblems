/-
Boundless Curated (Drive, B189ai-AS1546): is the Ehlich–Wojtas maximal-determinant bound asymptotically
tight for `n ≡ 2 (mod 4)`?

Source: R. Egan, I. S. Kotsireas, S. London and P. Ó Catháin, Recent progress in the construction of
Hadamard matrices, arXiv:2610.27175 (v1, v2), Problem 7, second question: "Does `D_n / W_n → 1` as
`n → ∞` through all `n ≡ 2 mod 4`?" Here `D_n = max {|det M| : M ∈ {±1}^{n×n}}` and
`W_n = (2n - 2)(n - 2)^{(n-2)/2}` is the Ehlich–Wojtas bound. The survey notes the best general bound is
`D_n / W_n > 1/π` (Brent–Osborn–Smith, when a Hadamard matrix of order `n - 2` exists).

`Goal` formalizes ONLY this `n ≡ 2 (mod 4)` half of Problem 7; the first question of Problem 7
(`n ≡ 3 mod 4`, ratio `D_n / E_n` to Ehlich's bound) is not formalized here.

Formalisation choices: `n = 4k + 2`; sign matrices are `Matrix (Fin n) (Fin n) Bool` (`true ↦ 1`,
`false ↦ -1`), so `D_n` is a finite `sup'` with no junk values; `W_n = (8k + 2) (4k)^{2k}` with natural
exponent `2k`. The statement is a `Filter.Tendsto` to `1` as `k → ∞`.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Classical

namespace Boundless.Problems.Curated.EhlichWojtasAsymptotic

/-- Convert a Boolean matrix to a `{-1, +1}`-valued real matrix. -/
def toSignMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if B i j then 1 else -1

/-- The maximal determinant `D_n = max { |det M| : M ∈ {-1, +1}^{n×n} }`. -/
noncomputable def maxSignDet (n : ℕ) : ℝ :=
  (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool)).sup'
    ⟨fun _ _ => true, Finset.mem_univ _⟩
    (fun B => |(toSignMatrix B).det|)

/-- The Ehlich–Wojtas bound `W_{4k+2} = (8k + 2) (4k)^{2k}` for order `n = 4k + 2`. -/
def ehlichWojtasBound (k : ℕ) : ℝ :=
  ((8 * k + 2 : ℕ) : ℝ) * ((4 * k : ℕ) : ℝ) ^ (2 * k)

/-- `D_{4k+2} / W_{4k+2} → 1` as `k → ∞`. -/
def Goal : Prop :=
  Filter.Tendsto (fun k : ℕ => maxSignDet (4 * k + 2) / ehlichWojtasBound k) Filter.atTop (nhds 1)

end Boundless.Problems.Curated.EhlichWojtasAsymptotic
