/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B192ai-AS1554): Veselov's
conjecture on the zeros of Wronskian Hermite polynomials.

For a partition `λ = (λ₁ ≥ λ₂ ≥ ⋯ ≥ λ_r ≥ 1)` the generalized (Wronskian) Hermite polynomial is
`H_λ = Wr[H_{λ_r}, H_{λ_{r-1}+1}, …, H_{λ₁+r-1}]`, the Wronskian of physicists' Hermite
polynomials (Kuijlaars–Milson, arXiv:1412.6364, (2.1)). Veselov conjectured that every zero of
`H_λ` other than `z = 0` is simple (Kuijlaars–Milson, Conjecture 2.4; recorded in
Felder–Hemery–Veselov, arXiv:1005.2695). Wu–Zhang (arXiv:2607.29027, 2026) still describe it as
open. `Goal` asserts the conjecture.

Formalisation choices:
* `hermite n` is the physicists' Hermite polynomial `H_n ∈ ℂ[X]`, given by the recurrence
  `H₀ = 1`, `H₁ = 2X`, `H_{n+2} = 2X·H_{n+1} - 2(n+1)·H_n`.
* A partition of length `r ≥ 1` is an antitone `part : Fin r → ℕ` with all parts `≥ 1`
  (`part 0 = λ₁`). Row `i` of the Wronskian matrix holds the derivatives of `H_{part i + (r-1-i)}`,
  and entry `(i, j)` is the `j`-th derivative. Reordering rows or transposing changes the
  determinant at most by a sign, which does not affect zeros or their multiplicities.
* "Simple zero" is expressed as: `H_λ(z) = 0` implies `H_λ'(z) ≠ 0`. The zero at the origin is
  excluded (it can have multiplicity a triangular number greater than one, e.g. `λ = (2,1)`).
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic

namespace Boundless.Problems.Curated.VeselovWronskianHermite

open Polynomial

/-- Physicists' Hermite polynomial `H_n` over `ℂ`. -/
noncomputable def hermite : ℕ → ℂ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => C 2 * X * hermite (n + 1) - C (2 * ((n + 1 : ℕ) : ℂ)) * hermite n

/-- The Wronskian Hermite polynomial `H_λ` of a partition given by its parts `part 0 ≥ part 1 ≥ ⋯`:
the determinant of the matrix whose `(i, j)` entry is the `j`-th derivative of
`H_{part i + (r - 1 - i)}`. -/
noncomputable def wronskianHermite {r : ℕ} (part : Fin r → ℕ) : ℂ[X] :=
  Matrix.det (fun i j : Fin r => derivative^[j.val] (hermite (part i + (r - 1 - i.val))))

/-- Veselov's conjecture: for every partition `λ` with at least one part, every nonzero zero of
`H_λ` is simple. -/
def Goal : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ part : Fin r → ℕ, (∀ i, 1 ≤ part i) → Antitone part →
    ∀ z : ℂ, z ≠ 0 → (wronskianHermite part).eval z = 0 →
      (derivative (wronskianHermite part)).eval z ≠ 0

end Boundless.Problems.Curated.VeselovWronskianHermite
