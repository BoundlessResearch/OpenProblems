/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B171ai-AS1437): Bourin's
Conjecture A on monotone pairs and normal matrices.

Sources: J.-C. Bourin, "A Journey into Matrix Analysis" (habilitation thesis), arXiv:2307.03064,
§1.1: "Conjecture A. Let `Z ∈ 𝕄_n` be a normal matrix. If `(A,B)` is a monotone pair in `𝕄_n^+`,
then, for all symmetric norms, `‖AZB‖ ≤ √2 ‖ZAB‖`." J.-C. Bourin and E.-Y. Lee, "Matrix Triangle
Inequalities: Past, Present, and Future", arXiv:2610.30538v1 (October 2026), Remark 3.17 restates
it (citing Bourin, Linear Algebra Appl. 292 (1999)) right after Theorem 3.7, the Hilbert–Schmidt
case `‖AZB‖₂ ≤ ‖ZAB‖₂` for normal `Z`. A monotone pair (Definition 3.6 there) is
`A = f(C)`, `B = g(C)` for a Hermitian `C` and non-decreasing `f, g`.

What `Goal` states: for every `n`, every monotone pair `(A, B)` of positive semidefinite `n × n`
complex matrices, every normal `Z` and every unitarily invariant norm `ν` on `𝕄_n`,
`ν(AZB) ≤ √2 · ν(ZAB)`.

Modelling choices:
* Normality of `Z` is required, as in the source. The submitted statement quantified over all `Z`
  and is false: for `A = B = diag(1, ε)` and `Z = E₁₂` one has `AZB = ε E₁₂` and `ZAB = ε² E₁₂`.
* A monotone pair in `𝕄_n^+` is written as `A = U diag(a) U*`, `B = U diag(b) U*` with one unitary
  `U` and non-negative, non-increasing `a, b`. This is equivalent to Definition 3.6 with `A, B ≥ 0`:
  diagonalising `C` with its eigenvalues in non-increasing order makes `f` and `g` of them
  non-increasing; conversely take `C = U diag(n - 1, …, 1, 0) U*` and let `f`, `g` interpolate
  `a`, `b` monotonically.
* A symmetric norm is a norm `ν` on `𝕄_n` with `ν(UXV) = ν(X)` for all unitaries `U, V`; it is
  given as a function with the norm axioms stated explicitly, so no norm instance is fixed.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Boundless.Problems.Curated.BourinMonotonePairNormalNorm

open Matrix

/-- `n × n` complex matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- `(A, B)` is a monotone pair in `𝕄_n^+`: simultaneously unitarily diagonalisable with
non-negative eigenvalue lists that are both non-increasing in the same basis. -/
def IsMonotonePair {n : ℕ} (A B : Mat n) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ Antitone a ∧ Antitone b ∧
    A = (U : Mat n) * diagonal (fun i => (a i : ℂ)) * star (U : Mat n) ∧
    B = (U : Mat n) * diagonal (fun i => (b i : ℂ)) * star (U : Mat n)

/-- `Z` is normal. -/
def IsNormalMat {n : ℕ} (Z : Mat n) : Prop :=
  star Z * Z = Z * star Z

/-- `ν` is a symmetric (unitarily invariant) norm on `𝕄_n`. -/
def IsSymmetricNorm {n : ℕ} (ν : Mat n → ℝ) : Prop :=
  (∀ X, ν X = 0 → X = 0) ∧
  (∀ (c : ℂ) X, ν (c • X) = ‖c‖ * ν X) ∧
  (∀ X Y, ν (X + Y) ≤ ν X + ν Y) ∧
  (∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) X, ν ((U : Mat n) * X * (V : Mat n)) = ν X)

/-- Bourin's Conjecture A: `‖AZB‖ ≤ √2 ‖ZAB‖` for monotone pairs `(A, B)` in `𝕄_n^+`, normal `Z`
and every symmetric norm. -/
def Goal : Prop :=
  ∀ (n : ℕ) (A B Z : Mat n), IsMonotonePair A B → IsNormalMat Z →
    ∀ ν : Mat n → ℝ, IsSymmetricNorm ν →
      ν (A * Z * B) ≤ Real.sqrt 2 * ν (Z * A * B)

end Boundless.Problems.Curated.BourinMonotonePairNormalNorm
