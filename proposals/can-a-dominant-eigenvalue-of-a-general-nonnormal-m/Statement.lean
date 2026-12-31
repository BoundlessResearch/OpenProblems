/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B157ai-AS1298):
polylogarithmic matrix-vector (matvec) query complexity for approximating a dominant
eigenvalue of a general nonnormal diagonalizable matrix.

Noah Amsel et al., Linear Systems and Eigenvalue Problems: Open Questions from a Simons
Workshop (arXiv:2602.05394v3, 5 Feb 2026, Complexity and Linear Algebra program, Fall
2025), Problem 3.9 (posed by R. Shah). Verbatim: `Is there an algorithm that uses
poly(log(n·κ_V), 1/ε) matrix-vector products with A and returns λ so that
|λ - λ'| ≤ ε|λ_1|, where λ' is any eigenvalue of A with |λ'| ≥ (1-ε)|λ_1|?` Here A is a
general (possibly nonnormal) diagonalizable matrix with eigenvector condition number κ_V and
dominant eigenvalue λ_1. Known related results give only lower bounds; no such upper bound
is known.

`Goal` states the existence of such a randomized adaptive matvec algorithm, with query
budget `poly(log(n·κ), 1/ε)` and success probability `≥ 2/3`.

Modelling choices:
* `AdaptiveMatVecAlgo` is a uniform, adaptive `T`-query algorithm with a finite random seed
  space `Fin S`: query `vₜ` depends on the seed and the prior matvec responses, and the
  algorithm is fixed before the matrix instance (quantified before `A`).
* `IsDiagonalizableWithCond` gives a constructive witness `A = V diag(ev) V⁻¹` with
  `κ_V = ‖V‖₂‖V⁻¹‖₂ ≤ κ`.
* Success probability `≥ 2/3` is encoded by counting the fraction of seeds for which the
  output is within `ε|λ_max|` of some eigenvalue of magnitude `≥ (1-ε)|λ_max|`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped Classical BigOperators

namespace Boundless.Problems.Curated.DominantEigenvalueMatVec

/-- Squared Euclidean norm `‖v‖₂²` of a complex vector `v ∈ ℂ^n`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2)

/-- Induced 2-norm bound `‖M‖₂ ≤ B` for a complex `n × n` matrix `M`. -/
def MatNormLe {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (B : ℝ) : Prop :=
  B ≥ 0 ∧ ∀ v : Fin n → ℂ, vecNormSq (M.mulVec v) ≤ B ^ 2 * vecNormSq v

/-- Constructive diagonalizability witness `A = V · diag(ev) · V⁻¹` with eigenvector
    condition number `κ_V = ‖V‖₂‖V⁻¹‖₂ ≤ κ`. -/
def IsDiagonalizableWithCond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ev : Fin n → ℂ) (kappa : ℝ) : Prop :=
  kappa ≥ 1 ∧
  ∃ (V Vinv : Matrix (Fin n) (Fin n) ℂ) (b1 b2 : ℝ),
    V * Vinv = 1 ∧ Vinv * V = 1 ∧
    A = V * Matrix.diagonal ev * Vinv ∧
    MatNormLe V b1 ∧ MatNormLe Vinv b2 ∧ b1 * b2 ≤ kappa

/-- Complex modulus `|z| = √(z.re² + z.im²)`. -/
def cMod (z : ℂ) : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)

/-- Maximum eigenvalue magnitude `max_i |ev_i|`. -/
def maxEigMod {n : ℕ} (_hn : n ≥ 1) (ev : Fin n → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ i : Fin n, r = cMod (ev i) }

/-- Constructive adaptive `T`-query matvec algorithm with finite random seed space `Fin S`:
    at step `t < T` the query vector depends on the seed and the prior responses, and the
    algorithm outputs an eigenvalue estimate in `ℂ`. -/
structure AdaptiveMatVecAlgo (n T S : ℕ) where
  queryVec : Fin S → (t : ℕ) → (Fin t → (Fin n → ℂ)) → (Fin n → ℂ)
  output : Fin S → (Fin T → (Fin n → ℂ)) → ℂ

/-- Execution of an `AdaptiveMatVecAlgo` on `A` with seed `seed`, returning the sequence of
    matvec responses `wₜ = A · vₜ`. -/
def runMatVecHistory {n T S : ℕ} (alg : AdaptiveMatVecAlgo n T S)
    (A : Matrix (Fin n) (Fin n) ℂ) (seed : Fin S) :
    (t : ℕ) → Fin t → (Fin n → ℂ)
  | 0 => Fin.elim0
  | t + 1 => fun idx =>
      if h : idx.1 < t then
        runMatVecHistory alg A seed t ⟨idx.1, h⟩
      else
        A.mulVec (alg.queryVec seed t (runMatVecHistory alg A seed t))

/-- Output eigenvalue estimate of `alg` on `A` under seed `seed`. -/
def AdaptiveMatVecAlgo.eval {n T S : ℕ} (alg : AdaptiveMatVecAlgo n T S)
    (A : Matrix (Fin n) (Fin n) ℂ) (seed : Fin S) : ℂ :=
  alg.output seed (runMatVecHistory alg A seed T)

/-- **Polylogarithmic matvec complexity for a dominant eigenvalue of a nonnormal matrix**
    (R. Shah, Simons NLA workshop Problem 3.9, arXiv:2602.05394v3). Is there a randomized
    adaptive matvec algorithm using `poly(log(n·κ), 1/ε)` products with `A` returning `z`
    within `ε|ev_max|` of some eigenvalue `ev_i` with `|ev_i| ≥ (1-ε)|ev_max|`, with
    probability `≥ 2/3`? -/
def Goal : Prop :=
  ∃ (C p1 p2 : ℕ), C ≥ 1 ∧
    ∀ (n : ℕ) (hn : n ≥ 2) (kappa eps : ℝ),
      kappa ≥ 1 → 0 < eps → eps < 1 →
      ∃ (T S : ℕ) (alg : AdaptiveMatVecAlgo n T S),
        S ≥ 1 ∧
        (T : ℝ) ≤ (C : ℝ) *
          ((Real.log ((n : ℝ) * kappa) + 1) ^ p1) * ((1 / eps) ^ p2) ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ),
          IsDiagonalizableWithCond A ev kappa →
          (3 * (Finset.univ.filter fun seed : Fin S =>
            ∃ i : Fin n,
              cMod (ev i) ≥ (1 - eps) * maxEigMod (by omega) ev ∧
              cMod (alg.eval A seed - ev i) ≤ eps * maxEigMod (by omega) ev).card : ℝ) ≥
            2 * (S : ℝ)

end Boundless.Problems.Curated.DominantEigenvalueMatVec
