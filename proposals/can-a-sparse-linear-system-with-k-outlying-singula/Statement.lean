/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B158ai-AS1309):
fast solving of a sparse linear system `A x = b` with `k` outlying singular values in
`O~(k^ω + nnz(A)·κ)` arithmetic operations.

Noah Amsel et al., Linear Systems and Eigenvalue Problems: Open Questions from a Simons
Workshop (arXiv:2602.05394v3, Complexity and Linear Algebra program, Fall 2025),
Problem 2.5 (posed by M. Dereziński). Verbatim: `Can we solve an (n, k, 0, κ) linear
system Ax = b to high accuracy using O~(k^ω + nnz(A)·κ) arithmetic operations?` Here an
`(n, k, 0, κ)` system has `A ∈ ℝ^{n×n}` with at most `k` large outlying singular values
above a bulk condition number `κ = σ_{k+1}/σ_n`, `ω` is the matrix-multiplication
exponent, and `O~` hides polylog factors. Known methods (conjugate gradient / LSQR, or
deflation) do not decouple the `k`-dimensional outlier work `k^ω` from the sparsity cost
`nnz(A)·κ`; no algorithm meeting the target is known (DS25/arXiv:2405.05865 give
`O(k^ω)+O~(n²κ)` with no `nnz` term).

`Goal` states the existence of such a uniform real-RAM arithmetic solver: a program of
length `O~((k^ω + nnz(A)·κ)·polylog(n,κ,1/ε))` that, fixed in advance of the instance,
drives the residual below `ε²‖b‖₂²`.

IMPORTANT CAVEAT (Lean vs. source). The source leaves the matrix-multiplication exponent
`ω` general (any admissible `2 ≤ ω ≤ 3`, in particular the classical `ω = 3`). This Lean
`Goal` instead BAKES IN a concrete range `2 ≤ ω < 2.372` (the current best upper bound on
`ω`), i.e. it asserts the existence of some such `ω` together with the solver. A proof of
`Goal` is therefore (at most) as hard as the source question for the current `ω`; the
source formulation for general/classical `ω` is not captured here.

Modelling choices:
* `IsOutlyingLinearSystem k hk κ A` is a constructive `(n, k, 0, κ)` SVD outlier witness:
  `A = U·diag(s)·Vᵀ` with `U, V` orthogonal, singular values sorted `s₀ ≥ … ≥ s_{n-1} > 0`
  and bulk condition number `s_k / s_{n-1} ≤ κ` (at most `k` large outliers).
* `RealOp` / `evalRealProg` fix an exact real-RAM arithmetic instruction set (add, sub,
  mul, div, const, conditional-on-positive); this is the right cost model for counting
  "arithmetic operations".
* `OutlyingLinearSolver` is a uniform solver family whose program depends only on the sizes
  `(n, k, nnz, κ, ε)`, so it is fixed before the instance `(A, b)`; the input `(A, b)` is
  loaded into memory (`b` then the row-major entries of `A`) and the output read from fixed
  addresses. The operation count is the program length.
* Guards `n ≥ 2`, `1 ≤ k < n`, `κ ≥ 1`, `0 < ε < 1/2`, `s_i > 0`, `‖b‖₂² > 0` rule out
  degenerate instances; the residual bound `‖A x̂ - b‖₂² ≤ ε²‖b‖₂²` is nontrivial (the
  trivial output `x̂ = 0` fails it since `ε < 1/2`).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Classical BigOperators

namespace Boundless.Problems.Curated.FastSparseOutlyingSolve

/-- Squared Euclidean norm `‖v‖₂²` on `ℝ^n`. -/
def vecNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Number of nonzero entries `nnz(A)` of a real `n × n` matrix `A`. -/
def nnzCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 ≠ 0)).card

/-- Constructive `(n, k, 0, κ)` outlying-singular-value structure for a matrix
    `A ∈ ℝ^{n × n}`: `A = U · diag(s) · Vᵀ` with `U, V` orthogonal, positive singular values
    sorted `s₀ ≥ s₁ ≥ … ≥ s_{n-1} > 0`, and bulk condition number `s_k / s_{n-1} ≤ κ`
    (at most `k` large outlying singular values). -/
def IsOutlyingLinearSystem {n : ℕ} (k : ℕ) (hk : k < n) (kappa : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  kappa ≥ 1 ∧
  ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
    U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
    V * V.transpose = 1 ∧ V.transpose * V = 1 ∧
    A = U * Matrix.diagonal s * V.transpose ∧
    (∀ i : Fin n, s i > 0) ∧
    (∀ i j : Fin n, i ≤ j → s j ≤ s i) ∧
    s ⟨k, hk⟩ / s ⟨n - 1, by omega⟩ ≤ kappa

/-- Constructive real-RAM arithmetic instruction set for sparse linear solvers. -/
inductive RealOp where
  | add : ℕ → ℕ → RealOp
  | sub : ℕ → ℕ → RealOp
  | mul : ℕ → ℕ → RealOp
  | div : ℕ → ℕ → RealOp
  | const : ℝ → RealOp
  | condPos : ℕ → ℕ → ℕ → RealOp

/-- Constructive execution of a `RealOp` program. -/
def evalRealProg : List RealOp → (ℕ → ℝ) → ℕ → (ℕ → ℝ)
  | [], mem, _ => mem
  | op :: rest, mem, pc =>
      let v : ℝ := match op with
        | RealOp.add a b => mem a + mem b
        | RealOp.sub a b => mem a - mem b
        | RealOp.mul a b => mem a * mem b
        | RealOp.div a b => if mem b = 0 then 0 else mem a / mem b
        | RealOp.const c => c
        | RealOp.condPos t a b => if mem t > 0 then mem a else mem b
      evalRealProg rest (Function.update mem pc v) (pc + 1)

/-- Uniform arithmetic solver family taking `(A, b)` (for given `(n, k, nnz, κ, ε)`) and
    outputting an approximate solution vector `x̂ ∈ ℝ^n`. The program depends only on the
    sizes `(n, k, nnz, κ, ε)`, so it is fixed before the instance. -/
structure OutlyingLinearSolver where
  prog : ℕ → ℕ → ℕ → ℝ → ℝ → List RealOp
  outAddr : (n : ℕ) → Fin n → ℕ

/-- Constructive execution of `OutlyingLinearSolver` on `(A, b)`: `b` is loaded into memory
    addresses `0 .. n-1`, the row-major entries of `A` into `n .. n + n² - 1`, the program
    runs, and the output is read from the fixed addresses `outAddr`. -/
def OutlyingLinearSolver.solve (S : OutlyingLinearSolver) {n : ℕ}
    (k nnz : ℕ) (kappa eps : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Fin n → ℝ :=
  let initMem : ℕ → ℝ := fun idx =>
    if h1 : idx < n then b ⟨idx, h1⟩
    else if h2 : idx - n < n * n then
      let m := idx - n
      have hn : n > 0 := by
        by_contra h0
        have : n = 0 := by omega
        subst this; simp at h2
      A ⟨m / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)⟩
        ⟨m % n, Nat.mod_lt m hn⟩
    else 0
  let finalMem := evalRealProg (S.prog n k nnz kappa eps) initMem (n + n * n)
  fun i => finalMem (S.outAddr n i)

/-- **Fast sparse linear solving with `k` outlying singular values** (M. Dereziński, Simons
    NLA workshop Problem 2.5, arXiv:2602.05394v3). Is there a uniform real-RAM solver that
    solves every `(n, k, 0, κ)` system `A x = b` to relative accuracy `ε` using
    `O~((k^ω + nnz(A)·κ)·polylog(n, κ, 1/ε))` arithmetic operations?

    CAVEAT: the Lean bakes in `2 ≤ ω < 2.372`; the source leaves `ω` general (see the file
    header). -/
def Goal : Prop :=
  ∃ (S : OutlyingLinearSolver) (C cLog : ℝ) (omega : ℝ),
    C > 0 ∧ cLog ≥ 1 ∧ 2 ≤ omega ∧ omega < 2.372 ∧
    ∀ (n k : ℕ) (hk : k < n), n ≥ 2 → k ≥ 1 →
    ∀ (kappa eps : ℝ), kappa ≥ 1 → 0 < eps → eps < 1 / 2 →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      IsOutlyingLinearSystem k hk kappa A →
      vecNormSq b > 0 →
      let nnz := nnzCount A
      ((S.prog n k nnz kappa eps).length : ℝ) ≤
        C * (((k : ℝ) ^ omega) + (nnz : ℝ) * kappa) *
          (Real.log ((n : ℝ) * kappa / eps) + 1) ^ cLog ∧
      let xHat := S.solve k nnz kappa eps A b
      vecNormSq (A.mulVec xHat - b) ≤ (eps ^ 2) * vecNormSq b

end Boundless.Problems.Curated.FastSparseOutlyingSolve
