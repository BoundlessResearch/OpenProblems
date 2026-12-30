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
`nnz(A)·κ`; no algorithm meeting the target is known (Dereziński, Musco, and Yang,
arXiv:2405.05865 Theorem 1.1 achieve `O~(n^{2.065} + k^ω)` with no `κ` factor, while
Dereziński and Yang, arXiv:2312.08893 / STOC 2024 achieve `O~((n² + n·k^{ω-1}) log(1/ε))`,
both with dense terms rather than `nnz(A)·κ`).

`Goal` states the existence of such a uniform real-RAM arithmetic solver: a program of
length `O~((k^ω + nnz(A)·κ)·polylog(n,κ,1/ε))` with sparse COO input and indirect
addressing that, fixed in advance of the instance, drives the residual below `ε²‖b‖₂²`.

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
* `RealOp` / `evalRealProg` fix an exact real-RAM instruction set over a real memory bank
  `rmem : ℕ → ℝ` and an integer index memory bank `imem : ℕ → ℕ`, with real arithmetic
  (`add`, `sub`, `mul`, `div`, `const`, `condPos`), integer index arithmetic (`iadd`,
  `isub`, `imul`, `iconst`), and indirect memory access (`loadInd`, `storeInd`, `iloadInd`,
  `istoreInd`).
* `OutlyingLinearSolver` is a uniform solver family whose program depends only on the sizes
  `(n, k, nnz, κ, ε)`, so it is fixed before the instance `(A, b)`. The input `A` is supplied
  in canonical sparse COO format (`cooEntries A` of length `nnz`): `b` is loaded into
  `rmem[0..n-1]`, nonzero values into `rmem[n..n+nnz-1]`, row indices into `imem[0..nnz-1]`,
  and column indices into `imem[nnz..2*nnz-1]`. With indirect addressing, sparse
  matrix-vector products `A v` and `Aᵀ v` take `O(nnz)` operations without reading `O(n²)`
  dense entries. The operation count is the program length.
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

/-- Canonical row-major sparse COO list of nonzero entries `(row, col, val)` of `A`. -/
def cooEntries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : List (ℕ × ℕ × ℝ) :=
  (List.range n).flatMap fun i =>
    (List.range n).filterMap fun j =>
      if hi : i < n then
        if hj : j < n then
          let v := A ⟨i, hi⟩ ⟨j, hj⟩
          if v ≠ 0 then some (i, j, v) else none
        else none
      else none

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

/-- Constructive real-RAM arithmetic instruction set with integer index memory and indirect
    addressing (`loadInd`, `storeInd`, `iloadInd`, `istoreInd`) for sparse linear solvers. -/
inductive RealOp where
  | add : ℕ → ℕ → ℕ → RealOp
  | sub : ℕ → ℕ → ℕ → RealOp
  | mul : ℕ → ℕ → ℕ → RealOp
  | div : ℕ → ℕ → ℕ → RealOp
  | const : ℕ → ℝ → RealOp
  | condPos : ℕ → ℕ → ℕ → ℕ → RealOp
  | loadInd : ℕ → ℕ → ℕ → RealOp
  | storeInd : ℕ → ℕ → ℕ → RealOp
  | iadd : ℕ → ℕ → ℕ → RealOp
  | isub : ℕ → ℕ → ℕ → RealOp
  | imul : ℕ → ℕ → ℕ → RealOp
  | iconst : ℕ → ℕ → RealOp
  | iloadInd : ℕ → ℕ → ℕ → RealOp
  | istoreInd : ℕ → ℕ → ℕ → RealOp

/-- Execution state of the real-RAM: real memory `rmem` and integer index memory `imem`. -/
structure RealRAMState where
  rmem : ℕ → ℝ
  imem : ℕ → ℕ

/-- Constructive execution of a `RealOp` program on `(rmem, imem)`. -/
def evalRealProg : List RealOp → RealRAMState → RealRAMState
  | [], st => st
  | op :: rest, st =>
      let st' : RealRAMState := match op with
        | RealOp.add dst a b =>
            { st with rmem := Function.update st.rmem dst (st.rmem a + st.rmem b) }
        | RealOp.sub dst a b =>
            { st with rmem := Function.update st.rmem dst (st.rmem a - st.rmem b) }
        | RealOp.mul dst a b =>
            { st with rmem := Function.update st.rmem dst (st.rmem a * st.rmem b) }
        | RealOp.div dst a b =>
            let q := if st.rmem b = 0 then 0 else st.rmem a / st.rmem b
            { st with rmem := Function.update st.rmem dst q }
        | RealOp.const dst c =>
            { st with rmem := Function.update st.rmem dst c }
        | RealOp.condPos dst t a b =>
            let v := if st.rmem t > 0 then st.rmem a else st.rmem b
            { st with rmem := Function.update st.rmem dst v }
        | RealOp.loadInd dst base idxAddr =>
            { st with rmem := Function.update st.rmem dst (st.rmem (base + st.imem idxAddr)) }
        | RealOp.storeInd base idxAddr src =>
            { st with rmem := Function.update st.rmem (base + st.imem idxAddr) (st.rmem src) }
        | RealOp.iadd dst a b =>
            { st with imem := Function.update st.imem dst (st.imem a + st.imem b) }
        | RealOp.isub dst a b =>
            { st with imem := Function.update st.imem dst (st.imem a - st.imem b) }
        | RealOp.imul dst a b =>
            { st with imem := Function.update st.imem dst (st.imem a * st.imem b) }
        | RealOp.iconst dst v =>
            { st with imem := Function.update st.imem dst v }
        | RealOp.iloadInd dst base idxAddr =>
            { st with imem := Function.update st.imem dst (st.imem (base + st.imem idxAddr)) }
        | RealOp.istoreInd base idxAddr src =>
            { st with imem := Function.update st.imem (base + st.imem idxAddr) (st.imem src) }
      evalRealProg rest st'

/-- Uniform arithmetic solver family taking `(A, b)` (for given `(n, k, nnz, κ, ε)`) and
    outputting an approximate solution vector `x̂ ∈ ℝ^n`. The program depends only on the
    sizes `(n, k, nnz, κ, ε)`, so it is fixed before the instance. -/
structure OutlyingLinearSolver where
  prog : ℕ → ℕ → ℕ → ℝ → ℝ → List RealOp
  outAddr : (n : ℕ) → Fin n → ℕ

/-- Constructive execution of `OutlyingLinearSolver` on sparse COO input `(A, b)`:
    `b` is loaded into `rmem[0..n-1]`, nonzero values of `A` into `rmem[n..n+nnz-1]`,
    row indices into `imem[0..nnz-1]`, and column indices into `imem[nnz..2*nnz-1]`.
    The program runs with indirect addressing and the output is read from `outAddr`. -/
def OutlyingLinearSolver.solve (S : OutlyingLinearSolver) {n : ℕ}
    (k nnz : ℕ) (kappa eps : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Fin n → ℝ :=
  let entries := cooEntries A
  let m := entries.length
  let initRMem : ℕ → ℝ := fun idx =>
    if h1 : idx < n then b ⟨idx, h1⟩
    else if idx - n < m then (entries.getD (idx - n) (0, 0, 0)).2.2
    else 0
  let initIMem : ℕ → ℕ := fun idx =>
    if idx < m then (entries.getD idx (0, 0, 0)).1
    else if idx - m < m then (entries.getD (idx - m) (0, 0, 0)).2.1
    else 0
  let finalSt := evalRealProg (S.prog n k nnz kappa eps) ⟨initRMem, initIMem⟩
  fun i => finalSt.rmem (S.outAddr n i)

/-- **Fast sparse linear solving with `k` outlying singular values** (M. Dereziński, Simons
    NLA workshop Problem 2.5, arXiv:2602.05394v3). Is there a uniform real-RAM solver (with
    sparse COO input and indirect addressing) that solves every `(n, k, 0, κ)` system
    `A x = b` to relative accuracy `ε` using `O~((k^ω + nnz(A)·κ)·polylog(n, κ, 1/ε))`
    arithmetic operations?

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
