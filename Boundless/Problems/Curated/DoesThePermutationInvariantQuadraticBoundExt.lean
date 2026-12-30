import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# DB980: Worst-Case Contraction Rate Conjecture for Random-Permutation Coordinate Descent on Quadratics

Source: Donghwa Kim, Jaewook Lee, and Chulhee Yun,
"Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
Descent" (ICML 2025), `arXiv:2505.23152v1` [math.OC] (29 May 2025), Section 2,
Section 3.2 (Definition 3.2 & Theorem 3.3), and Section 4.1 (Conjecture 4.1).

Consider unconstrained quadratic minimization `f(x) = (1/2) xᵀ A x` on `ℝⁿ`, where the Hessian
`A ∈ 𝕊₊ⁿ` is positive definite and (without loss of generality by diagonal scaling,
Assumption 2.2) has unit diagonal `A i i = 1`, with minimum eigenvalue `σ = λ_min(A) ∈ (0, 1]`.
Random-permutation coordinate descent (RPCD) samples an independent uniformly random
permutation `p ∈ Sₙ` in each epoch `k` and sequentially applies exact coordinate updates
in order `p(0), ..., p(n - 1)`. Kim, Lee, and Yun proved that for permutation-invariant
diagonal blocks `A ∈ 𝒜_σ`, the asymptotic contraction rate satisfies the upper bound
`max((1 - 1/n)^n, (1 - σ/n)^(2n))`, and conjectured (Conjecture 4.1) that this bound holds
for all unit-diagonal positive-definite Hessians `A`.
-/

namespace DriveCurated.Batch230.DB980

open Matrix BigOperators

/-- One exact coordinate minimization step along coordinate `i` for a unit-diagonal
    quadratic `x ↦ (1/2) xᵀ A x`: replaces entry `x i` with `x i - (A *ᵥ x) i`. -/
def coordStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  Function.update x i (x i - (A.mulVec x) i)

/-- One full epoch of coordinate descent following permutation `p : Equiv.Perm (Fin n)`
    in order `p 0, p 1, ..., p (n - 1)`. -/
def rpcdEpoch {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (List.finRange n).foldl (fun acc k => coordStep A (p k) acc) x

/-- Explicit linear epoch transition matrix `T_{A, p}^{RPCD}` acting by `T.mulVec x = rpcdEpoch A p x`. -/
def rpcdMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun r c => rpcdEpoch A p (Pi.single c (1 : ℝ)) r)

/-- Matrix second-moment operator `ℳ_A^{RPCD}(X) = E_p[T_{A, p}ᵀ X T_{A, p}]` over uniform
    permutations `p ∈ Sₙ` (Section 2.3). -/
noncomputable def rpcdOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
    ∑ p : Equiv.Perm (Fin n), (rpcdMatrix A p)ᵀ * X * rpcdMatrix A p

/-- Expected squared Euclidean norm `E[‖x_K‖²]` after `K` i.i.d. uniform epochs of RPCD
    starting from `x₀`, given identically by `x₀ᵀ (ℳ_A^{RPCD})^K(I) x₀` (Section 2.3, Eq. 6). -/
noncomputable def expectedSqNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) (K : ℕ) : ℝ :=
  dotProduct x₀ (((rpcdOp A)^[K] (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x₀)

/-- `σ` is the minimum eigenvalue `λ_min(A)` of a real symmetric matrix `A`:
    `A - σ I` is positive semidefinite and `σ` is an eigenvalue of `A`. -/
def IsMinEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : Prop :=
  (A - σ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = σ • v

/-- **Open Problem DB980** (Kim, Lee, and Yun `arXiv:2505.23152v1`, Conjecture 4.1):
    For every dimension `n ≥ 1`, every `σ ∈ (0, 1]`, every unit-diagonal positive-definite
    matrix `A ∈ ℝ^{n × n}` with `λ_min(A) = σ`, and every nonzero initialization `x₀ ∈ ℝⁿ`,
    the asymptotic expected-iterate-norm contraction rate `limsup_{K→∞} (E[‖x_K‖²] / ‖x₀‖²)^(1/K)`
    of RPCD is at most `max((1 - 1/n)^n, (1 - σ/n)^(2n))`. -/
def RPCDQuadraticWorstCaseConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (σ : ℝ), 0 < σ → σ ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        A.PosDef → (∀ i : Fin n, A i i = 1) → IsMinEigenvalue A σ →
          ∀ (x₀ : Fin n → ℝ), x₀ ≠ 0 →
            ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀,
              expectedSqNorm A x₀ K ≤
                (max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) + ε) ^ K *
                  dotProduct x₀ x₀

/-- Sanity check: For `n = 1` and `A = I₁`, one epoch of RPCD maps every initial vector
    to `0` immediately (`coordStep` finds the exact minimizer in 1 update). -/
theorem sanity_rpcdEpoch_one (p : Equiv.Perm (Fin 1)) (x : Fin 1 → ℝ) :
    rpcdEpoch (1 : Matrix (Fin 1) (Fin 1) ℝ) p x = 0 := by
  ext i
  fin_cases i
  have hp0 : p 0 = 0 := Subsingleton.elim _ _
  simp [rpcdEpoch, coordStep, List.finRange_succ, hp0, Function.update_self]

end DriveCurated.Batch230.DB980
