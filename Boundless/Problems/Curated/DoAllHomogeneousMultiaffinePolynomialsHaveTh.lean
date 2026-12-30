/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B196ai-AS1560): the
Schur–Horn property conjecture of Blekherman, Kummer, Sanyal, Shu and Sun.

For a homogeneous multiaffine `p = ∑_{|J| = k} c_J ∏_{i ∈ J} x_i` with minor lift
`P(X) = ∑_{|J| = k} c_J det X_{J,J}`, `p` has the Schur–Horn property (arXiv:2112.13321,
Section 7.4) if `max_{π ∈ S_n} p(π λ) = max_{U ∈ O(n)} P(U X Uᵀ)` for every symmetric `X` with
eigenvalue vector `λ`; equivalently `max_π p(π λ) ≥ P(X)` for every symmetric `X`. The classical
Schur–Horn theorem is the case `k = 1`. Conjecture 9.10: all homogeneous multiaffine polynomials
have the Schur–Horn property.

Formalisation choices:
* The equivalent form `∃ π, P(X) ≤ p(π λ)` is stated (the source states the equivalence).
* Coefficients are arbitrary reals (no stability assumption); `1 ≤ k ≤ n`.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Boundless.Problems.Curated.SchurHornPropertyMultiaffine

/-- `p(x) = ∑_{|J| = k} c_J ∏_{i ∈ J} x_i`. -/
def evalR (n k : ℕ) (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), c J * ∏ i ∈ J, x i

/-- The minor lift `P(X) = ∑_{|J| = k} c_J det X_{J,J}`. -/
def minorLift (n k : ℕ) (c : Finset (Fin n) → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    c J * (X.submatrix (fun i : {i : Fin n // i ∈ J} => i.1)
      (fun j : {j : Fin n // j ∈ J} => j.1)).det

/-- Conjecture 9.10 of arXiv:2112.13321: every homogeneous multiaffine polynomial has the
Schur–Horn property. -/
def Goal : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
    ∀ (c : Finset (Fin n) → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsHermitian),
      ∃ σ : Equiv.Perm (Fin n), minorLift n k c X ≤ evalR n k c (fun i => hX.eigenvalues (σ i))

end Boundless.Problems.Curated.SchurHornPropertyMultiaffine
