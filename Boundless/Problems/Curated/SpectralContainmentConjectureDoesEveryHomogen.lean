/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B195ai-AS1559): the
spectral containment conjecture of Blekherman, Kummer, Sanyal, Shu and Sun.

A homogeneous multiaffine polynomial `p = ∑_{|J| = k} c_J ∏_{i ∈ J} x_i` on `ℝⁿ` has the minor
lift `P(X) = ∑_{|J| = k} c_J det X_{J,J}` on symmetric matrices. If `p` is real stable, `P` is
hyperbolic with respect to the identity (arXiv:2112.13321, Theorem 2.1). `p` has the spectral
containment property (Definition 2.7) if every symmetric `A` in the closed hyperbolicity cone
`H(P)` has some ordering of its eigenvalues lying in the closed hyperbolicity cone `H(p)`.
Conjecture 2.10 / 9.6: every homogeneous multiaffine stable polynomial has this property.

Formalisation choices:
* `p` is given by its coefficients `c J` on `k`-subsets `J`; `1 ≤ k ≤ n`.
* Stability: `p(z) ≠ 0` whenever all `Im z_i > 0`. The coefficients of a nonzero stable
  homogeneous multiaffine polynomial share a sign, so after replacing `p` by `-p` (which changes
  neither stability nor the cones) we may assume `p(1, …, 1) > 0`; this is required.
* With `p(e) > 0`, the closed hyperbolicity cone in direction `e` is `{x | p(x + t e) > 0 ∀ t > 0}`;
  this is used for `H(p)` (with `e = 1`) and for `H(P)` (with `e = I`, where `P(I) = p(1) > 0`).
* "Some eigenvalue vector" is an ordering `σ` of Mathlib's eigenvalue family of `A`.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Boundless.Problems.Curated.SpectralContainmentMultiaffineStable

/-- `p(x) = ∑_{|J| = k} c_J ∏_{i ∈ J} x_i` at a real vector. -/
def evalR (n k : ℕ) (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), c J * ∏ i ∈ J, x i

/-- `p(z)` at a complex vector. -/
def evalC (n k : ℕ) (c : Finset (Fin n) → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (c J : ℂ) * ∏ i ∈ J, z i

/-- The minor lift `P(X) = ∑_{|J| = k} c_J det X_{J,J}`. -/
def minorLift (n k : ℕ) (c : Finset (Fin n) → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    c J * (X.submatrix (fun i : {i : Fin n // i ∈ J} => i.1)
      (fun j : {j : Fin n // j ∈ J} => j.1)).det

/-- Real stability, normalised so that `p(1, …, 1) > 0`. -/
def IsStable (n k : ℕ) (c : Finset (Fin n) → ℝ) : Prop :=
  0 < evalR n k c (fun _ => 1) ∧
    ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).im) → evalC n k c z ≠ 0

/-- `x` lies in the closed hyperbolicity cone of `p` in direction `(1, …, 1)`. -/
def InConeP (n k : ℕ) (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < evalR n k c (fun i => t + x i)

/-- `A` lies in the closed hyperbolicity cone of the minor lift in direction `I`. -/
def InConeLift (n k : ℕ) (c : Finset (Fin n) → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < minorLift n k c (t • (1 : Matrix (Fin n) (Fin n) ℝ) + A)

/-- Conjecture 2.10 of arXiv:2112.13321: every homogeneous multiaffine stable polynomial has the
spectral containment property. -/
def Goal : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ c : Finset (Fin n) → ℝ, IsStable n k c →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian), InConeLift n k c A →
      ∃ σ : Equiv.Perm (Fin n), InConeP n k c (fun i => hA.eigenvalues (σ i))

end Boundless.Problems.Curated.SpectralContainmentMultiaffineStable
