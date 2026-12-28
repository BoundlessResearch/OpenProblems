/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B197ai-AS1561): the
signature conjecture for main eigenvalues (Akbari, Kumar, Mohar and Pragada).

An eigenvalue `μ` of a real symmetric matrix `A` is main if its eigenspace is not orthogonal to
the all-ones vector, i.e. some eigenvector `v` for `μ` has `∑ v_i ≠ 0`. A signature of a graph
`G` is a map `σ : E(G) → {±1}`; the signed adjacency matrix has entry `σ(uv)` on edges and `0`
elsewhere. Conjecture 1.7 of arXiv:2609.27046: for every connected graph `G` of order `n ≥ 3`
there is a signature `σ` such that all eigenvalues of `(G, σ)` are main. It relaxes the 2021
switching conjecture of Akbari et al. (which allows only signatures arising from switchings and
excludes `K_2` and `K_4 - e`); on trees every signature is a switching.

Formalisation choices:
* A signature is a symmetric real function on vertex pairs equal to `±1` on edges and `0` on
  non-edges (in particular on the diagonal); the signed adjacency matrix is `Matrix.of σ`.
* "All eigenvalues are main" ranges over real eigenvalues (the matrix is symmetric, so every
  eigenvalue is real).
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.SignatureConjectureMainEigenvalues

/-- `σ` is a signature of `G`: symmetric, `±1` on edges, `0` on non-edges. -/
def IsSignature {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, σ u v = σ v u) ∧
  (∀ u v, G.Adj u v → σ u v = 1 ∨ σ u v = -1) ∧
  (∀ u v, ¬ G.Adj u v → σ u v = 0)

/-- `μ` is an eigenvalue of `A`. -/
def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = μ • v

/-- `μ` is a main eigenvalue of `A`: some eigenvector for `μ` has nonzero coordinate sum. -/
def IsMainEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, A.mulVec v = μ • v ∧ ∑ i, v i ≠ 0

/-- Conjecture 1.7 of arXiv:2609.27046. -/
def Goal : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
    ∃ σ : Fin n → Fin n → ℝ, IsSignature G σ ∧
      ∀ μ : ℝ, IsEigenvalue (Matrix.of σ) μ → IsMainEigenvalue (Matrix.of σ) μ

end Boundless.Problems.Curated.SignatureConjectureMainEigenvalues
