/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B154ai-AS1263): is the
`Ω(√n)` distortion lower bound for sorting-based permutation-invariant embeddings tight?

Question (Dym, Wellershoff, Tsoukanis, Levy and Balan, "Quantitative Bounds for Sorting-Based
Permutation-Invariant Embeddings", arXiv:2510.22186v3, end of Sec. 3.3): for `A ∈ ℝ^{d×D}` the
embedding `β_A(X) = (↓(X a_1), …, ↓(X a_D))` of `ℝ^{n×d}/S_n` (columnwise sorting of the
projections `X a_k`) has bi-Lipschitz distortion `Ω(√n)` for every `A` (Theorem 18), while the best
constructions (Theorems 14–15) give `O(n²)`. Can one reach `Õ(√n)` or even `O(√n)`?

What `Goal` states: for every `d ≥ 2` there is `K > 0` such that for every `n ≥ 1` some `D ≥ 1`,
`A ∈ ℝ^{d×D}` and constants `0 < C₁ ≤ C₂` with `C₂ / C₁ ≤ K √n` make `β_A` bi-Lipschitz, i.e.
`C₁ dist(X, Y) ≤ ‖β_A X − β_A Y‖_F ≤ C₂ dist(X, Y)` for all `X, Y`.

Caveats and formalisation choices:
* `Goal` states the `O(√n)` form, which is stronger than the `Õ(√n)` alternative the source also
  accepts; a negative answer to `Goal` does not rule out `Õ(√n)`.
* `K` may depend on `d` (the source's upper bounds are uniform in `d`); `D` is free.
* `dist(X, Y) = min_{σ ∈ S_n} ‖X − σY‖_F` is computed with `Finset.inf'` over `Equiv.Perm (Fin n)`;
  sorting is `v ∘ Tuple.sort v` (non-decreasing).
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open BigOperators

namespace Boundless.Problems.Curated.SortingEmbeddingDistortion

/-- Frobenius distance `‖X − Y‖_F` between two `n × k` real matrices. -/
noncomputable def frobDist {n k : ℕ} (X Y : Fin n → Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (X i j - Y i j) ^ 2)

/-- Quotient metric `min_{σ ∈ S_n} ‖X − σY‖_F` on `ℝ^{n×d}/S_n` (row permutations). -/
noncomputable def quotDist {n d : ℕ} (X Y : Fin n → Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf' ⟨1, Finset.mem_univ 1⟩
    (fun σ => frobDist X (fun i => Y (σ i)))

/-- Non-decreasing sort of a real vector. -/
noncomputable def sortVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  v ∘ Tuple.sort v

/-- Sorting-based embedding: column `k` of `β_A(X)` is `↓(X a_k)`. -/
noncomputable def betaA {n d D : ℕ} (A : Fin d → Fin D → ℝ) (X : Fin n → Fin d → ℝ) : Fin n → Fin D → ℝ :=
  fun i k => sortVec (fun r : Fin n => ∑ j : Fin d, X r j * A j k) i

/-- `β_A` is bi-Lipschitz on `ℝ^{n×d}/S_n` with constants `C₁, C₂`. -/
def IsBiLipschitz (n : ℕ) {d D : ℕ} (A : Fin d → Fin D → ℝ) (C₁ C₂ : ℝ) : Prop :=
  ∀ X Y : Fin n → Fin d → ℝ,
    C₁ * quotDist X Y ≤ frobDist (betaA A X) (betaA A Y) ∧
    frobDist (betaA A X) (betaA A Y) ≤ C₂ * quotDist X Y

/-- Tightness of the `Ω(√n)` lower bound: distortion `O(√n)` is achievable for every `d ≥ 2`. -/
def Goal : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (D : ℕ) (A : Fin d → Fin D → ℝ) (C₁ C₂ : ℝ),
          1 ≤ D ∧ 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ / C₁ ≤ K * Real.sqrt (n : ℝ) ∧
          IsBiLipschitz n A C₁ C₂

end Boundless.Problems.Curated.SortingEmbeddingDistortion
