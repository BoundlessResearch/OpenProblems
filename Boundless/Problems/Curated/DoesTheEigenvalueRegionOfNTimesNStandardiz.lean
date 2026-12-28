/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B201ai-AS1565): does the
eigenvalue region of standardized Laplacians converge to the Agaev–Chebotarev cycloidal region?

A standardized Laplacian of order `n` is a real `n × n` matrix with zero row sums and off-diagonal
entries in `[-1/n, 0]`; `Λ_n` is the set of all their complex eigenvalues. With
`μ = exp(-2πi/n)`, `g_s = (1 - μ^s)/n` and `λ_k = g_1 + ⋯ + g_k` (`0 ≤ k ≤ n - 1`), the polygon
`S_n = conv{λ_k, conj λ_k}` satisfies `S_n ⊆ Λ_n` and converges in the Hausdorff distance to a
cycloidal region `C` (Agaev–Chebotarev 2005, Theorems 6 and 7). `Λ_n = S_n` fails for every
`n ≥ 5` (arXiv:2610.14100). Chebotarev (arXiv:2611.02249, Section 8, problem (4); also Question 4
of arXiv:2610.14100) asks whether `Λ_n` converges to `C` as well; since `S_n ⊆ Λ_n`, this is
equivalent to `sup_{z ∈ Λ_n} dist(z, S_n) → 0`.

What `Goal` states: the affirmative answer in this reduced form, written with `ε` and `N` (no
supremum): for every `ε > 0` there is `N` such that for `n ≥ N` every point of `Λ_n` is within
`ε` of `S_n`. The equivalence with Hausdorff convergence to `C` uses the two 2005 theorems quoted
above. A negative answer to the source's question is `¬ Goal`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic

namespace Boundless.Problems.Curated.StandardizedLaplacianRegionConvergence

/-- `L` is a standardized Laplacian matrix of order `n`. -/
def IsStandardizedLaplacian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, L i j = 0) ∧ (∀ i j, i ≠ j → -(1 / (n : ℝ)) ≤ L i j ∧ L i j ≤ 0)

/-- `Λ_n`: all complex eigenvalues of standardized Laplacians of order `n`. -/
def eigenvalueRegion (n : ℕ) : Set ℂ :=
  {z | ∃ L : Matrix (Fin n) (Fin n) ℝ, IsStandardizedLaplacian L ∧
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (L.map (algebraMap ℝ ℂ)).mulVec v = z • v}

/-- The vertex `λ_k = ∑_{s=1}^{k} (1 - μ^s)/n`, `μ = exp(-2πi/n)`. -/
noncomputable def vertex (n : ℕ) (k : Fin n) : ℂ :=
  ∑ s ∈ Finset.Icc 1 k.val,
    (1 - Complex.exp (-2 * Real.pi * Complex.I / n) ^ s) / (n : ℂ)

/-- The Agaev–Chebotarev polygon `S_n = conv{λ_k, conj λ_k}`. -/
noncomputable def polygon (n : ℕ) : Set ℂ :=
  convexHull ℝ {z | ∃ k : Fin n, z = vertex n k ∨ z = (starRingEnd ℂ) (vertex n k)}

/-- `sup_{z ∈ Λ_n} dist(z, S_n) → 0`, equivalently `Λ_n → C` in the Hausdorff distance. -/
def Goal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ z ∈ eigenvalueRegion n, ∃ w ∈ polygon n, ‖z - w‖ < ε

end Boundless.Problems.Curated.StandardizedLaplacianRegionConvergence
