/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B160ai-AS1329): the Nelson–Nguyen
conjecture on sparse oblivious subspace embeddings — are SparseStack random matrices with column
sparsity `ζ = O((log r)/ε)` and target dimension `k = O(r/ε²)` oblivious `(1 − ε, 1 + ε)` subspace
embeddings for every `r`-dimensional subspace of `ℝⁿ`?

Source: Amsel et al., "Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop"
(arXiv:2602.05394v3, updated 20 Aug 2026), Problem 5.4 ("Nelson–Nguyen conjecture: Subspace embedding
properties of sparse random matrices"; Nelson & Nguyen 2013). The report states: "Prove or disprove
the Nelson–Nguyen conjecture: A SparseStack embedding with parameters ζ = O((log r)/ε) and k = O(r/ε²)
is an oblivious subspace embedding with parameters α = 1 − ε and β = 1 + ε", and "Their conjecture
remains open, though we are painfully close to resolving it."

What `Goal` states: there are universal constants `C₁, C₂ > 0` such that for every ambient dimension
`n ≥ 4`, every subspace dimension `2 ≤ r ≤ n` and every `0 < ε < 1/2` there is a target dimension `k`,
a column sparsity `ζ` with `ζ ≤ C₁ (log r + 1)/ε` and `k ≤ C₂ r/ε²`, and a distribution `D` over
`ζ`-column-sparse signed matrices `Ω ∈ ℝ^{k×n}` (each column has exactly `ζ` nonzero entries, each in
`{±1/√ζ}`) such that for every `U ∈ ℝ^{n×r}` with `Uᵀ U = I_r` (orthonormal basis of an `r`-dim
subspace), `Ω` is a two-sided `(1 − ε, 1 + ε)` subspace embedding of `col(U)` with probability `≥ 2/3`.

Modelling choices and caveats:
* STRENGTH DEVIATION (documented): the source conjecture is about THE SparseStack distribution, whose
  columns are stacked independent `±1/√ζ` CountSketch blocks. `Goal` instead asserts the EXISTENCE of
  *some* column-sparse `±1/√ζ` distribution meeting the `(ζ, k)` scaling and the embedding guarantee —
  i.e. the OSNAP-style "each column has exactly `ζ` nonzero `±1/√ζ` entries" sparsity model, not the
  exact SparseStack block structure. This is a slightly weaker existence statement than the literal
  conjecture (a proof of the conjecture yields `Goal`; `Goal` leaves the exact block form unpinned).
  It is still open and non-trivial: no construction with the simultaneous optimal `(ζ, k) =
  (O((log r)/ε), O(r/ε²))` embedding guarantee is known (Cohen 2016 gets this `ζ` only with
  `k = O((r log r)/ε²)`; optimal `k` currently needs `ζ = O((log²r)/ε)`).
* `(1 − ε, 1 + ε)`-embedding is encoded with the squared distortion factors `α² = (1 − ε)²` and
  `β² = (1 + ε)²` on squared Euclidean norms, the standard subspace-embedding formulation.
* `n ≥ 4`, `2 ≤ r ≤ n`, `0 < ε < 1/2`, `ζ ≥ 1` guard the degenerate cases; `k ≥ r` is forced by the
  embedding requirement (a `k < r` sketch cannot be injective on an `r`-dim subspace).
* The failure probability `< 1/3` (success `≥ 2/3`) matches the report's constant-probability form.

A proof of `Goal` (YES) would establish the existence of optimal column-sparse oblivious subspace
embeddings at the Nelson–Nguyen scaling; a disproof (NO) would rule it out. Tropp (arXiv:2603.04365)
proves the one-sided injectivity (OSI / lower-distortion) at this scaling for a complex variant, with
the upper-distortion bound still open; a disputed GitHub "Sparse-Fock" preprint claims the full
affirmative. See the `literature` block of the problem record.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Basic.Real.Basic

open scoped BigOperators
open MeasureTheory

namespace Boundless.Problems.Curated.NelsonNguyenSparseStackOSE

/-- Squared Euclidean norm `‖v‖₂²` on `ℝᵐ`. -/
def euclNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

/-- `Ω ∈ ℝ^{k×n}` is an `(α, β)`-subspace embedding for the column space of `U ∈ ℝ^{n×d}`
(`Uᵀ U = I_d`) if for every `x ∈ ℝᵈ`,
`α² ‖U x‖₂² ≤ ‖Ω U x‖₂² ≤ β² ‖U x‖₂²`. -/
def IsSubspaceEmbedding {n k d : ℕ} (alpha beta : ℝ)
    (Omega : Matrix (Fin k) (Fin n) ℝ) (U : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ x : Fin d → ℝ,
    alpha ^ 2 * euclNormSq (U.mulVec x) ≤ euclNormSq (Omega.mulVec (U.mulVec x)) ∧
    euclNormSq (Omega.mulVec (U.mulVec x)) ≤ beta ^ 2 * euclNormSq (U.mulVec x)

/-- A `ζ`-column-sparse signed sketching matrix `Ω ∈ ℝ^{k×n}` (OSNAP-style column sparsity): every
column `j` has exactly `ζ` nonzero entries, each equal to `±1/√ζ`. -/
def IsColumnSparseSignedMatrix {k n : ℕ} (zeta : ℕ) (Omega : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  zeta ≥ 1 ∧
  ∀ j : Fin n,
    (Finset.univ.filter (fun i : Fin k => Omega i j ≠ 0)).card = zeta ∧
    ∀ i : Fin k,
      Omega i j = 0 ∨
      Omega i j = 1 / Real.sqrt (zeta : ℝ) ∨
      Omega i j = -(1 / Real.sqrt (zeta : ℝ))

/-- A probability distribution over `ζ`-column-sparse signed matrices `Ω ∈ ℝ^{k×n}`. -/
structure ColumnSparseDist (k n zeta : ℕ) where
  Omega : Type
  mSpace : MeasurableSpace Omega
  prob : @Measure Omega mSpace
  is_prob : @IsProbabilityMeasure Omega mSpace prob
  draw : Omega → Matrix (Fin k) (Fin n) ℝ
  all_sparse : ∀ w : Omega, IsColumnSparseSignedMatrix zeta (draw w)

/-- Nelson–Nguyen conjecture (existence form, OSNAP-style column sparsity). -/
def Goal : Prop :=
  ∃ (C1 C2 : ℝ), C1 > 0 ∧ C2 > 0 ∧
    ∀ (n r : ℕ), n ≥ 4 → 2 ≤ r → r ≤ n →
    ∀ (eps : ℝ), 0 < eps → eps < 1 / 2 →
      ∃ (k zeta : ℕ) (D : ColumnSparseDist k n zeta),
        (zeta : ℝ) ≤ C1 * (Real.log (r : ℝ) + 1) / eps ∧
        (k : ℝ) ≤ C2 * (r : ℝ) / (eps ^ 2) ∧
        ∀ (U : Matrix (Fin n) (Fin r) ℝ),
          U.transpose * U = 1 →
          (D.prob { w : D.Omega |
            IsSubspaceEmbedding (1 - eps) (1 + eps) (D.draw w) U }).toReal ≥ 2 / 3

end Boundless.Problems.Curated.NelsonNguyenSparseStackOSE
