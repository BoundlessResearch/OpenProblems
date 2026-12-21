/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B128fm-FM452): Pausinger's
conjecture that diagonal-orthogonal parallel-line partitions are best possible for the expected
L2-discrepancy of stratified samples.

Source: Florian Pausinger, "On the expected L2-discrepancy of stratified samples from parallel
lines" (arXiv:2310.13927v2, Jan 2024; accepted in Uniform Distribution Theory 2024). The optimality
question is stated there as the author's open Problem 1 and as the abstract's conjecture:
"We conjecture that this is best possible among all partitions generated from parallel lines."

Background. For a finite point set `P = {x₁,…,x_N} ⊂ [0,1]²` the (origin-anchored) L2-discrepancy
is `ℒ₂(P) = (∫_{[0,1]²} |#(P ∩ [0,x))/N − vol[0,x)|² dx)^{1/2}`, where `[0,x) = [0,x₁)×[0,x₂)`. A
stratified sample from an equi-volume partition `Ω = (Ω₁,…,Ω_N)` of `[0,1]²` draws one point
uniformly and independently from each `Ω_i`. By Pausinger's Proposition 1 (citing Kiderlen–Pausinger),
for an equi-volume partition of the unit square the expected *squared* L2-discrepancy of the
stratified sample is
    `𝔼ℒ₂²(P_Ω) = (1/N²) · Σ_{i<N} ∫_{[0,1]²} q_i(x)·(1 − q_i(x)) dx`,  where
    `q_i(x) = N · vol(Ω_i ∩ [0,x))`   (since `vol(Ω_i) = 1/N`).
Pausinger's Theorem 1 (for even `N`) shows that the equi-volume partition `Ω_N` by parallel lines orthogonal to
the main diagonal satisfies `𝔼ℒ₂²(P_{Ω_N}) = 5/(72N) + O(N^{-3/2})`, while `N` i.i.d. uniform points
give `𝔼ℒ₂²(P_N) = 5/(36N)` — a factor-2 improvement (Corollary 2). The conjecture is that no
partition generated from parallel lines beats this, i.e. the leading constant `5/72` is optimal
within the parallel-line class.

What `Goal` states. For every family `Ω : (N) → Fin N → Set Pt` of equi-volume partitions of the
unit square into `N` parts, each generated from parallel lines, the leading coefficient of the
expected squared L2-discrepancy is at least `5/72`: for every `ε > 0` there is `N₀` such that for all
`N ≥ N₀` (and `N ≥ 2`), `N · 𝔼ℒ₂²(P_{Ω_N}) ≥ 5/72 − ε`. Equivalently
`liminf_N N·𝔼ℒ₂²(P_{Ω_N}) ≥ 5/72`. Since the diagonal-orthogonal partition attains `5/72` (Theorem 1),
`Goal` says that partition is asymptotically best possible — "a factor 1/2 is best possible" — among
all parallel-line partitions.

Formalisation choices.
* Points live in `Pt = EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure `volume`
  (`vol s = (volume s).toReal`); the unit square has `vol = 1`.
* `box x = {p | ∀ i, p i < x i}` is the origin-anchored box `[0,x)` once intersected with the
  square (all strata lie in the square, so the unanchored lower side is harmless).
* `expectedSqDisc N Ω` is the Proposition-1 functional above — a concrete integral built from the
  partition, not a free parameter. The earlier submitted statement left the i.i.d. and partition
  discrepancies as unlinked positive reals and so was vacuous; here both the quantity and its
  optimal constant `5/72` are derived from the combinatorics.
* `IsParallelLine` encodes "generated from parallel lines": there is a direction `v ≠ 0` and a
  monotone threshold sequence `t` with `Ω_i = {p ∈ square | t i ≤ ⟨v,p⟩ < t (i+1)}`, the strips cut
  off by the parallel lines `⟨v,·⟩ = t j`. Quantifying over all `v` matches "all partitions from
  parallel lines". `⟨v,p⟩` is written as the explicit bilinear form `v 0 * p 0 + v 1 * p 1`.
* The asymptotic (ε–N₀) form is used rather than a per-`N` inequality because both Theorem 1 and the
  factor-2 comparison are asymptotic (`5/(72N) + O(N^{-3/2})`).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.StratifiedParallelLineDiscrepancy

open MeasureTheory

/-- The Euclidean plane, carrying its Lebesgue measure `volume`. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Real volume of a planar set. -/
noncomputable def vol (s : Set Pt) : ℝ := (volume s).toReal

/-- The unit square `[0,1]²`. -/
def unitSquare : Set Pt := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The origin-anchored box `[0,x) = {p | p i < x i for all i}`. -/
def box (x : Pt) : Set Pt := {p : Pt | ∀ i, p i < x i}

/-- The bilinear form `⟨v,p⟩ = v₀p₀ + v₁p₁`; its level sets are parallel lines. -/
def linForm (v p : Pt) : ℝ := v 0 * p 0 + v 1 * p 1

/-- `Ω : Fin N → Set Pt` is an equi-volume measurable partition of the unit square into `N` parts. -/
def IsEquiPartition (N : ℕ) (Ω : Fin N → Set Pt) : Prop :=
  (∀ i, MeasurableSet (Ω i)) ∧
  (∀ i j, i ≠ j → Disjoint (Ω i) (Ω j)) ∧
  (⋃ i, Ω i) = unitSquare ∧
  (∀ i, vol (Ω i) = 1 / (N : ℝ))

/-- `Ω` is generated from parallel lines: there is a direction `v ≠ 0` and monotone thresholds `t`
    so that each part is the strip of the square with `t i ≤ ⟨v,·⟩ < t (i+1)`. -/
def IsParallelLine (N : ℕ) (Ω : Fin N → Set Pt) : Prop :=
  ∃ (v : Pt) (t : ℕ → ℝ), v ≠ 0 ∧ Monotone t ∧
    ∀ i : Fin N,
      Ω i = {p : Pt | p ∈ unitSquare ∧ t (i : ℕ) ≤ linForm v p ∧ linForm v p < t ((i : ℕ) + 1)}

/-- `q_i(x) = N · vol(Ω_i ∩ [0,x))`, the normalised local count of stratum `i` below `x`. -/
noncomputable def q (N : ℕ) (Ω : Fin N → Set Pt) (i : Fin N) (x : Pt) : ℝ :=
  (N : ℝ) * vol (Ω i ∩ box x)

/-- Expected squared L2-discrepancy of a stratified sample from `Ω` (Pausinger, Proposition 1). -/
noncomputable def expectedSqDisc (N : ℕ) (Ω : Fin N → Set Pt) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ x in unitSquare, q N Ω i x * (1 - q N Ω i x)

/-- The optimal leading constant `5/72` attained by the diagonal-orthogonal partition (Theorem 1). -/
noncomputable def optimalConstant : ℝ := 5 / 72

/-- **FM452 (Pausinger, arXiv:2310.13927).** No family of equi-volume parallel-line partitions of the
    unit square beats the diagonal-orthogonal partition asymptotically: the leading coefficient of the
    expected squared L2-discrepancy is at least `5/72`. -/
def Goal : Prop :=
  ∀ Ω : (N : ℕ) → Fin N → Set Pt,
    (∀ N : ℕ, 2 ≤ N → IsEquiPartition N (Ω N) ∧ IsParallelLine N (Ω N)) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      optimalConstant - ε ≤ (N : ℝ) * expectedSqDisc N (Ω N)

end Boundless.Problems.Curated.StratifiedParallelLineDiscrepancy
