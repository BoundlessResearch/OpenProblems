/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B167db-TC927): can an arbitrary
finite metric space be embedded online into the plane `ℝ²` by a deterministic algorithm with
worst-case distortion polynomial in the number of exposed points?

Source: Noam Licht, Ilan Newman, Yuri Rabinovich, "Deterministic Online Embedding of Metric Spaces
into Low Dimensional Spaces" (arXiv:2607.10624v1, 12 Jul 2026). The abstract states that for the
line (`d = 1`) the worst-case distortion is exponential in the number of exposed points, while for
unbounded dimension it is polynomial, and "even for d=2 it remains unknown whether the worst-case
distortion grows exponentially with the number of exposed points … or whether it is polynomial."
The paper resolves only restricted input classes (solid `K₅` metrics into `ℝ²`; ultrametrics/HSTs
into `ℝ^d`); the general arbitrary-metric `d = 2` question stays open.

What `Goal` states: there is a single deterministic online algorithm placing the `i`-th exposed
point as a function only of the pairwise distances among the first `i+1` exposed points (`causal`),
together with constants `C ≥ 1` and `deg`, such that on every finite metric space on `n ≥ 2` points
the resulting embedding into `ℝ²` has distortion at most `C · n^deg`.

Modelling choices:
* A finite metric space on `Fin n` is a function satisfying all metric axioms (`FiniteMetric`).
* Distortion is expressed through the SQUARED Euclidean distance `euclidSq2` (avoiding `Real.sqrt`
  junk values): `HasDistortionAtMost M f D` means `D ≥ 1` and there is a scale `s > 0` with
  `(s·d(x,y))² ≤ ‖f x − f y‖² ≤ (D·s·d(x,y))²` for all `x,y`.
* The algorithm is deterministic and ONLINE: `causal` forces `place n M ⟨k,_⟩` to depend only on the
  pairwise distances of points `0 … k`. Quantifying the distortion over all finite metrics captures
  the worst case against an adaptive adversary for a deterministic algorithm.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.OnlineMetricEmbeddingR2

/-- A finite metric space on `n` points `Fin n` with all metric axioms. -/
structure FiniteMetric (n : Nat) where
  dist : Fin n → Fin n → Real
  nonneg : ∀ x y, dist x y ≥ 0
  eq_zero_iff : ∀ x y, dist x y = 0 ↔ x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Squared Euclidean distance in `ℝ²`. -/
def euclidSq2 (p q : Real × Real) : Real :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- A deterministic online embedding algorithm into `ℝ²`: the image of the `i`-th exposed point
    depends only on the pairwise distances among the first `i + 1` exposed points (`causal`). -/
structure OnlineEmbedR2 where
  place : (n : Nat) → FiniteMetric n → Fin n → Real × Real
  causal : ∀ (n₁ n₂ : Nat) (M₁ : FiniteMetric n₁) (M₂ : FiniteMetric n₂)
    (k : Nat) (h₁ : k < n₁) (h₂ : k < n₂),
    (∀ (i j : Nat) (hi₁ : i ≤ k) (hj₁ : j ≤ k),
      M₁.dist ⟨i, Nat.lt_of_le_of_lt hi₁ h₁⟩ ⟨j, Nat.lt_of_le_of_lt hj₁ h₁⟩ =
      M₂.dist ⟨i, Nat.lt_of_le_of_lt hi₁ h₂⟩ ⟨j, Nat.lt_of_le_of_lt hj₁ h₂⟩) →
    place n₁ M₁ ⟨k, h₁⟩ = place n₂ M₂ ⟨k, h₂⟩

/-- Distortion at most `D` (`D ≥ 1`) for an embedding `f : Fin n → ℝ²` of a finite metric `M`. -/
def HasDistortionAtMost {n : Nat} (M : FiniteMetric n) (f : Fin n → Real × Real) (D : Real) : Prop :=
  D ≥ 1 ∧ ∃ s : Real, s > 0 ∧
    ∀ x y : Fin n,
      (s * M.dist x y) ^ 2 ≤ euclidSq2 (f x) (f y) ∧
      euclidSq2 (f x) (f y) ≤ (D * s * M.dist x y) ^ 2

/-- **Polynomial worst-case distortion for deterministic online embeddings into `ℝ²`**
    (Licht–Newman–Rabinovich, arXiv:2607.10624v1): there is a deterministic online embedding
    algorithm `alg` and constants `C ≥ 1`, `deg` such that every finite metric space on `n ≥ 2`
    points embeds into `ℝ²` with distortion at most `C · n^deg`. -/
def Goal : Prop :=
  ∃ (alg : OnlineEmbedR2) (C : Real) (deg : Nat), C ≥ 1 ∧
    ∀ (n : Nat) (M : FiniteMetric n), n ≥ 2 →
      HasDistortionAtMost M (fun i => alg.place n M i) (C * (n : Real) ^ deg)

end Boundless.Problems.Curated.OnlineMetricEmbeddingR2
