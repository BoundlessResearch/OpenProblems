/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# FM574: Hochman Conjecture on Full Hausdorff Dimension of Attractors of Uncountable Compact Families of Similarities

Primary source:
  Michael Hochman,
  "Some problems on the boundary of fractal geometry and additive combinatorics",
  arXiv:1608.02711v3 [math.DS] (June 5, 2017), Abstract & Section 1.1, Conjecture 1.
  URL: https://arxiv.org/abs/1608.02711

Verbatim statement (Section 1.1, Conjecture 1):
  "Conjecture 1. If X ⊆ ℝ is the attractor of an uncountable compact family of contracting
  similarities, then either X is a single point, or dim X = 1."

Abstract formulation:
  "First, we consider attractors X of compact families Φ of similarities of ℝ. We conjecture
  that if Φ is uncountable and X is not a singleton (equivalently, Φ is not contained in a
  1-parameter semigroup) then dim X = 1."
-/

namespace DriveCurated.Batch189.FM574

open scoped ENNReal

/-- Application of an affine similarity `p = (a, b) : ℝ × ℝ` to `x : ℝ` via `x ↦ a * x + b`. -/
def applySim (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  p.1 * x + p.2

/-- A pair `p = (a, b) : ℝ × ℝ` represents a contracting similarity in `S ⊆ Aff(ℝ)` iff
it is invertible (`p.1 ≠ 0`) and strictly contractive (`|p.1| < 1`). -/
def IsContractingSim (p : ℝ × ℝ) : Prop :=
  p.1 ≠ 0 ∧ |p.1| < 1

/-- A set `X ⊆ ℝ` is the attractor of a family `Φ` of similarities if `X` is compact,
nonempty, and satisfies `X = ⋃ p ∈ Φ, (applySim p) '' X`. -/
def IsAttractor (Φ : Set (ℝ × ℝ)) (X : Set ℝ) : Prop :=
  IsCompact X ∧ X.Nonempty ∧ X = ⋃ p ∈ Φ, (applySim p) '' X

/--
**Hochman Conjecture (`arXiv:1608.02711v3`, Conjecture 1):**
If `X ⊆ ℝ` is the attractor of an uncountable compact family `Φ` of contracting similarities
and `X` is not a singleton (`¬ X.Subsingleton`), then its Hausdorff dimension satisfies `dimH X = 1`.
-/
def HochmanUncountableAttractorDimConjecture : Prop :=
  ∀ (Φ : Set (ℝ × ℝ)) (X : Set ℝ),
    IsCompact Φ →
    ¬ Φ.Countable →
    (∀ p ∈ Φ, IsContractingSim p) →
    IsAttractor Φ X →
    ¬ X.Subsingleton →
    dimH X = (1 : ℝ≥0∞)

theorem isAttractor_singleton_of_fixedPoint (p : ℝ × ℝ) (x₀ : ℝ) (hfix : applySim p x₀ = x₀) :
    IsAttractor ({p} : Set (ℝ × ℝ)) ({x₀} : Set ℝ) := by
  refine ⟨isCompact_singleton, Set.singleton_nonempty x₀, ?_⟩
  rw [Set.biUnion_singleton, Set.image_singleton, hfix]

theorem half_isContractingSim : IsContractingSim ((1 / 2 : ℝ), (0 : ℝ)) := by
  unfold IsContractingSim
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [abs_of_pos (by norm_num)]
  norm_num

theorem dimH_singleton_zero (x₀ : ℝ) : dimH ({x₀} : Set ℝ) = 0 :=
  dimH_singleton x₀

theorem dimH_attractor_singleton_ne_one (Φ : Set (ℝ × ℝ)) (x₀ : ℝ) (_hX : IsAttractor Φ ({x₀} : Set ℝ)) :
    dimH ({x₀} : Set ℝ) ≠ (1 : ℝ≥0∞) := by
  simp [dimH_singleton]

end DriveCurated.Batch189.FM574
