/-
Boundless Curated MATH-GE-DG-0133 (Drive B141fm-CG479): Borsuk's partition conjecture for finite
Euclidean two-distance sets in dimensions `4 ≤ d ≤ 63`.

Source: O. R. Musin, "Borsuk's conjecture for two-distance sets and its equivalent formulation for
graphs" (arXiv:2511.03668, 2025). A finite set `X ⊂ ℝ^d` is a two-distance set if the distances
between distinct points take at most two values. Every finite graph can be embedded as a two-distance
set, which reformulates the two-distance analogue of Borsuk's partition conjecture in graph terms.
The note states that this conjecture "remains open for dimensions from 4 to 63" and discusses an
approach for finding counterexamples.

What `Goal` states: for every dimension `4 ≤ d ≤ 63` and every finite two-distance set
`X ⊂ ℝ^d` with at least two points, `X` can be partitioned into at most `d + 1` subsets each of
diameter strictly smaller than `diam X`.

Formalisation choices.
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`; the distance is the ambient Euclidean (`dist`) and diameters
  are `Metric.diam` of the point set coerced to a `Set`.
* A two-distance set is modelled by `∃ a b, 0 < a ∧ a < b ∧ ...`: distinct points are at distance
  `a` or `b`. (This definition also admits one-distance sets, where only `b` occurs; those are a
  harmless special case.)
* The partition into `d + 1` classes is given by a colouring `c : EuclideanSpace ℝ (Fin d) → Fin
  (d+1)`; class `k` is the subset `{x ∈ X | c x = k}`. Empty or singleton classes have diameter `0`,
  which is strictly below `diam X = b > 0`, so the strict inequality is the real geometric content.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded

namespace Boundless.Problems.Curated.TwoDistanceBorsuk

/-- A finite set `X ⊂ ℝ^d` is a two-distance set: the distances between distinct points of `X` take
at most two positive values `a < b`. -/
def IsTwoDistanceSet (d : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b

/-- Borsuk's conjecture for two-distance sets (Musin, arXiv:2511.03668): in every dimension
`4 ≤ d ≤ 63`, each finite two-distance set with at least two points partitions into `d + 1`
subsets of strictly smaller diameter. -/
def Goal : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 →
    ∀ X : Finset (EuclideanSpace ℝ (Fin d)), 2 ≤ X.card → IsTwoDistanceSet d X →
      ∃ c : EuclideanSpace ℝ (Fin d) → Fin (d + 1),
        ∀ k : Fin (d + 1),
          Metric.diam {x : EuclideanSpace ℝ (Fin d) | x ∈ X ∧ c x = k}
            < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d)))

end Boundless.Problems.Curated.TwoDistanceBorsuk
