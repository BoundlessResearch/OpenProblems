/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B171ai-AS1438): Pawlowski's
conjecture on the radius `γ_n` of the smallest disk about the centroid of the zeros that contains a
critical point.

Source: T. Zhang, "A refinement of Pawlowski's result", arXiv:2411.07105 (v2, 12 November 2024,
titled "Sendov conjecture, Borcea variance conjectures and Schoenberg inequalities"; v7, August
2025). For a monic `F(z) = ∏_{k=1}^n (z - z_k)` with all `|z_k| ≤ 1`, `γ_n` is the radius of the
smallest disk centred at `(z_1 + ⋯ + z_n)/n` that contains at least one zero of `F'` for every
such `F`. Conjecture 1.5 (credited to Pawlowski, Trans. Amer. Math. Soc. 350 (1998)): "A sharp
upper bound for `γ_n` should be asymptotically of the form `γ_n ≤ 1 - c (log n)/n` for some
positive constant `c`." Remark 2.8 of v7 (Remark 3.6 of v2): "Conjecture 1.5 remains open."

What `Goal` states: there is `c > 0` such that for every `n ≥ 2` and all `z_1, …, z_n` in the
closed unit disk, `F'` has a zero `w` with `|w - (z_1 + ⋯ + z_n)/n| ≤ 1 - c (log n)/n`.

Modelling choices:
* `F` is built from its roots as `∏ k, (X - C (z k))` (multiplicities allowed), so it is monic of
  degree `n`; the critical points are the roots of `Polynomial.derivative F`, which has degree
  `n - 1 ≥ 1` for `n ≥ 2`.
* "`γ_n ≤ r`" is stated as "every such `F` has a critical point within distance `r` of the
  centroid"; this is the same thing, because `F'` has finitely many roots, so the minimum distance
  is attained.
* The source asks for the bound asymptotically (for all large `n`). `Goal` asks for it for every
  `n ≥ 2` with one constant. These are equivalent: Zhang proves `γ_n ≤ √((n-2)/(n-1)) < 1` for
  every `n ≥ 2`, so finitely many small `n` can be absorbed by decreasing `c`.
* The example `z^n - z` gives `γ_n ≥ n^{-1/(n-1)} ∼ 1 - (log n)/n`, so any valid `c` is at most
  about `1`; the conjecture is that this order is sharp.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic

namespace Boundless.Problems.Curated.PawlowskiCriticalPointRadius

open Polynomial

/-- The monic polynomial `∏_k (X - z_k)` with prescribed roots. -/
noncomputable def polyFromRoots {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ∏ k : Fin n, (X - C (z k))

/-- The centroid `(z_1 + ⋯ + z_n)/n` of the roots. -/
noncomputable def centroid {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (∑ k : Fin n, z k) / (n : ℂ)

/-- Pawlowski's conjecture (Conjecture 1.5 of arXiv:2411.07105): `γ_n ≤ 1 - c (log n)/n`. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 2 ≤ n →
      ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ ≤ 1) →
        ∃ w : ℂ, (derivative (polyFromRoots z)).eval w = 0 ∧
          ‖w - centroid z‖ ≤ 1 - c * Real.log n / n

end Boundless.Problems.Curated.PawlowskiCriticalPointRadius
