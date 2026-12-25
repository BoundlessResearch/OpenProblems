/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B156ai-AS1288): Nikolski's
conjecture that, for a fixed Kreiss constant, the power bound in the Kreiss matrix theorem grows
sublinearly in the dimension.

Source: N. Chalmoukis, G. Tsikalas, D. Yakubovich, "Operators with small Kreiss constants"
(arXiv:2512.10025v2), Section 6: "Nikolski conjectured [22] that one should always be able to obtain
sublinear growth in N in (1.2) as long as the Kreiss constant remains bounded." Here (1.2) is
Spijker's bound `‖A^n‖ ≤ e·K·N` for every `N × N` matrix with Kreiss constant `K`, and [22] is
N. Nikolski, "Sublinear dimension growth in the Kreiss Matrix Theorem", Algebra i Analiz 25(3) (2013).

What `Goal` states: writing `P(N, K)` for the smallest number with `‖A^n‖ ≤ P(N, K)` for all `n ≥ 1`
and all `N × N` complex matrices `A` with Kreiss constant at most `K`, we have `P(N, K) / N → 0` as
`N → ∞`, for every fixed `K ≥ 1`. This is written without `sSup` as an `ε`–`N₀` statement:
for all `K ≥ 1` and `δ > 0` there is `N₀` such that `‖A^n‖ ≤ δ·N` for all `N ≥ N₀`, all such `A`
and all `n ≥ 1`.

Caveat: "sublinear" is formalised as `o(N)`. A stronger reading, `P(N, K) ≤ C(K)·N^{1-ε(K)}` with
`ε(K) > 0`, would be a different (stronger) statement and is not what `Goal` asserts.

Modelling choices:
* Matrices are continuous linear maps on `EuclideanSpace ℂ (Fin N)` (that is, `ℓ²(ℂ^N)`), with the
  operator norm induced by the Euclidean norm; this is the spectral norm of the source.
* The Kreiss resolvent condition with constant `K` is stated with an explicit two-sided inverse:
  for every `z` with `|z| > 1`, `zI - A` is invertible and `‖(zI - A)⁻¹‖ ≤ K / (|z| - 1)`.
  (This also forces the spectrum into the closed unit disc.) Every nonzero-dimensional matrix with
  this condition has `K ≥ 1`, so restricting to `K ≥ 1` loses nothing.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic

namespace Boundless.Problems.Curated.NikolskiSublinearKreissGrowth

/-- `N × N` complex matrices, as operators on `ℓ²(ℂ^N)`. -/
abbrev Mat (N : ℕ) : Type :=
  EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)

/-- The Kreiss resolvent condition with constant `K`: for every `z` with `|z| > 1`, `zI - A` has a
two-sided inverse `R` with `‖R‖ ≤ K / (|z| - 1)`. -/
def KreissCondition {N : ℕ} (K : ℝ) (A : Mat N) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ →
    ∃ R : Mat N,
      (z • (1 : Mat N) - A) * R = 1 ∧
      R * (z • (1 : Mat N) - A) = 1 ∧
      ‖R‖ ≤ K / (‖z‖ - 1)

/-- Nikolski's conjecture (o(N) reading): for each fixed Kreiss constant `K`, the worst-case power
bound over `N × N` matrices satisfying the Kreiss condition with constant `K` is `o(N)`. -/
def Goal : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ A : Mat N, KreissCondition K A →
          ∀ n : ℕ, 1 ≤ n → ‖A ^ n‖ ≤ δ * (N : ℝ)

end Boundless.Problems.Curated.NikolskiSublinearKreissGrowth
