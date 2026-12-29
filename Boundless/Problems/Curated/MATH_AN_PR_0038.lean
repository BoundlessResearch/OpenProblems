import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# MATH-AN-PR-0038: The dimensional Brunn–Minkowski conjecture

Let `μ` be an even finite log-concave Borel measure on `ℝ^n` (`n ≥ 1`), meaning
`μ(-A) = μ(A)` for every Borel measurable set `A` and
`μ((1 - t) A + t B) ≥ μ(A)^(1 - t) * μ(B)^t` for all nonempty compact convex sets
`A, B ⊆ ℝ^n` and `t ∈ [0, 1]`. The dimensional Brunn–Minkowski conjecture asks whether
every such measure `μ` is `(1 / n)`-concave on origin-symmetric convex sets: for all
nonempty compact origin-symmetric convex sets `K, L ⊆ ℝ^n` and all `t ∈ [0, 1]`,
`μ((1 - t) K + t L)^(1 / n) ≥ (1 - t) μ(K)^(1 / n) + t μ(L)^(1 / n)`.

References:
- R. J. Gardner and A. Zvavitch, "Gaussian Brunn–Minkowski inequalities",
  Trans. Amer. Math. Soc. 362(10):5333–5353, 2010.
- A. Colesanti, G. Livshyts, and A. Marsiglietti, "On the stability of Brunn–Minkowski
  type inequalities", J. Funct. Anal. 273(3):1120–1139, 2017.
- D. Cordero-Erausquin and L. Rotem, "Improved log-concavity for rotationally invariant
  measures of symmetric convex sets", Ann. Probab. 51(3):987–1003, 2023 (arXiv:2111.05110).
- K.-W. Yang, "A uniform bound in the dimensional Brunn–Minkowski inequality for even
  log-concave measures", arXiv:2607.10104 (July 2026).
-/

namespace Boundless.Curated.MATH_AN_PR_0038

/-- Minkowski convex combination `(1 - t) K + t L` in `ℝ^n` (`Fin n → ℝ`). -/
def minkowskiCombo {n : Nat} (t : ℝ) (K L : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { z | ∃ x ∈ K, ∃ y ∈ L, z = (1 - t) • x + t • y }

/-- A finite Borel measure `μ` on `ℝ^n` is even if `μ(-A) = μ(A)` for every Borel set `A`. -/
def IsEvenMeasure {n : Nat} (μ : MeasureTheory.Measure (Fin n → ℝ)) : Prop :=
  ∀ A : Set (Fin n → ℝ), MeasurableSet A → μ ((fun x => -x) ⁻¹' A) = μ A

/-- A finite Borel measure `μ` on `ℝ^n` is log-concave if
`μ((1 - t) A + t B) ≥ μ(A)^(1 - t) * μ(B)^t` for all nonempty compact convex sets `A, B`
and all `t ∈ [0, 1]`. -/
def IsLogConcaveMeasure {n : Nat} (μ : MeasureTheory.Measure (Fin n → ℝ)) : Prop :=
  ∀ A B : Set (Fin n → ℝ),
    A.Nonempty → IsCompact A → Convex ℝ A →
    B.Nonempty → IsCompact B → Convex ℝ B →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (μ A).toReal ^ (1 - t) * (μ B).toReal ^ t ≤ (μ (minkowskiCombo t A B)).toReal

/-- Nonempty compact origin-symmetric convex set in `ℝ^n`. -/
def IsSymmetricCompactConvex {n : Nat} (K : Set (Fin n → ℝ)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ x ∈ K, -x ∈ K

/-- **MATH-AN-PR-0038 (The dimensional Brunn–Minkowski conjecture)**: For every `n ≥ 1` and
every even finite log-concave Borel measure `μ` on `ℝ^n`, does
`μ((1 - t) K + t L)^(1 / n) ≥ (1 - t) μ(K)^(1 / n) + t μ(L)^(1 / n)`
hold for all nonempty compact origin-symmetric convex sets `K, L ⊆ ℝ^n` and all
`t ∈ [0, 1]`? -/
def OpenProblem : Prop :=
  ∀ (n : Nat), 1 ≤ n →
    ∀ (μ : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.IsFiniteMeasure μ],
      IsEvenMeasure μ →
      IsLogConcaveMeasure μ →
      ∀ (K L : Set (Fin n → ℝ)),
        IsSymmetricCompactConvex K →
        IsSymmetricCompactConvex L →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (1 - t) * (μ K).toReal ^ ((1 : ℝ) / (n : ℝ)) +
            t * (μ L).toReal ^ ((1 : ℝ) / (n : ℝ)) ≤
            (μ (minkowskiCombo t K L)).toReal ^ ((1 : ℝ) / (n : ℝ))

end Boundless.Curated.MATH_AN_PR_0038
