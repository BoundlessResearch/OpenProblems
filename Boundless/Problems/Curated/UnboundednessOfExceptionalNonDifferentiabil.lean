import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Prime.Defs
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Algebraic.Defs

/-!
# FM602: Unboundedness of Exceptional Non-Differentiability Points for the $t$-Metric Mahler Measure

Primary source:
  Charles L. Samuels, "Counting Exceptional Points for Rational Numbers Associated to the
  Fibonacci Sequence", *Periodica Mathematica Hungarica* 75 (2017), no. 2, 221-243;
  `arXiv:1607.02081v1` (July 7, 2016), Abstract and Section 1 (Question 1.3).
  URL: https://arxiv.org/abs/1607.02081

Verbatim open quote (`arXiv:1607.02081v1`, Abstract):
  "It remains open to determine whether there is a sequence of elements $\alpha_n\in \bar{\mathbb Q}$
  such that the number of exceptional points for $\alpha_n$ tends to $\infty$ as $n\to \infty$."

Formalization notes:
  - Re-formalized cleanly against Mathlib `v4.36.0` using `Polynomial.logMahlerMeasure` and
    `IsAlgebraic ℚ α` (eliminating the unconstrained `MahlerFactorization` profile struct
    and integer-exponent stub from `Batch203Deep10/Mod05_Foundational_Math.lean`).
  - Every `Irreducible F` in `Polynomial ℤ` annihilating `α : ℂ` is necessarily non-constant
    and primitive (and by Gauss's lemma, unique up to `±1`, sharing the same `logMahlerMeasure`),
    so `algLogMahler α` coincides with the classical logarithmic Mahler measure `m(α)`.
  - For any `α ∈ \overline{\mathbb Q}^\times` and `t > 0`, `m_t(α)` is defined as the infimum of
    `(∑ i, m(α_i)^t)^(1/t)` over all non-empty finite tuples `fac` of non-zero algebraic numbers
    whose product equals `α`. A positive real `t` is *standard* if a single representation `fac`
    attains `m_s(α) = f_{fac}(s)` identically on an open neighborhood of `t`, and *exceptional*
    otherwise.
-/

namespace DriveCurated.Batch203.FM602

open scoped BigOperators

/-- Logarithmic Mahler measure `m(α)` of an algebraic number `α : ℂ`, defined via
    any irreducible integer polynomial `F : Polynomial ℤ` annihilating `α`. -/
noncomputable def algLogMahler (α : ℂ) : ℝ :=
  sInf { m : ℝ | ∃ F : Polynomial ℤ, Irreducible F ∧ Polynomial.aeval α F = 0 ∧
    m = (F.map (Int.castRingHom ℂ)).logMahlerMeasure }

/-- Sanity check: the logarithmic Mahler measure of any algebraic number is non-negative. -/
theorem algLogMahler_nonneg (α : ℂ) : 0 ≤ algLogMahler α := by
  apply Real.sInf_nonneg
  rintro m ⟨F, hF, _, hm⟩
  rw [hm, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero hF.ne_zero)

/-- A finite non-empty tuple `fac : Fin k → ℂ` is a valid product representation of `α` in
    `P(α)` when every factor is a non-zero algebraic number over `ℚ` and their product is `α`. -/
def IsProductRep (α : ℂ) {k : ℕ} (fac : Fin k → ℂ) : Prop :=
  0 < k ∧ (∀ i : Fin k, IsAlgebraic ℚ (fac i) ∧ fac i ≠ 0) ∧ (∏ i : Fin k, fac i) = α

/-- The measure function `f_{fac}(t) = (∑ i, m(fac i)^t)^(1 / t)` of a finite tuple `fac`
    of algebraic numbers evaluated at `t > 0`. -/
noncomputable def measureFn {k : ℕ} (fac : Fin k → ℂ) (t : ℝ) : ℝ :=
  (∑ i : Fin k, (algLogMahler (fac i)) ^ t) ^ (1 / t)

/-- Sanity check: `measureFn fac t` is always non-negative. -/
theorem measureFn_nonneg {k : ℕ} (fac : Fin k → ℂ) (t : ℝ) : 0 ≤ measureFn fac t := by
  refine Real.rpow_nonneg ?_ (1 / t)
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (algLogMahler_nonneg (fac i)) t

/-- The `t`-metric Mahler measure `m_t(α) = inf_{fac ∈ P(α)} f_{fac}(t)`. -/
noncomputable def metricMahlerMeasure (α : ℂ) (t : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ k : ℕ, 0 < k ∧ ∃ fac : Fin k → ℂ,
    IsProductRep α fac ∧ y = measureFn fac t }

/-- Sanity check: `metricMahlerMeasure α t` is always non-negative. -/
theorem metricMahlerMeasure_nonneg (α : ℂ) (t : ℝ) : 0 ≤ metricMahlerMeasure α t := by
  apply Real.sInf_nonneg
  rintro y ⟨k, _, fac, _, hy⟩
  rw [hy]
  exact measureFn_nonneg fac t

/-- A positive real number `t` is *standard* for `α` if there exist a product representation
    `fac ∈ P(α)` and an open neighborhood `(t - ε, t + ε) ∩ (0, ∞)` on which
    `metricMahlerMeasure α s = measureFn fac s` identically. -/
def IsStandardPoint (α : ℂ) (t : ℝ) : Prop :=
  0 < t ∧
  ∃ k : ℕ, 0 < k ∧ ∃ fac : Fin k → ℂ,
    IsProductRep α fac ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ s : ℝ, 0 < s → |s - t| < ε → metricMahlerMeasure α s = measureFn fac s

/-- A positive real number `t` is *exceptional* for `α` if it fails to be standard for `α`. -/
def IsExceptionalPoint (α : ℂ) (t : ℝ) : Prop :=
  0 < t ∧ ¬ IsStandardPoint α t

/--
**Samuels' Unbounded Exceptional Points Conjecture** (`arXiv:1607.02081`, Abstract & Section 1):
For every natural number `N`, there exists a non-zero algebraic number `α ∈ ℂ` (`IsAlgebraic ℚ α`)
whose `t`-metric Mahler measure `t ↦ m_t(α)` has at least `N` distinct exceptional points
`t > 0`. (Equivalently, since every algebraic number has only finitely many exceptional points,
there exists a sequence `α_n ∈ \overline{\mathbb{Q}}^\times` whose number of exceptional points
tends to `∞` as `n → ∞`.)
-/
def UnboundedExceptionalPointsConjecture : Prop :=
  ∀ N : ℕ, ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧
    ∃ pts : Finset ℝ, N ≤ pts.card ∧ ∀ t ∈ pts, IsExceptionalPoint α t

end DriveCurated.Batch203.FM602
