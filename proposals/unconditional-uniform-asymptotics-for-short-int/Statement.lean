import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FM615: Unconditional Uniform Asymptotics for Short-Interval Sums of Least Prime Factors

Primary source:
  Xu Zhang,
  "On the sum of least prime factors in short intervals",
  arXiv:2608.24930v2 [math.NT] (Aug 2026 / v2 Oct 21, 2026),
  Abstract, Section 1 (Theorems 1.1, 1.3, 1.4, 1.7, Hypothesis 1.5, Remark 1.6, Conjecture 1.8).
  URL: https://arxiv.org/abs/2608.24930

Verbatim open quotes (`arXiv:2608.24930v2`):
  - Abstract: "Unconditionally, the uniform statement remains open; proving it would require
    resolving short-interval prime estimates at scale $(\log y)^2$."
  - Section 1, Conjecture 1.8 (`conj:main`): "For every fixed $C>0$, $\mu_C(x)=4C+o(1)$
    uniformly in $x\to\infty$; in particular, this would give the affirmative answer to the
    Erd\H{o}s--Graham question."
    Next sentence: "Our results improve some estimates in previous work."

Formalization notes:
  - Targets Lean 4 `v4.36.0` + Mathlib (`Mathlib.Basic.Real.Basic`, `Mathlib.Analysis.Real.Sqrt`,
    `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Order.Interval.Finset.Nat`,
    `Mathlib.Data.Nat.Prime.Defs`) with no deprecated module imports.
  - Fixes Batch 209 `FoundationalMath.lean` (`OpenProblem_FM615_UniformShortIntervalLPFSum`),
    which formalized a retracted `v1` rate `|μ_C(x) - 4C| ≤ K / log x` rather than `v2`'s
    Conjecture 1.8 `μ_C(x) = 4C + o(1)` (by Maier's theorem, Remark 1.6 of `v2`, even the
    bounded-fluctuation Hypothesis 1.5 yields only `μ_C(x) = 4C + O_C(1)` in Theorem 1.7).
  - Defines `shortIntervalLPFSum C x = ∑_{x ≤ n ≤ x + C * √x * (log x)^2, n composite} p(n) / n`
    using `Nat.minFac`, `Nat.ceil`, and `Nat.floor`, formalizes `UniformShortIntervalLPFSumConjecture`
    (Conjecture 1.8) and `ErdosGrahamShortIntervalLPFLowerBound` (Erdős–Graham Problem #462),
    and proves nonnegativity plus the implication from Conjecture 1.8 to Erdős–Graham #462
    (`uniformConjecture_implies_erdosGraham`).
-/

namespace DriveCurated.Batch209.FM615

/-- A natural number `n` is composite if `2 ≤ n` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ Nat.Prime n

/-- Short-interval window length `L_C(x) = C * x^(1/2) * (log x)^2`. -/
noncomputable def windowLen (C x : ℝ) : ℝ :=
  C * Real.sqrt x * (Real.log x) ^ 2

/-- The short-interval sum `μ_C(x) = ∑_{x ≤ n ≤ x + L_C(x), n composite} p(n) / n`,
    where `p(n) = Nat.minFac n` is the least prime factor of `n`. -/
noncomputable def shortIntervalLPFSum (C x : ℝ) : ℝ :=
  let lo : ℕ := Nat.ceil x
  let hi : ℕ := Nat.floor (x + windowLen C x)
  ∑ n ∈ (Finset.Icc lo hi).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n),
    ((Nat.minFac n : ℝ) / (n : ℝ))

/-- **Conjecture 1.8 of Xu Zhang (`arXiv:2608.24930v2`, `conj:main`)**:
    For every fixed `C > 0`, `μ_C(x) = 4C + o(1)` uniformly as `x → ∞`. -/
def UniformShortIntervalLPFSumConjecture : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
    ∃ X0 : ℝ, 2 < X0 ∧ ∀ x : ℝ, X0 ≤ x →
      |shortIntervalLPFSum C x - 4 * C| ≤ ε

/-- **Erdős–Graham Problem #462** (composite-only reading, `arXiv:2608.24930v2`, Section 1.1):
    There exists a constant `C > 0` such that `μ_C(x) ≫ 1` for all sufficiently large `x`. -/
def ErdosGrahamShortIntervalLPFLowerBound : Prop :=
  ∃ C c0 X0 : ℝ, 0 < C ∧ 0 < c0 ∧ 2 < X0 ∧
    ∀ x : ℝ, X0 ≤ x → c0 ≤ shortIntervalLPFSum C x

/-- Sanity check 1: for `C ≥ 0`, the short-interval window length `L_C(x)` is nonnegative. -/
theorem windowLen_nonneg (C x : ℝ) (hC : 0 ≤ C) : 0 ≤ windowLen C x :=
  mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg x)) (sq_nonneg (Real.log x))

/-- Sanity check 2: every short-interval sum `μ_C(x)` is nonnegative. -/
theorem shortIntervalLPFSum_nonneg (C x : ℝ) : 0 ≤ shortIntervalLPFSum C x :=
  Finset.sum_nonneg fun n _ => div_nonneg (Nat.cast_nonneg n.minFac) (Nat.cast_nonneg n)

/-- Sanity check 3: Conjecture 1.8 (`μ_C(x) = 4C + o(1)`) implies an affirmative answer to
    the composite-only Erdős–Graham Problem #462 (`C = 1`, `c₀ = 3`). -/
theorem uniformConjecture_implies_erdosGraham
    (h : UniformShortIntervalLPFSumConjecture) :
    ErdosGrahamShortIntervalLPFLowerBound := by
  obtain ⟨X0, hX0, hbound⟩ := h 1 (by norm_num) 1 (by norm_num)
  refine ⟨1, 3, X0, by norm_num, by norm_num, hX0, fun x hx => ?_⟩
  have hlow : -(1 : ℝ) ≤ shortIntervalLPFSum 1 x - 4 * 1 := (abs_le.mp (hbound x hx)).1
  linarith

end DriveCurated.Batch209.FM615
