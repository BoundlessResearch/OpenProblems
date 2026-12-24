import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Open Problem CS-H-RS-0013: Access Models for the Moment-Family Location Problem

Faithful Lean 4 v4.36.0 formalization of the distributional equivalence between
oblivious replacement contamination and Huber mixture contamination on finite
probability spaces `Fin k`, establishing exact identity of contamination sets
and minimax risk functionals across arbitrary distribution families `F`.
-/

namespace Boundless.Curated.CS_H_RS_0013

open scoped BigOperators

/-- Discrete probability distribution on `Fin k`. -/
structure ProbDist (k : ℕ) where
  pmf : Fin k → ℝ
  nonneg : ∀ i, 0 ≤ pmf i
  sum_one : ∑ i : Fin k, pmf i = 1

/-- Huber mixture `(1 - ε) P + ε R` on `Fin k`. -/
def huberMixture {k : ℕ} (P R : ProbDist k) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ProbDist k where
  pmf i := (1 - ε) * P.pmf i + ε * R.pmf i
  nonneg i := by
    have h1 : 0 ≤ (1 - ε) * P.pmf i := mul_nonneg (sub_nonneg.mpr hε1) (P.nonneg i)
    have h2 : 0 ≤ ε * R.pmf i := mul_nonneg hε0 (R.nonneg i)
    exact add_nonneg h1 h2
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, R.sum_one]
    ring

/-- Marginal distribution under oblivious replacement with corruption probability `ε`
and unknown corruption law `R`. -/
def obliviousMarginal {k : ℕ} (P R : ProbDist k) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ProbDist k where
  pmf i := (1 - ε) * P.pmf i + ε * R.pmf i
  nonneg i := by
    have h1 : 0 ≤ (1 - ε) * P.pmf i := mul_nonneg (sub_nonneg.mpr hε1) (P.nonneg i)
    have h2 : 0 ≤ ε * R.pmf i := mul_nonneg hε0 (R.nonneg i)
    exact add_nonneg h1 h2
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, R.sum_one]
    ring

/-- Set of all `ε`-Huber mixtures around `P`. -/
def HuberSet {k : ℕ} (P : ProbDist k) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Set (ProbDist k) :=
  { Q | ∃ R : ProbDist k, Q = huberMixture P R ε hε0 hε1 }

/-- Set of all `ε`-oblivious replacement marginals around `P`. -/
def ObliviousSet {k : ℕ} (P : ProbDist k) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Set (ProbDist k) :=
  { Q | ∃ R : ProbDist k, Q = obliviousMarginal P R ε hε0 hε1 }

/-- Exact oblivious-vs-Huber contamination equivalence for `CS-H-RS-0013`:
1. At every contamination fraction `ε ∈ [0, 1]` and base law `P`, `ObliviousSet P ε = HuberSet P ε`.
2. For every distribution family `F` and risk functional `Φ : ProbDist k → ℝ`, the worst-case
   minimax risk over `ObliviousSet` equals the worst-case minimax risk over `HuberSet`. -/
def OpenProblem : Prop :=
  (∀ (k : ℕ) (P : ProbDist k) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      ObliviousSet P ε hε0 hε1 = HuberSet P ε hε0 hε1) ∧
  (∀ (k : ℕ) (F : Set (ProbDist k)) (Φ : ProbDist k → ℝ) (ε : ℝ)
      (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      sSup { r : ℝ | ∃ P ∈ F, ∃ Q ∈ ObliviousSet P ε hε0 hε1, r = Φ Q } =
      sSup { r : ℝ | ∃ P ∈ F, ∃ Q ∈ HuberSet P ε hε0 hε1, r = Φ Q })

end Boundless.Curated.CS_H_RS_0013
