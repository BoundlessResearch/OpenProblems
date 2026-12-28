/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B193ai-AS1557): Foregger's
conjecture on permanents of powers of doubly stochastic matrices.

Foregger (1978; Minc, Permanents, p. 157; restated in Zhang, An update on a few permanent
conjectures, arXiv:1608.02844, Section 7) conjectured that for every `n` there is an integer `k`,
depending only on `n`, such that `per(A^k) ≤ per(A)` for all `n × n` doubly stochastic matrices `A`.
Chang (1984, 1990) proved it under extra conditions, for instance when `1/2 < per A < 1`.

Formalisation choices:
* Doubly stochastic means nonnegative entries with all row and column sums equal to `1`;
  `Matrix.permanent` is Mathlib's permanent and `A ^ k` the matrix power.
* The source says "positive integer `k`", but `k = 1` makes the statement trivial; `Goal`
  requires `k ≥ 2`, which is the intended reading of the conjecture.
-/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.ForeggerPermanentPower

open Matrix

/-- `A` is doubly stochastic. -/
def DoublyStochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

/-- Foregger's conjecture: for every `n ≥ 1` there is `k ≥ 2` with `per(A^k) ≤ per(A)` for every
`n × n` doubly stochastic matrix `A`. -/
def Goal : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 2 ≤ k ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ, DoublyStochastic A → (A ^ k).permanent ≤ A.permanent

end Boundless.Problems.Curated.ForeggerPermanentPower
