import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# FM571: Two Ramanujan-Type Series for $1/\pi$ Involving the Sun Polynomials $S_k^{(2)}$

## Primary Source
Zhi-Wei Sun, "A family of polynomials and related congruences and series,"
arXiv:2505.02767v4 (Feb 2026) / *Frontiers in Combinatorics and Number Theory* 2 (2026), 1–22,
Conjecture 1.2 (equations (1.14) and (1.15)).

## Statement
For $k \in \mathbb{N}$, define the polynomial
$$S_k^{(2)}(x) := \sum_{i=0}^{k} \sum_{j=0}^{k} \binom{k}{i}^2 \binom{k}{j}^2 \binom{i+j}{i} x^{i+j}.$$
Conjecture 1.2 asserts the two Ramanujan-type identities:
$$\sum_{k=0}^{\infty} (7k + 1)\,\frac{S_k^{(2)}(1/11)}{9^k} = \frac{5445}{104\sqrt{39}\,\pi}, \qquad
  \sum_{k=0}^{\infty} (1365k + 181)\,\frac{S_k^{(2)}(1/18)}{16^k} = \frac{1377}{\sqrt{2}\,\pi}.$$
-/

namespace DriveCurated.Batch187.FM571

/-- The polynomial $S_k^{(2)}(x) = \sum_{i,j=0}^k \binom{k}{i}^2 \binom{k}{j}^2 \binom{i+j}{i} x^{i+j}$
introduced by Zhi-Wei Sun (2025/2026), equation (1.1) at $m = 2$. -/
def sunPolyS2 (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
    ((Nat.choose k i ^ 2 * Nat.choose k j ^ 2 * Nat.choose (i + j) i : ℕ) : ℝ) * x ^ (i + j)

/-- **Sun's Conjecture 1.2 (FM571)**:
Both Ramanujan-type series for $1/\pi$ involving $S_k^{(2)}(1/11)$ and $S_k^{(2)}(1/18)$ hold. -/
def SunPolynomialSeriesConjecture : Prop :=
  HasSum (fun k : ℕ => ((7 * k + 1 : ℕ) : ℝ) * sunPolyS2 k ((1 : ℝ) / 11) / (9 : ℝ) ^ k)
      (5445 / (104 * Real.sqrt 39 * Real.pi)) ∧
    HasSum (fun k : ℕ => ((1365 * k + 181 : ℕ) : ℝ) * sunPolyS2 k ((1 : ℝ) / 18) / (16 : ℝ) ^ k)
      (1377 / (Real.sqrt 2 * Real.pi))

/-- Sanity check 1: $S_0^{(2)}(x) = 1$ for every $x \in \mathbb{R}$. -/
theorem sunPolyS2_zero (x : ℝ) : sunPolyS2 0 x = 1 := by
  simp [sunPolyS2]

/-- Sanity check 2: $S_1^{(2)}(1) = 5 = A_1$, matching Apéry number $A_1 = \sum_{k=0}^1 \binom{1}{k}^2 \binom{1+k}{k}^2 = 1 + 4 = 5$. -/
theorem sunPolyS2_one_one : sunPolyS2 1 1 = 5 := by
  simp [sunPolyS2, Finset.sum_range_succ]
  norm_num

end DriveCurated.Batch187.FM571
