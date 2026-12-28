/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B194ai-AS1558): Zhao's
large sieve conjecture for `k`-th power moduli.

For `k ≥ 2`, `Q, N ≥ 1`, an integer `M` and complex numbers `z_n`, consider
`∑_{q ≤ Q} ∑_{a mod q^k, gcd(a, q^k) = 1} |∑_{M < n ≤ M + N} z_n e(a n / q^k)|²`.
Zhao (2004) conjectured that this is at most `C_{k,ε} Q^ε (Q^{k+1} + N) ∑ |z_n|²` for every
`ε > 0`. The conjecture is open for every `k ≥ 2` (arXiv:2612.04734, Section 1); for `k = 2`
the best unconditional bound exceeds it by `Q^{2/5}` at `N = Q^3` (arXiv:2611.38704).

Formalisation choices:
* `Q^ε` is used as in the source; the variant with `(QN)^ε` is equivalent (for `N ≥ Q^{2k}` the
  classical large sieve already gives the bound, and for smaller `N` the two factors differ by a
  bounded power of `Q^ε`).
* Residues are `0 ≤ a < q^k` coprime to `q^k`; for `q = 1` this is `a = 0`.
* The constant `C` is chosen after `k` and `ε` and before `Q, N, M, z`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval

namespace Boundless.Problems.Curated.ZhaoLargeSievePowerModuli

/-- The exponential sum `∑_{M < n ≤ M + N} z n · exp(2πi n a / m)`. -/
noncomputable def expSum (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (a m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + (N : ℤ)),
    z n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) / (m : ℂ))

/-- The large sieve sum over the moduli `q^k`, `1 ≤ q ≤ Q`, and reduced residues mod `q^k`. -/
noncomputable def powerModuliSum (k Q : ℕ) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q,
    ∑ a ∈ (Finset.range (q ^ k)).filter (fun a => Nat.Coprime a (q ^ k)),
      ‖expSum M N z a (q ^ k)‖ ^ 2

/-- Zhao's conjecture: for all `k ≥ 2` and `ε > 0` there is `C` with
`powerModuliSum k Q M N z ≤ C Q^ε (Q^{k+1} + N) ∑ |z_n|²`. -/
def Goal : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q N : ℕ), 1 ≤ Q → 1 ≤ N → ∀ (M : ℤ) (z : ℤ → ℂ),
        powerModuliSum k Q M N z ≤
          C * (Q : ℝ) ^ ε * ((Q : ℝ) ^ (k + 1) + (N : ℝ)) *
            ∑ n ∈ Finset.Icc (M + 1) (M + (N : ℤ)), ‖z n‖ ^ 2

end Boundless.Problems.Curated.ZhaoLargeSievePowerModuli
