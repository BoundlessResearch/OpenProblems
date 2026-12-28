/-
Boundless Curated CS-D-LANG-0188: are the Samsonov–Shur lower bounds for the Abelian repetition
threshold strict for every alphabet size `k ≠ 5`?

Question: the Abelian repetition threshold `ART(k)` separates the fractional Abelian powers that are
avoidable by an infinite word over `k` letters from those that are not. Samsonov and Shur (RAIRO
ITA 2012) proved `ART(2) ≥ 11/3`, `ART(3) ≥ 2`, `ART(4) ≥ 9/5` and `ART(k) ≥ (k - 2)/(k - 3)` for
`k ≥ 5`, and conjectured these bounds to be tight. Petrova and Shur ("Abelian Repetition Threshold
Revisited", arXiv:2109.09306) conjecture instead "that the lower bounds for ART(k) by Samsonov and
Shur are not tight for all k except for k=5" and prove this for `k = 6, 7, 8, 9, 10`. Are the
bounds strict for every `k ≥ 2` with `k ≠ 5`? Open for `k ∈ {2, 3, 4}` and `k ≥ 11`.

What `Goal` states: for every `k ≥ 2` with `k ≠ 5` there is a rational `α` strictly above the
Samsonov–Shur bound `ssBound k` such that every infinite word over `Fin k` contains an Abelian power
of exponent at least `α`. This is equivalent to `ART(k) > ssBound k`. `KnownSixToTen` records the
Petrova–Shur theorem for `6 ≤ k ≤ 10`.

Formalisation choices (Petrova–Shur's definition of fractional Abelian powers): for `1 < α ≤ 2` an
`α`-A-power is a word `v u v'` with `v ∼ v'` (same Parikh vector) and `|v u v'| / |v u| = α`; for
`α > 2` it is `u₁ ⋯ u_q u'` with `q = ⌊α⌋`, `u₁ ∼ ⋯ ∼ u_q` and `u'` Abelian equivalent to a prefix of
`u₁`, where `α = |u₁ ⋯ u_q u'| / |u₁|`. Both cases are captured uniformly: the factor of length `L`
starting at position `i` has Abelian period `d` (`1 ≤ d < L`) when each of its `L / d` complete
blocks of length `d` is Abelian equivalent to the first block and its remaining tail of length
`L % d` is Abelian equivalent to the prefix of the same length; its exponent is `L / d`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat

namespace Boundless.Problems.Curated.AbelianRepetitionThresholdNotTight

/-- Number of occurrences of the letter `a` in the factor `w[i, i + len)`. -/
def letterCount {k : ℕ} (w : ℕ → Fin k) (i len : ℕ) (a : Fin k) : ℕ :=
  ((Finset.range len).filter (fun j => w (i + j) = a)).card

/-- The factors `w[i, i + len)` and `w[j, j + len)` are Abelian equivalent. -/
def AbelianEquiv {k : ℕ} (w : ℕ → Fin k) (i j len : ℕ) : Prop :=
  ∀ a : Fin k, letterCount w i len a = letterCount w j len a

/-- The factor `w[i, i + L)` is a fractional Abelian power with period `d`, of exponent `L / d`. -/
def AbelianPowerAt {k : ℕ} (w : ℕ → Fin k) (i L d : ℕ) : Prop :=
  1 ≤ d ∧ d < L ∧
    (∀ q, q < L / d → AbelianEquiv w i (i + q * d) d) ∧
    AbelianEquiv w i (i + (L / d) * d) (L % d)

/-- `w` contains an Abelian power of exponent at least `α`. -/
def ContainsAbelianPower {k : ℕ} (α : ℚ) (w : ℕ → Fin k) : Prop :=
  ∃ i L d : ℕ, AbelianPowerAt w i L d ∧ α * d ≤ L

/-- The Samsonov–Shur lower bound for `ART(k)`. -/
def ssBound (k : ℕ) : ℚ :=
  if k = 2 then 11 / 3 else if k = 3 then 2 else if k = 4 then 9 / 5
  else ((k : ℚ) - 2) / ((k : ℚ) - 3)

/-- `ART(k)` exceeds `b`: some exponent above `b` is unavoidable over `k` letters. -/
def ArtExceeds (k : ℕ) (b : ℚ) : Prop :=
  ∃ α : ℚ, b < α ∧ ∀ w : ℕ → Fin k, ContainsAbelianPower α w

/-- Petrova–Shur conjecture: the Samsonov–Shur bounds are strict for every `k ≥ 2` except `k = 5`. -/
def Goal : Prop := ∀ k : ℕ, 2 ≤ k → k ≠ 5 → ArtExceeds k (ssBound k)

/-- Known (Petrova–Shur, arXiv:2109.09306): the bounds are strict for `k = 6, …, 10`. -/
def KnownSixToTen : Prop := ∀ k : ℕ, 6 ≤ k → k ≤ 10 → ArtExceeds k (ssBound k)

end Boundless.Problems.Curated.AbelianRepetitionThresholdNotTight
