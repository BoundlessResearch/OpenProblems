/-
Boundless Curated MATH-CO-COMB-0160: is there a sequence of finite subtraction games whose eventual
period grows exponentially in the largest move?

Question: Larsson and Saha ("A brief conversation about subtraction games", arXiv:2405.20054v2)
state this as Conjecture 1, attributing the observation to A. Flammenkamp (1997): "There exists a
sequence of subtraction games on finite rulesets with an exponential eventual period length of the
outcomes, with respect to the largest member of the subtraction set." Every finite subtraction game
is eventually periodic; the question is whether the minimal eventual period can grow exponentially
in `max(S)` along a sequence of rulesets.

What `Goal` states: there exists a real `c > 1` such that for every bound `M` there is a finite
nonempty ruleset `S ⊆ {1,2,…}` with `max(S) ≥ M` whose minimal eventual period `p` satisfies
`(p : ℝ) ≥ c ^ max(S)`.

Formalisation choices:
* The normal-play outcome sequence of the one-heap subtraction game with ruleset `S` is
  `isWin S : ℕ → Bool`, defined by well-founded recursion: `isWin S 0 = false` (a P-position), and
  `isWin S (n+1) = true` iff some move `s ∈ S` with `1 ≤ s ≤ n+1` reaches a P-position
  `isWin S (n+1-s) = false`. `true` = N-position (next player wins), `false` = P-position.
* `IsEventualPeriod S p` means `p ≥ 1` and the sequence is `p`-periodic from some index on;
  `IsMinEventualPeriod S p` additionally requires `p` to be least among eventual periods.
* Caveat on strength: the conjecture asks for "a sequence … with an exponential eventual period".
  `Goal` uses a single uniform base `c > 1` valid for all members of the sequence (phrased as: for
  every `M`, a ruleset with `max(S) ≥ M` and period `≥ c^{max(S)}`). This is the standard reading of
  "exponential in `max(S)`" but is a mild strengthening of the literal phrasing, since it forbids the
  base `c` from drifting toward `1` along the sequence.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.SubtractionGamePeriod

open Classical

/-- Outcome sequence of the one-heap normal-play subtraction game with finite ruleset `S`:
`true` denotes an N-position (next player wins) and `false` denotes a P-position. -/
noncomputable def isWin (S : Finset ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    decide (∃ s ∈ S, ∃ _ : 1 ≤ s ∧ s ≤ n + 1,
      have : n + 1 - s < n + 1 := by omega
      isWin S (n + 1 - s) = false)

/-- `p ≥ 1` is an eventual period of the outcome sequence `isWin S`. -/
def IsEventualPeriod (S : Finset ℕ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → isWin S (k + p) = isWin S k

/-- `p` is the minimal eventual period of the outcome sequence `isWin S`. -/
def IsMinEventualPeriod (S : Finset ℕ) (p : ℕ) : Prop :=
  IsEventualPeriod S p ∧ ∀ q : ℕ, IsEventualPeriod S q → p ≤ q

/-- Conjecture 1 (Flammenkamp): there exists a constant `c > 1` such that for every `M`,
there is a finite nonempty ruleset `S ⊆ ℕ_{≥ 1}` with `max(S) ≥ M` whose minimal eventual
period `p` satisfies `(p : ℝ) ≥ c ^ (max(S))`. -/
def Goal : Prop :=
  ∃ c : ℝ, 1 < c ∧
    ∀ M : ℕ, ∃ (S : Finset ℕ) (hS : S.Nonempty) (p : ℕ),
      (∀ s ∈ S, 1 ≤ s) ∧
      M ≤ S.max' hS ∧
      IsMinEventualPeriod S p ∧
      c ^ (S.max' hS) ≤ (p : ℝ)

end Boundless.Problems.Curated.SubtractionGamePeriod
