import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Boundless.Curated.CS_C_PRIV_0059

noncomputable section

/-- Number of `true` bits in a binary vector `x : Fin h → Bool`. -/
def honestSum {h : Nat} (x : Fin h → Bool) : Nat :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- Binary randomized response retention probability `p = e^ε / (e^ε + 1)`. -/
def rrKeep (ε : ℝ) : ℝ := Real.exp ε / (Real.exp ε + 1)

/-- Single-user binary randomized response transition probability. -/
def rrBitProb (p : ℝ) (x y : Bool) : ℝ :=
  if y = x then p else 1 - p

/-- Product distribution of `h` independent honest users' RR outputs. -/
def rrVecProb {h : Nat} (p : ℝ) (x y : Fin h → Bool) : ℝ :=
  ∏ i : Fin h, rrBitProb p (x i) (y i)

/-- Anonymized-count PMF of the honest shuffled sum `S_H = ∑_{i ∈ H} Y_i`. -/
def shuffledCountPMF {h : Nat} (p : ℝ) (x : Fin h → Bool) (k : Nat) : ℝ :=
  ∑ y : Fin h → Bool, if honestSum y = k then rrVecProb p x y else 0

/-- Centered debiased estimator for the honest binary sum given total anonymized count `S`,
    honest count `h`, and Byzantine quota `m`. -/
def robEst (h m : Nat) (p : ℝ) (S : Nat) : ℝ :=
  ((S : ℝ) - (m : ℝ) / 2 - (h : ℝ) * (1 - p)) / (2 * p - 1)

/-- Neighboring honest binary datasets differing on at most one coordinate `i*`. -/
def IsNeighbor {h : Nat} (x x' : Fin h → Bool) : Prop :=
  ∃ i0 : Fin h, ∀ i : Fin h, i ≠ i0 → x i = x' i

/-- Complete finite characterization of `CS-C-PRIV-0059` (Manipulation of Shuffled Means):
    1. Exact finite pure-DP tightness (`ε_s = ε` for all `h ≥ 1`, `ε > 0` under RR_p).
    2. Exact finite bias and MSE of the centered debiased estimator `robEst` under `m` arbitrary
       authenticated one-report Byzantine bits (`B ≤ m`), for all `p ∈ (1/2, 1]`.
    3. Exact information-theoretic minimax absolute-error lower bound `min(m, h) / 2` for every
       anonymized-count estimator `est : Nat → ℝ` at `p = 1`. -/
def OpenProblem : Prop :=
  (∀ (h : Nat), 1 ≤ h → ∀ (ε : ℝ), 0 < ε →
    (∀ (x x' : Fin h → Bool), IsNeighbor x x' → ∀ k : Nat,
      shuffledCountPMF (rrKeep ε) x k ≤ Real.exp ε * shuffledCountPMF (rrKeep ε) x' k) ∧
    (∃ (x x' : Fin h → Bool), IsNeighbor x x' ∧
      shuffledCountPMF (rrKeep ε) x h = Real.exp ε * shuffledCountPMF (rrKeep ε) x' h ∧
      0 < shuffledCountPMF (rrKeep ε) x' h)) ∧
  (∀ (h m : Nat) (p : ℝ), (1 / 2 : ℝ) < p → p ≤ 1 →
    ∀ (x : Fin h → Bool) (B : Nat), B ≤ m →
      (∑ y : Fin h → Bool, rrVecProb p x y * robEst h m p (honestSum y + B) =
        (honestSum x : ℝ) + ((B : ℝ) - (m : ℝ) / 2) / (2 * p - 1)) ∧
      (|((B : ℝ) - (m : ℝ) / 2) / (2 * p - 1)| ≤ (m : ℝ) / (2 * (2 * p - 1))) ∧
      (∑ y : Fin h → Bool, rrVecProb p x y * (robEst h m p (honestSum y + B) - (honestSum x : ℝ)) ^ 2 =
        (((B : ℝ) - (m : ℝ) / 2) ^ 2 + (h : ℝ) * p * (1 - p)) / (2 * p - 1) ^ 2)) ∧
  (∀ (h m : Nat) (est : Nat → ℝ),
    ∃ (x0 x1 : Fin h → Bool) (B0 B1 : Nat),
      B0 ≤ m ∧ B1 ≤ m ∧ honestSum x0 + B0 = honestSum x1 + B1 ∧
      ((min m h : Nat) : ℝ) / 2 ≤
        max |est (honestSum x0 + B0) - (honestSum x0 : ℝ)|
            |est (honestSum x1 + B1) - (honestSum x1 : ℝ)|)


end

end Boundless.Curated.CS_C_PRIV_0059
