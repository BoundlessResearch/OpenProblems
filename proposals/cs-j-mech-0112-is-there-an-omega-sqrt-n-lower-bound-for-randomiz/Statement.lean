/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B127db-TC769): for randomized
strategyproof obnoxious facility location on `[0,1]` under the minimum-utility (egalitarian)
objective, is there an `Ω(√n)` lower bound on the worst-case approximation ratio?

Source: Hau Chan, Jianan Lin and Chenhao Wang, "Improved Randomized Approximations for Strategic
Obnoxious Facility Location" (ISAAC 2026 / arXiv:2609.07261, 2026), Section 5: "For minimum utility,
the true asymptotic order remains far from settled: while we suspect that an Ω(√n) lower bound may
hold, our current techniques only prove a constant lower bound." It remains open: the same authors'
AAMAS 2026 follow-up (arXiv:2512.18620) gives an `O(√n)` upper bound and only constant lower bounds,
with the gap explicitly acknowledged.

What `Goal` states: there is a constant `c > 0` such that for all large `n`, every randomized
strategyproof mechanism `M` has worst-case ratio at least `c√n`, written division- and
root-free as `c² · n · ALG² ≤ OPT²` where `ALG = E_M[minDist]` and `OPT = minDist x yOpt`.

Modelling choices and caveats (carried into the README):
* Agents are obnoxious (maximise distance), utility `|x_i - y|`; the social objective is the minimum
  agent distance. A mechanism outputs a distribution on `[0,1]` represented by its
  Riesz–Markov–Kakutani expectation functional (positive, linear, normalised), capturing both
  discrete and continuous randomized mechanisms.
* Quantifying over all such functionals is broader than genuine Borel distributions, which only
  STRENGTHENS a lower bound (a lower bound against more objects is at least as strong).
* `minDist` folds `min acc |x i - y|` seeded at `1`, which is exact for valid profiles with
  `y ∈ [0,1]` and `n ≥ 1`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.ObnoxiousFacilityMinUtilitySqrtLowerBound

/-- A location profile of `n` strategic agents on the line. -/
abbrev UnitProfile (n : Nat) := Fin n → ℝ

/-- Every agent's private location lies in the normalized unit interval `[0, 1]`. -/
def ValidProfile {n : Nat} (x : UnitProfile n) : Prop :=
  ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1

/-- Minimum distance from any agent in profile `x` to facility location `y` on `[0, 1]`.
    Starting the fold at `1` yields the exact minimum whenever `ValidProfile x` and `y ∈ [0, 1]`
    and `n ≥ 1`, since `|x i - y| ≤ 1` for all `i`. -/
noncomputable def minDist {n : Nat} (x : UnitProfile n) (y : ℝ) : ℝ :=
  (List.finRange n).foldl (fun acc i => min acc |x i - y|) 1

/-- A probability distribution on `[0, 1]` represented via its Riesz–Markov–Kakutani
    expectation functional (positive, linear, and normalized on `[0, 1]`), capturing both
    discrete and continuous randomized mechanisms. -/
structure UnitProbDist where
  expect : (ℝ → ℝ) → ℝ
  expect_const_one : expect (fun _ => 1) = 1
  expect_add : ∀ f g : ℝ → ℝ, expect (fun y => f y + g y) = expect f + expect g
  expect_smul : ∀ (c : ℝ) (f : ℝ → ℝ), expect (fun y => c * f y) = c * expect f
  expect_nonneg : ∀ f : ℝ → ℝ, (∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ f y) → 0 ≤ expect f

/-- A randomized obnoxious facility location mechanism `M` on `[0, 1]` is strategyproof
    (in expectation) if no agent can strictly increase their expected distance to the facility
    by misreporting their location. -/
def IsStrategyproof {n : Nat} (M : UnitProfile n → UnitProbDist) : Prop :=
  ∀ (x : UnitProfile n), ValidProfile x →
    ∀ (i : Fin n) (x'_i : ℝ), 0 ≤ x'_i → x'_i ≤ 1 →
      let x' : UnitProfile n := fun j => if j = i then x'_i else x j
      (M x').expect (fun y => |x i - y|) ≤ (M x).expect (fun y => |x i - y|)

/-- For the minimum-utility objective in strategic obnoxious facility location on `[0, 1]`, is there
    a constant `c > 0` such that for all large `n`, every randomized strategyproof mechanism has
    worst-case approximation ratio at least `c√n`? -/
def Goal : Prop :=
  ∃ (c : ℝ), 0 < c ∧
    ∃ (n0 : Nat), 2 ≤ n0 ∧
      ∀ (n : Nat), n0 ≤ n →
        ∀ (M : UnitProfile n → UnitProbDist), IsStrategyproof M →
          ∃ (x : UnitProfile n) (yOpt : ℝ),
            ValidProfile x ∧ 0 ≤ yOpt ∧ yOpt ≤ 1 ∧ 0 < minDist x yOpt ∧
            c ^ 2 * (n : ℝ) * ((M x).expect (fun y => minDist x y)) ^ 2 ≤ (minDist x yOpt) ^ 2

end Boundless.Problems.Curated.ObnoxiousFacilityMinUtilitySqrtLowerBound
