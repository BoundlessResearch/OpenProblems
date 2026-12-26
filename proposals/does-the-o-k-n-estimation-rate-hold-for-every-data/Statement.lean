/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B164db-DB784): does the
O(k/n) estimation rate hold for every data-dependent k-heavy-hitter neighborhood event?

Source: V. Feldman, S. Kale, V. Raman, K. Talwar and A. Tewari, "A Unified Framework for
Probability Estimation of Data-Dependent Events" (arXiv:2610.41244, 30 Oct 2026), Section 5.
For a function `N : X → 2^X` ("neighborhood function") and multiplicity `k ≥ 1`, consider the
data-dependent event `G(S) = ⋃_{x ∈ c_k(S)} N(x)`, where `c_k(S)` is the set of points occurring
exactly `k` times in the sample `S` (the "k-heavy hitters").  Theorem 5.7 proves that this event
is `O((k + log n)/n)`-estimatable via the leave-one-out estimator, and the paper writes, VERBATIM:
"Unlike Lemma 5.6, this result has an additional log n term, and we leave whether the rate O(k/n)
holds for every neighborhood function as an open question."  (For the plain heavy-hitter set
`c_k(S)` itself, the clean O(k/n) rate is classical, McAllester–Schapire 2000.)  The question is
genuinely open.

What `Goal` states: there is a universal constant `C > 0` such that for every multiplicity `k ≥ 1`
and every neighborhood function `N`, the event `G(S) = ⋃_{x : count_S(x) = k} N(x)` is
`C·k/n`-estimatable: for every sample size `n ≥ 1` there is an estimator `hatP` (a function of the
sample alone) whose mean-squared error (MSE) in estimating the true probability mass of `G(S)` is at
most `C·k/n`, uniformly over all distributions.  This is exactly "the rate O(k/n) holds for every
neighborhood function".

Modelling choices and the fix applied to the submitted set:
* The submitted Lean mis-identified the objects.  (i) Its `k` was a NEIGHBORHOOD-SIZE bound
  (`NeighborhoodFn` carried `hSize : (nbr x).card ≤ k`), whereas the paper's `k` is the HEAVY-HITTER
  MULTIPLICITY.  (ii) Its event (`sampleNeighborhood`) was the union of `N(S_i)` over ALL `n` sample
  points, whereas the paper's event is the union of `N(x)` over the points `x` occurring exactly `k`
  times.  The union over all sample points is a different quantity the paper separately notes is
  already O(1/n)-estimatable, so the submitted statement did not capture the open question.  Here
  `NeighborhoodFn` is an arbitrary function `Fin X → Finset (Fin X)` with NO size bound, `k` is the
  multiplicity, and the event is the union over the exact-`k`-count heavy hitters.
* A distribution over the finite domain `Fin X` is a `FiniteProbDist` (nonnegative weights summing
  to 1).  A sample of size `n` is an ordered tuple `S : Fin n → Fin X`; its probability weight under
  an i.i.d. draw is `sampleWeight P S = ∏_i P(S i)`.  `count S x` is the number of indices `i` with
  `S i = x`; `heavyHitters k S` is the set of `x` with `count S x = k`.  `eventMass P N k S` is the
  true probability mass `Pr_{y ∼ P}[y ∈ G(S)]` of the event.
* "O(k/n)-estimatable" is the framework's notion of mean-squared error (MSE): an estimator
  `hatP : (Fin n → Fin X) → ℝ` with `E_{S ∼ P^n} [(hatP S − eventMass)^2] ≤ C·k/n`.  The expectation is
  the sum over all samples weighted by `sampleWeight`.
* The constant `C` is universal and quantified before `k`, `n`, `N` and `P`, matching "the rate
  O(k/n)".  Guards `X ≥ 1`, `k ≥ 1`, `n ≥ 1` exclude degenerate cases.  This is the yes/no question
  the paper leaves open; no answer is presumed.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.HeavyHitterNeighborhoodEstimation

/-- A probability distribution over the finite domain `Fin X`. -/
structure FiniteProbDist (X : Nat) where
  prob : Fin X → Real
  hNonneg : ∀ x, 0 ≤ prob x
  hSumOne : (Finset.univ : Finset (Fin X)).sum prob = 1

/-- A neighborhood function `N : X → 2^X`.  No cardinality bound: `k` below is the heavy-hitter
multiplicity, not a neighborhood size. -/
structure NeighborhoodFn (X : Nat) where
  nbr : Fin X → Finset (Fin X)

/-- Number of times `x` occurs in the sample `S : Fin n → Fin X`. -/
def count {X n : Nat} (S : Fin n → Fin X) (x : Fin X) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => S i = x)).card

/-- The set of `k`-heavy hitters of `S`: points occurring exactly `k` times (`c_k(S)`). -/
def heavyHitters {X n : Nat} (k : Nat) (S : Fin n → Fin X) : Finset (Fin X) :=
  (Finset.univ : Finset (Fin X)).filter (fun x => count S x = k)

/-- The data-dependent event `G(S) = ⋃_{x ∈ c_k(S)} N(x)`. -/
def heavyHitterEvent {X n : Nat} (N : NeighborhoodFn X) (k : Nat) (S : Fin n → Fin X) :
    Finset (Fin X) :=
  (heavyHitters k S).biUnion (fun x => N.nbr x)

/-- True probability mass `Pr_{y ∼ P}[y ∈ G(S)]` of the data-dependent event. -/
def eventMass {X n : Nat} (P : FiniteProbDist X) (N : NeighborhoodFn X) (k : Nat)
    (S : Fin n → Fin X) : Real :=
  (heavyHitterEvent N k S).sum P.prob

/-- Probability weight of an i.i.d. sample `S : Fin n → Fin X` under distribution `P`. -/
def sampleWeight {X n : Nat} (P : FiniteProbDist X) (S : Fin n → Fin X) : Real :=
  (Finset.univ : Finset (Fin n)).prod (fun i => P.prob (S i))

/-- Mean-squared error (MSE) of an estimator `hatP` for `eventMass`, under `P^n`. -/
def expectedError {X n : Nat} (P : FiniteProbDist X) (N : NeighborhoodFn X) (k : Nat)
    (hatP : (Fin n → Fin X) → Real) : Real :=
  (Finset.univ : Finset (Fin n → Fin X)).sum
    (fun S => sampleWeight P S * (hatP S - eventMass P N k S) ^ 2)

/-- **DB784 (Feldman–Kale–Raman–Talwar–Tewari, arXiv:2610.41244, open question after Theorem 5.7).**
Does the rate `O(k/n)` hold for every neighborhood function?  Formally: is there a universal
constant `C > 0` such that for every domain `Fin X`, every multiplicity `k ≥ 1`, every neighborhood
function `N`, and every sample size `n ≥ 1`, there is an estimator `hatP` of the probability mass of
the heavy-hitter neighborhood event `G(S) = ⋃_{x : count_S(x) = k} N(x)` whose expected absolute
error is at most `C·k/n`, uniformly over all distributions `P` on `Fin X`? -/
def Goal : Prop :=
  ∃ C : Real, 0 < C ∧
    ∀ (X k n : Nat), 1 ≤ X → 1 ≤ k → 1 ≤ n →
      ∀ N : NeighborhoodFn X,
        ∃ hatP : (Fin n → Fin X) → Real,
          ∀ P : FiniteProbDist X,
            expectedError P N k hatP ≤ C * (k : Real) / (n : Real)

end Boundless.Problems.Curated.HeavyHitterNeighborhoodEstimation
