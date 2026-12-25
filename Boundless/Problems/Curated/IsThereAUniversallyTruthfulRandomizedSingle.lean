/-
Boundless Curated DriveCurated B161db-TC901 — Constant-in-n universally truthful randomized
auction under c-single-crossing interdependent values.

Source: Michal Feldman, "When Your Signal Matters to a Rival: Truthful Auctions with
Interdependent Values", arXiv:2612.01633v1 (1 Dec 2026).

Verbatim: "Whether a randomized mechanism can guarantee a factor depending only on c for arbitrary
numbers of bidders and signal levels remains open."

`Goal` asks: for every c >= 1, is there an approximation factor alpha(c) depending ONLY on c
(independent of both the number of bidders n and the signal-alphabet size k) such that every
c-single-crossing interdependent-value single-item auction admits a universally truthful
randomized mechanism achieving an alpha(c)-approximation to the optimal social welfare?

Modelling choices and caveats:
* WELFARE-APPROXIMATION form. For a single-item auction the optimal social welfare at signal
  profile `s` is `max_i val i s`; `alpha * expectedWelfare s >= val i s` for every bidder `i` is
  exactly `alpha * expectedWelfare s >= OPT`. The paper studies the welfare-approximation line.
* A UNIVERSALLY TRUTHFUL randomized mechanism is a uniform lottery over `randCount >= 1`
  ex-post incentive-compatible deterministic mechanisms (`TruthfulDetMech`): each deterministic
  mechanism is individually rational and truthful, and the randomized mechanism draws one
  uniformly. The truthfulness constraints make the existence of a good mechanism nontrivial.
* `alpha` is quantified OUTSIDE `n` and `k`, so it is independent of the number of bidders and
  the number of signal levels — the crux of the open question.
* Related site entry CS-J-MECH-0005 (SOS welfare/revenue line) is RELATED BUT DISTINCT; this
  entry is the universally-truthful welfare-approximation question.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.InterdependentAuctionConstantApprox

/-- A single-item interdependent-value auction with `n >= 1` bidders, finite signal alphabet
`Fin k` (`k >= 1`), and monotone nonnegative valuations `val i : (Fin n → Fin k) → Real`. -/
structure InterdepAuction (n k : Nat) where
  hN : 1 ≤ n
  hK : 1 ≤ k
  val : Fin n → (Fin n → Fin k) → Real
  hNonneg : ∀ i s, 0 ≤ val i s
  hMono : ∀ i (s s' : Fin n → Fin k), (∀ j, s j ≤ s' j) → val i s ≤ val i s'

/-- `c`-single-crossing (`c >= 1`): raising bidder `i`'s signal raises bidder `i`'s own value by
at least `1/c` times the increase in any rival `j`'s value. -/
def InterdepAuction.IsCSingleCrossing {n k : Nat} (A : InterdepAuction n k) (c : Real) : Prop :=
  1 ≤ c ∧
  ∀ (i j : Fin n) (s : Fin n → Fin k) (sNew : Fin k),
    s i ≤ sNew →
    let s' : Fin n → Fin k := fun t => if t = i then sNew else s t
    A.val j s' - A.val j s ≤ c * (A.val i s' - A.val i s)

/-- A deterministic ex-post incentive-compatible (truthful) single-item mechanism. -/
structure TruthfulDetMech (n k : Nat) (A : InterdepAuction n k) where
  alloc : (Fin n → Fin k) → Fin n → Bool
  pay : (Fin n → Fin k) → Fin n → Real
  /-- At most one winner per signal profile. -/
  hFeas : ∀ s i j, alloc s i = true → alloc s j = true → i = j
  /-- Ex-post individual rationality. -/
  hIR : ∀ s i, (if alloc s i then A.val i s else 0) - pay s i ≥ 0
  /-- Ex-post incentive compatibility (truthfulness). -/
  hIC : ∀ (i : Fin n) (s : Fin n → Fin k) (report : Fin k),
    let sRep : Fin n → Fin k := fun t => if t = i then report else s t
    (if alloc s i then A.val i s else 0) - pay s i ≥
    (if alloc sRep i then A.val i s else 0) - pay sRep i

/-- A universally truthful randomized mechanism: a uniform lottery over `randCount >= 1`
deterministic truthful mechanisms. -/
structure UnivTruthfulMech (n k : Nat) (A : InterdepAuction n k) where
  randCount : Nat
  hRand : 1 ≤ randCount
  mech : Fin randCount → TruthfulDetMech n k A

/-- Expected social welfare of a universally truthful mechanism at signal profile `s`. -/
noncomputable def UnivTruthfulMech.expectedWelfare {n k : Nat} {A : InterdepAuction n k}
    (M : UnivTruthfulMech n k A) (s : Fin n → Fin k) : Real :=
  (Finset.univ.sum (fun r : Fin M.randCount =>
    Finset.univ.sum (fun i : Fin n =>
      if (M.mech r).alloc s i then A.val i s else 0))) / (M.randCount : Real)

/--
**TC901 (Feldman et al. 2026, arXiv:2612.01633)**: for every `c >= 1`, does there exist an
approximation factor `alpha(c)` depending only on `c` (independent of the number of bidders `n`
and the signal-alphabet size `k`) such that every `c`-single-crossing interdependent-value
auction admits a universally truthful randomized mechanism achieving an `alpha(c)`-approximation
to the optimal social welfare?
-/
def Goal : Prop :=
  ∀ c : Real, 1 ≤ c →
    ∃ alpha : Real, 1 ≤ alpha ∧
      ∀ (n k : Nat) (A : InterdepAuction n k),
        A.IsCSingleCrossing c →
        ∃ M : UnivTruthfulMech n k A,
          ∀ (s : Fin n → Fin k) (i : Fin n),
            alpha * M.expectedWelfare s ≥ A.val i s

end Boundless.Problems.Curated.InterdependentAuctionConstantApprox
