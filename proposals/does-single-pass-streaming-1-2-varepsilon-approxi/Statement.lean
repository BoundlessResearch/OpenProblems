/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B158db-DB765): does every
single-pass streaming algorithm that beats the trivial ratio for Max-k-Monarchy need Omega(sqrt n)
space?

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs" (arXiv:2510.10714), Conjecture 7 (verbatim): "For every k >= 5 and eps > 0, every single-pass
streaming algorithm which (1/2 + eps)-approximates Max-kMonarchy uses Omega(sqrt(n)) space." The
k-Monarchy predicate is kMonarchy(x_1,...,x_k) = (x_2 /\ ... /\ x_k) \/ (x_1 /\ (x_2 \/ ... \/ x_k)),
and Max-k-Monarchy is the Boolean Max-CSP over the family {kMonarchy composed with sign flips}. The
trivial approximation ratio is 1/2; beating it by a constant eps is the content of the conjecture.
The matching sketching lower bound (Chou-Golovnev-Sudan-Velingker-Velusamy, 2022) is known; the
general streaming case is open. Distinct from the Conjecture 1 entry CS-E-STRM-0013 (random-order
Max-Cut) from the same paper.

What `Goal` states: for every k >= 5 and every eps > 0 there is a constant c > 0 and a threshold N0
such that for all n >= N0, every single-pass streaming algorithm on n-variable instances that
(1/2 + eps)-approximates Max-k-Monarchy on every nonempty stream uses space `s` with `c * n <= s^2`,
i.e. `s = Omega(sqrt n)`.

Formalisation choices and the repair of the supplied statement:
* A streaming algorithm keeps `spaceBits` bits of memory (`2^spaceBits` states), carries `randCount`
  random seeds (public coins, not charged to space; success means at least 2/3 of the seeds are
  correct), folds the stream left to right, and outputs a real estimate.
* Approximation is stated on the CSP *value* (fraction of satisfiable constraints), exactly as the
  source defines an alpha-approximation: `alpha * (opt / |S|) <= estimate <= opt / |S|`, where
  `opt` is the maximum number of simultaneously satisfiable constraints of the stream `S`. The
  supplied formalisation instead compared the estimate to the raw count `opt`, which is unbounded as
  the stream length grows (constraints may repeat), while the estimate has a finite image: no
  algorithm could meet the premise, so the implication was vacuously true. Normalising by `|S|`
  bounds the target in `[0,1]` (indeed in `[1/2,1]` for Monarchy), so the premise is satisfiable
  (the known o(n)-space sketching algorithm witnesses it) and the statement is non-vacuous. Streams
  are allowed to repeat constraints, as in the source; empty streams are excluded by `1 <= |S|`.
* The `Omega(sqrt n)` lower bound is written over naturals as `c * n <= spaceBits^2` (`c : Nat`,
  `c > 0`), which is equivalent to `spaceBits >= sqrt(c * n)`, avoiding a real square root.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.MaxKMonarchyStreamingSqrtLowerBound

/-- The k-ary Monarchy predicate (`k >= 1`):
`kMonarchy(x_1,...,x_k) = (x_2 /\ ... /\ x_k) \/ (x_1 /\ (x_2 \/ ... \/ x_k))`. -/
def kMonarchyEval (k : Nat) (vals : Fin k → Bool) : Bool :=
  let others : List (Fin k) := (List.finRange k).filter (fun i => i.val ≠ 0)
  let allOthersTrue : Bool := others.all (fun i => vals i)
  let anyOtherTrue : Bool := others.any (fun i => vals i)
  let firstTrue : Bool := if h : 0 < k then vals ⟨0, h⟩ else false
  allOthersTrue || (firstTrue && anyOtherTrue)

/-- A single Max-k-Monarchy constraint on `n` Boolean variables, with a scope and sign flips (the
sign flips realise the family `{kMonarchy composed with Not_b}` of the source). -/
structure MonarchyConstraint (n k : Nat) where
  vars : Fin k → Fin n
  signs : Fin k → Bool

/-- Whether assignment `assign` satisfies constraint `c`. -/
def MonarchyConstraint.satisfied {n k : Nat}
    (c : MonarchyConstraint n k) (assign : Fin n → Bool) : Bool :=
  kMonarchyEval k (fun j => xor (assign (c.vars j)) (c.signs j))

/-- Number of satisfied constraints in a stream `S` under assignment `assign`. -/
def monarchySatCount {n k : Nat}
    (S : List (MonarchyConstraint n k)) (assign : Fin n → Bool) : Nat :=
  (S.filter (fun c => c.satisfied assign)).length

/-- A randomised single-pass streaming estimation algorithm using `spaceBits` bits of memory and
`randCount` public random seeds. -/
structure SinglePassCSPStreamer (n k : Nat) where
  spaceBits : Nat
  randCount : Nat
  hRand : 1 ≤ randCount
  initState : Fin randCount → Fin (2 ^ spaceBits)
  update : Fin randCount → Fin (2 ^ spaceBits) → MonarchyConstraint n k → Fin (2 ^ spaceBits)
  estimate : Fin randCount → Fin (2 ^ spaceBits) → Real

/-- Fold the streaming state over a constraint stream `S` under seed `r`. -/
def SinglePassCSPStreamer.runStream {n k : Nat}
    (A : SinglePassCSPStreamer n k) (r : Fin A.randCount)
    (S : List (MonarchyConstraint n k)) : Fin (2 ^ A.spaceBits) :=
  S.foldl (A.update r) (A.initState r)

/-- `A` achieves an `alpha`-approximation of the Max-k-Monarchy *value* on a nonempty stream `S`
with probability at least `2/3`: on at least `2/3` of the seeds the estimate lies in
`[alpha * (opt / |S|), opt / |S|]`, where `opt` is the optimum number of satisfiable constraints. -/
def SinglePassCSPStreamer.approximatesOn {n k : Nat}
    (A : SinglePassCSPStreamer n k) (alpha : Real)
    (S : List (MonarchyConstraint n k)) : Prop :=
  1 ≤ S.length →
  ∀ optCount : Nat,
    (∃ assign : Fin n → Bool, monarchySatCount S assign = optCount) →
    (∀ assign : Fin n → Bool, monarchySatCount S assign ≤ optCount) →
    open Classical in
    3 * (Finset.univ.filter (fun r : Fin A.randCount =>
      let est := A.estimate r (A.runStream r S)
      alpha * ((optCount : Real) / (S.length : Real)) ≤ est ∧
        est ≤ (optCount : Real) / (S.length : Real))).card ≥ 2 * A.randCount

/-- DB765 (Singer, Conjecture 7): for every `k >= 5` and `eps > 0`, every single-pass streaming
algorithm that `(1/2 + eps)`-approximates Max-k-Monarchy on every nonempty `n`-variable stream uses
`Omega(sqrt n)` space (`c * n <= spaceBits^2`). -/
def Goal : Prop :=
  ∀ (k : Nat), 5 ≤ k →
    ∀ (eps : Real), 0 < eps →
      ∃ (c : Nat) (N0 : Nat), 0 < c ∧
        ∀ (n : Nat), N0 ≤ n →
          ∀ (A : SinglePassCSPStreamer n k),
            (∀ S : List (MonarchyConstraint n k), A.approximatesOn (1 / 2 + eps) S) →
            c * n ≤ A.spaceBits ^ 2

end Boundless.Problems.Curated.MaxKMonarchyStreamingSqrtLowerBound
