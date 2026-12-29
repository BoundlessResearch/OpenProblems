/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B159db-DB767): does every
single-pass streaming algorithm that beats the ratio 2/9 for Max-3-AND need Omega(sqrt n) space?

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs" (arXiv:2510.10714), Conjecture 6 (verbatim): "For every eps > 0, every single-pass streaming
algorithm which (2/9 + eps)-approximates Max-3-AND uses Omega(sqrt(n)) space." Max-3-AND is the
Boolean Max-CSP whose predicate is the conjunction of three literals (x_1 /\ x_2 /\ x_3 under all
sign patterns). The threshold 2/9 is the ratio achieved by O(log n)-space linear sketching; the
matching sqrt(n) lower bound is known in the sketching model (Chou-Golovnev-Sudan-Velingker-Velusamy)
but is open against general single-pass streaming algorithms. Distinct from the Conjecture 5 entry
CS-E-STRM-0114 (multi-pass Max-Cut), the Conjecture 7 entry CS-E-STRM-0113 (Max-k-Monarchy), the
Conjecture 1 entry CS-E-STRM-0013 (random-order Max-Cut) and the Conjecture 9 entry CS-E-STRM-0110,
all from the same paper.

What `Goal` states: for every eps > 0 there is a constant c > 0 and a threshold N0 such that for all
n >= N0, every single-pass streaming algorithm on n-variable instances that (2/9 + eps)-approximates
Max-3-AND on every nonempty stream uses space `s` with `c * n <= s^2`, i.e. `s = Omega(sqrt n)`.

Formalisation choices and the repair of the supplied statement:
* A streaming algorithm keeps `spaceBits` bits of memory (`2^spaceBits` states), carries `randCount`
  random seeds (public coins, not charged to space; success means at least 2/3 of the seeds are
  correct), folds the stream left to right, and outputs a real estimate.
* Approximation is stated on the CSP *value* (fraction of satisfiable constraints), exactly as the
  source defines an alpha-approximation: `alpha * (opt / |S|) <= estimate <= opt / |S|`, where `opt`
  is the maximum number of simultaneously satisfiable constraints of the stream `S`. The supplied
  formalisation instead compared the estimate to the raw count `opt`, which is unbounded as the
  stream length grows (constraints may repeat), while the estimate has a finite image: no algorithm
  could meet the premise, so the implication was vacuously true. Normalising by `|S|` bounds the
  target in `[0,1]`, so the premise is satisfiable (the known o(n)-space sketching algorithm
  witnesses it) and the statement is non-vacuous. This is the same repair applied to the sibling
  entries CS-E-STRM-0113 and CS-E-STRM-0114. Streams may repeat constraints, as in the source;
  empty streams are excluded by `1 <= |S|`.
* The `Omega(sqrt n)` lower bound is written over naturals as `c * n <= spaceBits^2` (`c : Nat`,
  `c > 0`), equivalent to `spaceBits >= sqrt(c * n)`, avoiding a real square root.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.Max3AndStreamingSqrtLowerBound

/-- A single `3-AND` constraint `(l_1 /\ l_2 /\ l_3)` on `n` Boolean variables; `signs j = true`
means the `j`-th literal is negated. -/
structure And3Constraint (n : Nat) where
  vars : Fin 3 → Fin n
  signs : Fin 3 → Bool

/-- Whether assignment `assign : Fin n -> Bool` satisfies the `3-AND` constraint `c`. -/
def And3Constraint.satisfied {n : Nat} (c : And3Constraint n) (assign : Fin n → Bool) : Bool :=
  (List.finRange 3).all (fun j => xor (assign (c.vars j)) (c.signs j))

/-- Number of satisfied `3-AND` constraints in a stream `S` under `assign`. -/
def and3SatCount {n : Nat} (S : List (And3Constraint n)) (assign : Fin n → Bool) : Nat :=
  (S.filter (fun c => c.satisfied assign)).length

/-- A randomised single-pass streaming estimation algorithm using `spaceBits` bits of memory and
`randCount` public random seeds. -/
structure SinglePassAnd3Streamer (n : Nat) where
  spaceBits : Nat
  randCount : Nat
  hRand : 1 ≤ randCount
  initState : Fin randCount → Fin (2 ^ spaceBits)
  update : Fin randCount → Fin (2 ^ spaceBits) → And3Constraint n → Fin (2 ^ spaceBits)
  estimate : Fin randCount → Fin (2 ^ spaceBits) → Real

/-- Fold the streaming state over a constraint stream `S` under seed `r`. -/
def SinglePassAnd3Streamer.runStream {n : Nat}
    (A : SinglePassAnd3Streamer n) (r : Fin A.randCount)
    (S : List (And3Constraint n)) : Fin (2 ^ A.spaceBits) :=
  S.foldl (A.update r) (A.initState r)

/-- `A` achieves an `alpha`-approximation of the Max-3-AND *value* on a nonempty stream `S` with
probability at least `2/3`: on at least `2/3` of the seeds the estimate lies in
`[alpha * (opt / |S|), opt / |S|]`, where `opt` is the optimum number of satisfiable constraints. -/
def SinglePassAnd3Streamer.approximatesOn {n : Nat}
    (A : SinglePassAnd3Streamer n) (alpha : Real)
    (S : List (And3Constraint n)) : Prop :=
  1 ≤ S.length →
  ∀ optCount : Nat,
    (∃ assign : Fin n → Bool, and3SatCount S assign = optCount) →
    (∀ assign : Fin n → Bool, and3SatCount S assign ≤ optCount) →
    open Classical in
    3 * (Finset.univ.filter (fun r : Fin A.randCount =>
      let est := A.estimate r (A.runStream r S)
      alpha * ((optCount : Real) / (S.length : Real)) ≤ est ∧
        est ≤ (optCount : Real) / (S.length : Real))).card ≥ 2 * A.randCount

/-- DB767 (Singer, Conjecture 6): for every `eps > 0`, every single-pass streaming algorithm that
`(2/9 + eps)`-approximates Max-3-AND on every nonempty `n`-variable stream uses `Omega(sqrt n)`
space (`c * n <= spaceBits^2`). -/
def Goal : Prop :=
  ∀ (eps : Real), 0 < eps →
    ∃ (c : Nat) (N0 : Nat), 0 < c ∧
      ∀ (n : Nat), N0 ≤ n →
        ∀ (A : SinglePassAnd3Streamer n),
          (∀ S : List (And3Constraint n), A.approximatesOn (2 / 9 + eps) S) →
          c * n ≤ A.spaceBits ^ 2

end Boundless.Problems.Curated.Max3AndStreamingSqrtLowerBound
