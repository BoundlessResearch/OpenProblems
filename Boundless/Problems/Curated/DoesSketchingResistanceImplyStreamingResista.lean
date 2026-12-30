/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B160db-DB772): does every
Boolean CSP predicate family that resists o(sqrt n)-space sketching approximation also resist
o(n)-space single-pass streaming approximation?

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs" (SIGACT News; arXiv:2510.10714v1), Conjecture 8 (verbatim, citation markers removed):
"Every predicate family Pi which cannot be nontrivially approximated by o(sqrt(n))-space sketching
algorithms (a la CGSV24) also cannot be nontrivially approximated by o(n)-space streaming
algorithms." The paper presents it as open and makes no claim to prove it (the author "would not
be surprised if this conjecture is false"). A "nontrivial" approximation is one beating the trivial
ratio, which for Max-CSP(P) is the random-assignment density rho(P); the sketching regime is
o(sqrt n) space and the streaming regime is o(n) space.

What `Goal` states: for every Boolean predicate P, if P is sketching-resistant (every sketching
algorithm that beats the random-assignment ratio by any eps > 0 needs Omega(sqrt n) space) then P
is linear-streaming-resistant (every single-pass streaming algorithm that beats it by eps needs
Omega(n) space).

Formalisation choices and the repair of the supplied statement:
* A streaming algorithm keeps `spaceBits` bits of memory (`2^spaceBits` states), carries `randCount`
  public random seeds (not charged to space; success means at least 2/3 of the seeds are correct),
  folds the constraint stream left to right and outputs a real estimate. A sketching algorithm is a
  streaming algorithm whose per-constraint updates compose order-independently (`IsSketching`).
* "Nontrivial" approximation is modelled as beating the random-assignment density `rho(P)` by a
  fixed `eps > 0`, exactly the trivial ratio the source describes as not depending on the instance.
* Approximation is stated on the CSP *value* (fraction of simultaneously satisfiable constraints):
  `alpha * (opt / |S|) <= estimate <= opt / |S|`, where `opt` is the maximum number of satisfiable
  constraints of stream `S`. The supplied formalisation instead compared the estimate to the raw
  count `opt`, which is unbounded as the stream length grows (constraints repeat) while the estimate
  ranges over a finite image, so no fixed-space algorithm could meet the premise: both resistance
  predicates were then vacuously true and the implication trivially true. Normalising by `|S|`
  bounds the target in `[0,1]`, so the premise is satisfiable and the statement is non-vacuous. This
  is the same repair applied to the sibling entries CS-E-STRM-0113/0114/0115. Streams may repeat
  constraints; empty streams are excluded by `1 <= |S|`.
* The sketching lower bound `Omega(sqrt n)` is written over naturals as `c * n <= spaceBits^2`
  (`c : Nat`, `c > 0`) and the streaming lower bound `Omega(n)` as `c * n <= spaceBits`, avoiding a
  real square root.
* Cross-reference: CS-E-STRM-0094 states the *proved* lower-bound direction for a related dichotomy
  (a basic-LP integrality gap forces Omega(n) single-pass streaming space, after Singer-Tulsiani-
  Velusamy arXiv:2604.08731); DB772/this entry is the distinct general implication conjecture
  (Conjecture 8, sketching-resistance => streaming-resistance), still open. The companion dichotomy
  of Singer-Tulsiani-Velusamy (arXiv:2509.17926) is itself conjectural.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.CspSketchingStreamingResistance

/-- A `k`-ary Boolean CSP predicate `P : (Fin k -> Bool) -> Bool` (`k >= 1`). -/
structure CSPPredicate (k : Nat) where
  hK : 1 ≤ k
  eval : (Fin k → Bool) → Bool

/-- Random-assignment satisfaction density `rho(P) = |P^{-1}(true)| / 2^k` (the trivial ratio). -/
noncomputable def CSPPredicate.randomDensity {k : Nat} (P : CSPPredicate k) : Real :=
  open Classical in
  ((Finset.univ.filter (fun x : Fin k → Bool => P.eval x = true)).card : Real) /
    ((2 ^ k : Nat) : Real)

/-- A single `P`-constraint on `n` Boolean variables with literal signs. -/
structure GenCSPConstraint (n k : Nat) where
  vars : Fin k → Fin n
  signs : Fin k → Bool

/-- Number of satisfied `P`-constraints in stream `S` under assignment `assign`. -/
def genCSPSatCount {n k : Nat} (P : CSPPredicate k)
    (S : List (GenCSPConstraint n k)) (assign : Fin n → Bool) : Nat :=
  (S.filter (fun c => P.eval (fun j => xor (assign (c.vars j)) (c.signs j)))).length

/-- A randomised single-pass streaming algorithm for `Max-CSP(P)` using `spaceBits` bits of memory
and `randCount` public random seeds. -/
structure SinglePassGenCSPStreamer (n k : Nat) where
  spaceBits : Nat
  randCount : Nat
  hRand : 1 ≤ randCount
  initState : Fin randCount → Fin (2 ^ spaceBits)
  update : Fin randCount → Fin (2 ^ spaceBits) → GenCSPConstraint n k → Fin (2 ^ spaceBits)
  estimate : Fin randCount → Fin (2 ^ spaceBits) → Real

/-- Composable-sketch / order-independent sketching property. -/
def SinglePassGenCSPStreamer.IsSketching {n k : Nat}
    (A : SinglePassGenCSPStreamer n k) : Prop :=
  ∀ (r : Fin A.randCount) (s : Fin (2 ^ A.spaceBits)) (c1 c2 : GenCSPConstraint n k),
    A.update r (A.update r s c1) c2 = A.update r (A.update r s c2) c1

/-- `A` achieves an `alpha`-approximation of the Max-CSP(P) *value* on a nonempty stream `S` with
probability at least `2/3`: on at least `2/3` of the seeds the estimate lies in
`[alpha * (opt / |S|), opt / |S|]`, where `opt` is the optimum number of satisfiable constraints.
Normalising by `|S|` keeps the target in `[0,1]`, so the premise is satisfiable. -/
def SinglePassGenCSPStreamer.approximatesOn {n k : Nat} (P : CSPPredicate k)
    (A : SinglePassGenCSPStreamer n k) (alpha : Real)
    (S : List (GenCSPConstraint n k)) : Prop :=
  1 ≤ S.length →
  ∀ optCount : Nat,
    (∃ assign : Fin n → Bool, genCSPSatCount P S assign = optCount) →
    (∀ assign : Fin n → Bool, genCSPSatCount P S assign ≤ optCount) →
    open Classical in
    let finalState (r : Fin A.randCount) := S.foldl (A.update r) (A.initState r)
    3 * (Finset.univ.filter (fun r : Fin A.randCount =>
      let est := A.estimate r (finalState r)
      alpha * ((optCount : Real) / (S.length : Real)) ≤ est ∧
        est ≤ (optCount : Real) / (S.length : Real))).card ≥ 2 * A.randCount

/-- `P` is sketching-resistant: for every `eps > 0`, any *sketching* algorithm that
`(rho(P) + eps)`-approximates `Max-CSP(P)` on every nonempty stream uses `Omega(sqrt n)` space
(`c * n <= spaceBits^2`, `c > 0`). -/
def IsSketchingResistant {k : Nat} (P : CSPPredicate k) : Prop :=
  ∀ eps : Real, 0 < eps →
    ∃ (c : Nat) (N0 : Nat), 0 < c ∧
      ∀ n : Nat, N0 ≤ n →
        ∀ A : SinglePassGenCSPStreamer n k,
          A.IsSketching →
          (∀ S : List (GenCSPConstraint n k), A.approximatesOn P (P.randomDensity + eps) S) →
          c * n ≤ A.spaceBits ^ 2

/-- `P` is linear-space streaming-resistant: for every `eps > 0`, any single-pass streaming
algorithm that `(rho(P) + eps)`-approximates `Max-CSP(P)` on every nonempty stream uses `Omega(n)`
space (`c * n <= spaceBits`, `c > 0`). -/
def IsLinearStreamingResistant {k : Nat} (P : CSPPredicate k) : Prop :=
  ∀ eps : Real, 0 < eps →
    ∃ (c : Nat) (N0 : Nat), 0 < c ∧
      ∀ n : Nat, N0 ≤ n →
        ∀ A : SinglePassGenCSPStreamer n k,
          (∀ S : List (GenCSPConstraint n k), A.approximatesOn P (P.randomDensity + eps) S) →
          c * n ≤ A.spaceBits

/-- **Goal** (Singer, SIGACT News, arXiv:2510.10714, Conjecture 8): every Boolean CSP predicate `P`
that is sketching-resistant (`Omega(sqrt n)` space against all beating sketches) is also
linear-space streaming-resistant (`Omega(n)` space against all beating single-pass streamers). -/
def Goal : Prop :=
  ∀ (k : Nat) (P : CSPPredicate k),
    IsSketchingResistant P → IsLinearStreamingResistant P

end Boundless.Problems.Curated.CspSketchingStreamingResistance
