/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-TC805): in constant-cost
communication complexity, is `BPP₀ = P₀^RP`?

Question: `BPP₀` is the class of families of two-party problems `F_n : {0,1}^n × {0,1}^n → {0,1}`
with bounded-error public-coin randomised communication cost `O(1)`. `P^RP` protocols are
deterministic protocols that may query, at a node `v`, a problem `P_v(a_v(x), b_v(y))`, paying its
one-sided-error cost `R¹(P_v)`; `P₀^RP` is the constant-cost class. Hatami and Hatami (Structure in
Communication Complexity and Constant-Cost Complexity Classes, arXiv:2401.14623v2, July 2026,
Sec. 5.2) note that `P₀^RP ⊆ BPP₀` is immediate and ask, as Question 10: "Is it true that
BPP₀ = P₀^RP?"

What `Goal` states: for every family `F`, `F` has public-coin two-sided-error (≤ 1/3) cost bounded by
a constant uniformly in `n` iff it has, uniformly in `n`, a constant-cost deterministic protocol
with `RP` oracle nodes.

Formalisation choices:
* A public-coin protocol is a uniform distribution over finitely many deterministic protocol trees;
  error at most `1/3` is written without division. Finite uniform mixtures suffice for constant
  cost (rational weights by LP rationality on finite matrices).
* An oracle node carries a Boolean matrix `P`, maps `a`, `b` from Alice's and Bob's inputs to its
  rows and columns, and a declared cost `c`; validity requires `R¹(P) ≤ c` (one-sided error: never
  wrong on `0`-entries, error at most `1/3` on `1`-entries). The cost of a protocol is the maximum
  over root-to-leaf paths of communicated bits plus declared oracle costs.
* Class equality is quantified over all families `F` (functions of `n`).
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.ConstantCostBppEqualsPRp

/-- A deterministic two-party communication protocol tree for Alice (`X`) and Bob (`Y`). -/
inductive DetProtocol (X Y : Type) where
  | leaf (out : Bool)
  | alice (send : X → Bool) (left right : DetProtocol X Y)
  | bob (send : Y → Bool) (left right : DetProtocol X Y)

/-- Output of a deterministic communication protocol on inputs `(x, y)`. -/
def DetProtocol.eval {X Y : Type} : DetProtocol X Y → X → Y → Bool
  | .leaf out, _, _ => out
  | .alice send l r, x, y => if send x then r.eval x y else l.eval x y
  | .bob send l r, x, y => if send y then r.eval x y else l.eval x y

/-- Worst-case number of bits communicated by a deterministic protocol. -/
def DetProtocol.cost {X Y : Type} : DetProtocol X Y → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.cost r.cost
  | .bob _ l r => 1 + max l.cost r.cost

/-- A public-coin randomized communication protocol represented as a uniform distribution over
    `numSamples + 1` deterministic protocols (guarded non-empty; by LP rationality over finite
    matrices, rational-weight distributions are equivalent to uniform multisets). -/
structure PubCoinProtocol (X Y : Type) where
  numSamples : Nat
  protos : Fin (numSamples + 1) → DetProtocol X Y

/-- Worst-case communication cost of a public-coin protocol across all random seeds. -/
def PubCoinProtocol.cost {X Y : Type} (pi : PubCoinProtocol X Y) : Nat :=
  (List.finRange (pi.numSamples + 1)).foldl (fun acc r => max acc (pi.protos r).cost) 0

/-- Number of random seeds on which `pi` disagrees with `target` on input `(x, y)`. -/
def errCount {X Y : Type} (pi : PubCoinProtocol X Y) (x : X) (y : Y) (target : Bool) : Nat :=
  ((List.finRange (pi.numSamples + 1)).filter
    (fun r => (pi.protos r).eval x y != target)).length

/-- The Boolean matrix `F` has public-coin two-sided error ($\le 1/3$) communication
    complexity $\mathsf{R}(F) \le c$. -/
def HasTwoSidedCost {m k : Nat} (F : Fin m → Fin k → Bool) (c : Nat) : Prop :=
  ∃ pi : PubCoinProtocol (Fin m) (Fin k),
    pi.cost ≤ c ∧
    ∀ x y, 3 * errCount pi x y (F x y) ≤ pi.numSamples + 1

/-- The Boolean matrix `F` has public-coin one-sided error ($\le 1/3$ on $1$-inputs, $0$ on
    $0$-inputs) communication complexity $\mathsf{R}^1(F) \le c$. -/
def HasOneSidedCost {m k : Nat} (F : Fin m → Fin k → Bool) (c : Nat) : Prop :=
  ∃ pi : PubCoinProtocol (Fin m) (Fin k),
    pi.cost ≤ c ∧
    ∀ x y,
      (F x y = false → errCount pi x y false = 0) ∧
      (F x y = true → 3 * errCount pi x y true ≤ pi.numSamples + 1)

/-- A deterministic oracle communication protocol with access to $\mathsf{RP}$ oracles
    $(P_v, a_v, b_v)$, where each oracle query is charged an upper bound $c \ge \mathsf{R}^1(P_v)$
    (Hatami–Hatami, Sections 4 and 5.2). -/
inductive OracleRPProtocol (X Y : Type) where
  | leaf (out : Bool)
  | alice (send : X → Bool) (left right : OracleRPProtocol X Y)
  | bob (send : Y → Bool) (left right : OracleRPProtocol X Y)
  | oracle
      (m k : Nat)
      (P : Fin (m + 1) → Fin (k + 1) → Bool)
      (a : X → Fin (m + 1))
      (b : Y → Fin (k + 1))
      (c : Nat)
      (left right : OracleRPProtocol X Y)

/-- Evaluation of an oracle communication protocol on inputs `(x, y)`. -/
def OracleRPProtocol.eval {X Y : Type} : OracleRPProtocol X Y → X → Y → Bool
  | .leaf out, _, _ => out
  | .alice send l r, x, y => if send x then r.eval x y else l.eval x y
  | .bob send l r, x, y => if send y then r.eval x y else l.eval x y
  | .oracle _ _ P a b _ l r, x, y => if P (a x) (b y) then r.eval x y else l.eval x y

/-- Worst-case $\mathsf{D}^{\mathsf{RP}}$-cost of an oracle protocol: sum of communicated bits
    plus declared oracle costs along the heaviest root-to-leaf path. -/
def OracleRPProtocol.cost {X Y : Type} : OracleRPProtocol X Y → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.cost r.cost
  | .bob _ l r => 1 + max l.cost r.cost
  | .oracle _ _ _ _ _ c l r => c + max l.cost r.cost

/-- Validity of an `OracleRPProtocol`: every oracle node `(P, c)` genuinely satisfies
    $\mathsf{R}^1(P) \le c$. -/
def OracleRPProtocol.valid {X Y : Type} : OracleRPProtocol X Y → Prop
  | .leaf _ => True
  | .alice _ l r => l.valid ∧ r.valid
  | .bob _ l r => l.valid ∧ r.valid
  | .oracle _ _ P _ _ c l r => HasOneSidedCost P c ∧ l.valid ∧ r.valid

/-- A family of $n$-bit two-party Boolean communication problems $F_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$. -/
abbrev CommFamily := (n : Nat) → Fin (2 ^ n) → Fin (2 ^ n) → Bool

/-- Constant-cost bounded-error randomized communication class $\mathsf{BPP}_0$:
    $\mathsf{R}(F_n) = O(1)$ uniformly in $n$. -/
def InBPP0 (F : CommFamily) : Prop :=
  ∃ C : Nat, ∀ n : Nat, HasTwoSidedCost (F n) C

/-- Constant-cost deterministic communication class with $\mathsf{RP}$ oracles $\mathsf{P}_0^{\mathsf{RP}}$:
    $\mathsf{D}^{\mathsf{RP}}(F_n) = O(1)$ uniformly in $n$. -/
def InP0RP (F : CommFamily) : Prop :=
  ∃ C : Nat, ∀ n : Nat,
    ∃ pi : OracleRPProtocol (Fin (2 ^ n)) (Fin (2 ^ n)),
      pi.valid ∧ pi.cost ≤ C ∧ ∀ x y, pi.eval x y = F n x y

/-- Hatami–Hatami Question 10: `BPP₀ = P₀^RP`. -/
def Goal : Prop :=
  ∀ F : CommFamily, InBPP0 F ↔ InP0RP F

end Boundless.Problems.Curated.ConstantCostBppEqualsPRp
