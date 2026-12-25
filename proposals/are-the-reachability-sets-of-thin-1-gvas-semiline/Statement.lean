/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B168db-SE796): are the
reachability SETS of thin one-dimensional grammar vector addition systems (thin 1-GVAS) semilinear,
with a computable semilinear representation? (Bizière and Czerwiński, Conjecture 29.)

Source: Clotilde Bizière and Wojciech Czerwiński, "Reachability in One-Dimensional Pushdown Vector
Addition Systems is Decidable", arXiv:2411.02386v1 (4 Nov 2024). They prove reachability for 1-PVAS /
1-GVAS decidable by reducing to thin 1-GVAS and pose (Conjecture 29, "We formulate the following
conjecture about reachability sets in thin 1-GVAS"): "The reachability sets for thin 1-GVAS are
semilinear and the semilinear representation is computable." The paper adds "Therefore, an
interesting research direction is to prove or disprove Conjecture 29."

A 1-GVAS is a context-free grammar in normal form whose nonterminals carry an integer-valued counter:
rules are terminal updates `X -> z` (`z : Z`), unary rules `X -> z1 Y z2`, and binary (branching)
rules `X -> Y Z`; a derivation from `X` starting with counter value `a` reaches value `b`, written
`a ->_X b`, if there is a derivation tree whose counter stays non-negative throughout and ends at `b`.
For fixed `X` and source `a`, the reachability SET is `R_X(a) = { b in N | a ->_X b } ⊆ N`.

Defect of the earlier formalisation (corrected here): it asserted that the binary reachability
RELATION `{ (a, b) | a ->_X b } ⊆ N x N` is semilinear. That is the WRONG object and is KNOWN FALSE:
the paper states "It was shown in [LPS14] that already thin 1-GVAS do not have a semilinear
reachability relation" (Leroux, Praveen, Sutre). Conjecture 29 is instead about the reachability
SETS `R_X(a) ⊆ N`, obtained by FIXING the source value `a` -- a genuinely open claim. This record
states the set version (sliced by the source `a`), together with the computability clause.

What `Goal` states (the "yes" side of Conjecture 29), as a conjunction:
* Semilinearity: for every thin 1-GVAS `G`, nonterminal `X` and source `a : N`, the reachability set
  `{ b | a ->_X b } ⊆ N` is semilinear (a finite union of linear sets `{ base + sum c_i * p_i }`).
* Computable representation: there is a `Computable` function mapping an encoding of `(G, X, a)` to a
  semilinear representation (a finite list of `(base, periods)` pieces over `N`) that denotes the
  reachability set for every thin query.

Formalisation choices:
* `GVASReach` is the inductive derivation-tree reachability over `N`; non-negativity is enforced by
  the `N`-valued intermediate values (`(b : Int) = (a : Int) + delta`, etc.).
* "Thin" (Atig-Ganty 2011; Bizière-Czerwiński 2024): no branching rule `X -> Y Z` has both `Y` and
  `Z` in the same `GVASDep`-strongly-connected component as `X` (via `Relation.ReflTransGen`).
* Semilinear sets are 1-dimensional (`⊆ N`), matching `R_X(a) ⊆ N`; linear = `base + N-span of a
  finite list of periods`.
* Computability uses Mathlib's `Computable` on `List N -> SemilinRep1` with a concrete self-delimiting
  encoding `encodeQuery` of `(G, X, a)`; this captures "the semilinear representation is computable".
-/
import Mathlib.Computability.Partrec
import Mathlib.Logic.Relation
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.Thin1GVASSemilinearReachabilitySets

/-- A grammar rule of a one-dimensional grammar vector addition system (1-GVAS) over `k ≥ 1`
    nonterminals `Fin k`: a terminal update `X → z`, a unary rule `X → z₁ Y z₂`, or a binary
    (branching) rule `X → Y Z`. -/
inductive GVASRule (k : Nat) where
  | term (lhs : Fin k) (delta : Int)
  | unary (lhs : Fin k) (pre : Int) (rhs : Fin k) (post : Int)
  | branch (lhs : Fin k) (r1 r2 : Fin k)

/-- A one-dimensional grammar vector addition system (1-GVAS). -/
structure OneGVAS where
  numNonterm : Nat
  numNontermPos : numNonterm ≥ 1
  rules : List (GVASRule numNonterm)

/-- Non-negative counter reachability `a ⟶_X b`: the counter stays in `ℕ` throughout the derivation
    tree rooted at nonterminal `X`. -/
inductive GVASReach (G : OneGVAS) : Fin G.numNonterm → Nat → Nat → Prop where
  | term {X : Fin G.numNonterm} {delta : Int} {a b : Nat} :
      GVASRule.term X delta ∈ G.rules →
      (b : Int) = (a : Int) + delta →
      GVASReach G X a b
  | unary {X Y : Fin G.numNonterm} {pre post : Int} {a a₁ b₁ b : Nat} :
      GVASRule.unary X pre Y post ∈ G.rules →
      (a₁ : Int) = (a : Int) + pre →
      GVASReach G Y a₁ b₁ →
      (b : Int) = (b₁ : Int) + post →
      GVASReach G X a b
  | branch {X Y Z : Fin G.numNonterm} {a mid b : Nat} :
      GVASRule.branch X Y Z ∈ G.rules →
      GVASReach G Y a mid →
      GVASReach G Z mid b →
      GVASReach G X a b

/-- Dependency relation between nonterminals of `G`. -/
def GVASDep (G : OneGVAS) (X Y : Fin G.numNonterm) : Prop :=
  (∃ pre post, GVASRule.unary X pre Y post ∈ G.rules) ∨
  (∃ Z, GVASRule.branch X Y Z ∈ G.rules ∨ GVASRule.branch X Z Y ∈ G.rules)

/-- `G` is thin: no branching rule `X → Y Z` has both `Y` and `Z` in the same strongly connected
    component (under `GVASDep`) as `X`. -/
def IsThin1GVAS (G : OneGVAS) : Prop :=
  ∀ X Y Z : Fin G.numNonterm,
    GVASRule.branch X Y Z ∈ G.rules →
    ¬ (Relation.ReflTransGen (GVASDep G) Y X ∧ Relation.ReflTransGen (GVASDep G) Z X)

/-- A representation of a semilinear subset of `ℕ`: a finite list of linear pieces, each a `base`
    together with a finite list of `periods`. -/
abbrev SemilinRep1 := List (Nat × List Nat)

/-- `x` lies in the linear set `{ base + ∑ cᵢ · pᵢ | cᵢ ∈ ℕ }`. -/
def DenoteLinear (base : Nat) (periods : List Nat) (x : Nat) : Prop :=
  ∃ coeffs : Fin periods.length → Nat,
    x = base + (List.finRange periods.length).foldl
      (fun acc i => acc + coeffs i * periods.get i) 0

/-- `x` lies in the semilinear set denoted by `rep` (the union of its linear pieces). -/
def DenoteSemilin (rep : SemilinRep1) (x : Nat) : Prop :=
  ∃ p ∈ rep, DenoteLinear p.1 p.2 x

/-- A subset `S ⊆ ℕ` is semilinear if some `SemilinRep1` denotes it. -/
def IsSemilinearSet1 (S : Nat → Prop) : Prop :=
  ∃ rep : SemilinRep1, ∀ x, S x ↔ DenoteSemilin rep x

/-- Injective non-negative encoding of an integer (`z ↦ 2z` for `z ≥ 0`, `z ↦ -2z-1` for `z < 0`). -/
def encInt (z : Int) : Nat := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat + 1

/-- Self-delimiting encoding of a rule (first word is the rule tag, fixing the block length). -/
def encodeRule {k : Nat} : GVASRule k → List Nat
  | .term X d => [0, X.val, encInt d]
  | .unary X pre Y post => [1, X.val, encInt pre, Y.val, encInt post]
  | .branch X Y Z => [2, X.val, Y.val, Z.val]

/-- Encoding of a query `(G, X, a)` into `List ℕ`: source `a`, nonterminal `X`, the number of
    nonterminals, the number of rules, then the rules. -/
def encodeQuery (G : OneGVAS) (X : Fin G.numNonterm) (a : Nat) : List Nat :=
  a :: X.val :: G.numNonterm :: G.rules.length :: G.rules.flatMap encodeRule

/--
**SE796 (Frontier 2024 — Bizière & Czerwiński, Nov 2024, `arXiv:2411.02386v1`, Conjecture 29)**:
For every thin 1-GVAS `G`, every nonterminal `X` and every source `a`, the reachability SET
`{ b | a ⟶_X b } ⊆ ℕ` is semilinear, and a semilinear representation of it is computable uniformly
from `(G, X, a)`.
-/
def Goal : Prop :=
  (∀ (G : OneGVAS) (X : Fin G.numNonterm) (a : Nat),
      IsThin1GVAS G → IsSemilinearSet1 (fun b => GVASReach G X a b)) ∧
  (∃ f : List Nat → SemilinRep1, Computable f ∧
      ∀ (G : OneGVAS) (X : Fin G.numNonterm) (a : Nat), IsThin1GVAS G →
        ∀ b : Nat, DenoteSemilin (f (encodeQuery G X a)) b ↔ GVASReach G X a b)

end Boundless.Problems.Curated.Thin1GVASSemilinearReachabilitySets
