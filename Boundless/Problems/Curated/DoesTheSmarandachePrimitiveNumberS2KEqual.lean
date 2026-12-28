/-
Boundless Curated CS-F-CPLX-0370: does the Smarandache primitive number `S₂(k)` equal the maximum
number of full clauses `FCH(k)` in an unsatisfiable hitting clause-set of deficiency `k`?

Question: Kullmann and Zhao ("Parameters for minimal unsatisfiability: Smarandache primitive
numbers and full clauses", arXiv:1505.02318) prove the lower bound `S₂(k) ≤ FCH(k)` and conjecture
equality: "We conjecture that for all k holds S_2(k) = FCH(k)." Here `S₂(k)` is the smallest `n`
with `2^k ∣ n!`, and `FCH(k)` is the maximum number of full clauses over unsatisfiable hitting
clause-sets of deficiency `k`. The equality, which would connect extremal (un)satisfiability to
elementary number theory, is open.

What `Goal` states: for every deficiency `k ≥ 1` and every `n`, if `n = S₂(k)` (`IsSmarandacheS2`)
then `n = FCH(k)` (`IsFCH`); i.e. `S₂(k) = FCH(k)`.

Terminology / formalisation choices:
* A *full clause* is a clause that contains all `numVars` variables of the clause-set
  (`C.lits.length = numVars`); `fullClauseCount` counts them.
* The *deficiency* of a clause-set `F` is `δ(F) = |F| − n(F)` (number of clauses minus number of
  variables); `UHITClauseSet k` pins `|F| = numVars + k`, i.e. `δ(F) = k`.
* `UHITClauseSet` encodes an unsatisfiable hitting clause-set: pairwise distinct clauses clash on
  some variable (hitting), the set is unsatisfiable, and every variable occurs in some clause.
* `S₂(k)` is modelled via the 2-adic valuation `ord2Fact n = v₂(n!) = Σ_{i=1}^{n} v₂(i)`:
  `IsSmarandacheS2 k n` says `n` is least with `k ≤ v₂(n!)`.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.SmarandacheFullClauses

/-- The 2-adic valuation `v₂(n)` (largest `e` with `2^e ∣ n`), with explicit fuel. -/
def ord2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + ord2Aux fuel (n / 2) else 0

def ord2 (n : Nat) : Nat := ord2Aux n n

/-- The 2-adic valuation of `n!`: `Σ_{i=1}^{n} v₂(i)`. -/
def ord2Fact (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + ord2 (i + 1)) 0

/-- Smarandache primitive number `S₂(k)`: the smallest `n` with `2^k ∣ n!`, i.e. `k ≤ v₂(n!)`. -/
def IsSmarandacheS2 (k n : Nat) : Prop :=
  k ≤ ord2Fact n ∧ ∀ m : Nat, m < n → ord2Fact m < k

/-- A propositional literal over `numVars` variables: `(var, polarity)`. -/
abbrev Literal (numVars : Nat) := Fin numVars × Bool

/-- A propositional clause: a list of literals with no repeated variable. -/
structure Clause (numVars : Nat) where
  lits : List (Literal numVars)
  no_dup_vars : (lits.map Prod.fst).Nodup

/-- Two clauses *clash* if some variable appears positively in one and negatively in the other. -/
def ClausesClash {numVars : Nat} (C D : Clause numVars) : Prop :=
  ∃ v : Fin numVars,
    ((v, true) ∈ C.lits ∧ (v, false) ∈ D.lits) ∨
    ((v, false) ∈ C.lits ∧ (v, true) ∈ D.lits)

/-- A truth assignment satisfies a clause if it satisfies at least one of its literals. -/
def SatisfiesClause {numVars : Nat} (a : Fin numVars → Bool) (C : Clause numVars) : Prop :=
  ∃ lit ∈ C.lits, a lit.1 = lit.2

/-- An *unsatisfiable hitting clause-set* (`UHIT`) of deficiency `δ(F) = |F| − n(F) = k`:
(1) `F` is unsatisfiable; (2) distinct clauses pairwise clash; (3) every variable occurs in some
clause; (4) `|F| = numVars + k`. -/
structure UHITClauseSet (k : Nat) where
  numVars : Nat
  clauses : List (Clause numVars)
  nodup_clauses : clauses.Nodup
  deficiency_eq : clauses.length = numVars + k
  unsat : ∀ a : Fin numVars → Bool, ∃ C ∈ clauses, ¬ SatisfiesClause a C
  hitting : ∀ C ∈ clauses, ∀ D ∈ clauses, C ≠ D → ClausesClash C D
  all_vars_used : ∀ v : Fin numVars, ∃ C ∈ clauses, ∃ b : Bool, (v, b) ∈ C.lits

/-- Number of *full clauses* in `F` (clauses containing all `numVars` variables). -/
def fullClauseCount {k : Nat} (F : UHITClauseSet k) : Nat :=
  (F.clauses.filter (fun C => decide (C.lits.length = F.numVars))).length

/-- `FCH(k) = m`: the maximum full-clause count over all `F ∈ UHIT` of deficiency `k` equals `m`. -/
def IsFCH (k m : Nat) : Prop :=
  (∃ F : UHITClauseSet k, fullClauseCount F = m) ∧
  (∀ F : UHITClauseSet k, fullClauseCount F ≤ m)

/-- Kullmann–Zhao (arXiv:1505.02318), conjecture: for every deficiency `k ≥ 1`, the Smarandache
primitive number `S₂(k)` equals the maximum number of full clauses `FCH(k)` in an unsatisfiable
hitting clause-set of deficiency `k`. Only `S₂(k) ≤ FCH(k)` is proved; equality is open. -/
def Goal : Prop :=
  ∀ k : Nat, k ≥ 1 → ∀ n : Nat, IsSmarandacheS2 k n → IsFCH k n

end Boundless.Problems.Curated.SmarandacheFullClauses
