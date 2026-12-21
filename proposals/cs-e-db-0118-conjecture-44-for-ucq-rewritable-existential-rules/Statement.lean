/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B131db-DB686):
Conjecture 44 of Larroque–Ostropolski-Nalewaja–Thomazo — for UCQ-rewritable existential rules,
if the E-projection of the chase cannot be coloured with finitely many colours then the chase
entails Loop_E.

Source: Lucas Larroque, Piotr Ostropolski-Nalewaja, Michaël Thomazo, "No Cliques Allowed: The Next
Step Towards BDD/FC Conjecture" (arXiv:2603.09558, PODS 2025), §7, Conjecture 44, verbatim: "For
every signature S, every UCQ-rewritable rule set R over S, and every instance I, we have:
Ch(I,R)|E cannot be colored with a finite number of colors ⇒ Ch(I,R) |= LoopE." Open as of 2026.

What `Goal` states: for every signature `S`, every UCQ-rewritable rule set `R`, and every finite
instance `I`, if `Ch(I,R)|_E` has no finite proper colouring then the chase contains a self-loop
`E(x,x)`.

Modelling choices:
* The chase is the OBLIVIOUS chase `chaseStep`/`InChase`: fresh nulls are DETERMINISTIC, indexed by
  `(step, ruleIdx, body-assignment on frontier variables, existential variable)`, so distinct
  triggers produce distinct nulls without any choice principle.
* `UCQRewritable` is Definition 2 of the paper (for every CQ there is an equivalent UCQ on all
  finite instances and active-domain tuples). `FinitelyColorableChase` requires `0 < k`.

Caveat: this is a singled-out *sub-conjecture* of the general BDD/FC conjecture of the SAME paper,
which is on the site as CS-E-DB-0018 (bounded derivation depth ⇒ finite controllability). Distinct
but closely related; see CS-E-DB-0018.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.ChaseFiniteColorabilityLoopE

/-- A finite relational signature with a designated binary edge predicate `E`. -/
structure RelSignature where
  numPreds : Nat
  arity : Fin numPreds → Nat
  edgePred : Fin numPreds
  edgePred_arity : arity edgePred = 2

/-- A relational atom over signature `S` with terms in `α`. -/
structure Atom (S : RelSignature) (α : Type) where
  pred : Fin S.numPreds
  args : Fin (S.arity pred) → α

/-- Map a substitution over an atom. -/
def mapAtom {S : RelSignature} {α β : Type} (f : α → β) (a : Atom S α) : Atom S β :=
  { pred := a.pred, args := fun i => f (a.args i) }

/-- A finite database instance over signature `S` with `Nat` domain elements. -/
abbrev FinInstance (S : RelSignature) := List (Atom S Nat)

/-- An existential rule `∀ x, y. body(x, y) → ∃ z. head(y, z)` with nonempty body and head. -/
structure ExistentialRule (S : RelSignature) where
  body : List (Atom S Nat)
  head : List (Atom S Nat)
  body_nonempty : body ≠ []
  head_nonempty : head ≠ []

/-- Collect all variables occurring in a list of atoms (in deterministic order, deduplicated). -/
def atomsVars {S : RelSignature} (atoms : List (Atom S Nat)) : List Nat :=
  let raw := atoms.flatMap (fun a => (List.finRange (S.arity a.pred)).map a.args)
  raw.eraseDups

/-- Terms appearing in the oblivious chase: base domain constants and deterministic fresh nulls
    uniquely indexed by `(step, ruleIdx, frontier/body assignment, existential variable)`. -/
inductive ChaseTerm where
  | base (c : Nat)
  | null (step : Nat) (ruleIdx : Nat) (bodyAssign : List (Nat × ChaseTerm)) (exVar : Nat)

/-- A substitution `h : Nat → ChaseTerm` is a homomorphism from `atoms` into fact-set `F`. -/
def IsHomInto {S : RelSignature} (atoms : List (Atom S Nat))
    (F : Atom S ChaseTerm → Prop) (h : Nat → ChaseTerm) : Prop :=
  ∀ a ∈ atoms, F (mapAtom h a)

/-- Extend a body homomorphism `h` to the head of rule `ρ` at chase step `step` and index `ri`,
    assigning deterministic fresh nulls to existential variables (variables not in `ρ.body`). -/
def extendHomForRule {S : RelSignature} (step ri : Nat) (ρ : ExistentialRule S)
    (h : Nat → ChaseTerm) : Nat → ChaseTerm :=
  let bvars := atomsVars ρ.body
  let assign := bvars.map (fun v => (v, h v))
  fun v => if v ∈ bvars then h v else ChaseTerm.null step ri assign v

/-- Step `n` of the oblivious chase `Ch_n(I, R)` as a predicate on `Atom S ChaseTerm`. -/
def chaseStep (S : RelSignature) (I : FinInstance S) (R : List (ExistentialRule S)) :
    Nat → Atom S ChaseTerm → Prop
  | 0, a => ∃ a0 ∈ I, a = mapAtom ChaseTerm.base a0
  | n + 1, a =>
      chaseStep S I R n a ∨
      ∃ (ri : Fin R.length) (h : Nat → ChaseTerm),
        IsHomInto (R[ri]).body (chaseStep S I R n) h ∧
        (n = 0 ∨ ¬ IsHomInto (R[ri]).body (chaseStep S I R (n - 1)) h) ∧
        ∃ ha ∈ (R[ri]).head, a = mapAtom (extendHomForRule n ri.val (R[ri]) h) ha

/-- The full oblivious chase `Ch(I, R) = ⋃_{n ≥ 0} Ch_n(I, R)`. -/
def InChase (S : RelSignature) (I : FinInstance S) (R : List (ExistentialRule S))
    (a : Atom S ChaseTerm) : Prop :=
  ∃ n : Nat, chaseStep S I R n a

/-- A conjunctive query `q(ansVars) := ∃ z. atoms` with nonempty body and `ansVars ⊆ vars(atoms)`. -/
structure ConjQuery (S : RelSignature) where
  atoms : List (Atom S Nat)
  ansVars : List Nat
  atoms_nonempty : atoms ≠ []
  ansVars_in_body : ∀ v ∈ ansVars, v ∈ atomsVars atoms

/-- A union of conjunctive queries (UCQ) of fixed arity `k`. -/
structure UCQ (S : RelSignature) (k : Nat) where
  disjuncts : List (ConjQuery S)
  arity_eq : ∀ q ∈ disjuncts, q.ansVars.length = k

/-- Fact-set `F` satisfies CQ `q` on answer tuple `t` (`t.length = q.ansVars.length`). -/
def SatCQ {S : RelSignature} {α : Type} (F : Atom S α → Prop)
    (q : ConjQuery S) (t : List α) : Prop :=
  ∃ h : Nat → α,
    (∀ a ∈ q.atoms, F (mapAtom h a)) ∧
    q.ansVars.map h = t

/-- Finite instance `I` satisfies UCQ `Q` on answer tuple `t`. -/
def SatUCQFin {S : RelSignature} {k : Nat} (I : FinInstance S)
    (Q : UCQ S k) (t : List Nat) : Prop :=
  ∃ q ∈ Q.disjuncts, SatCQ (fun a => a ∈ I) q t

/-- Active domain membership for a finite instance `I`. -/
def InActiveDom {S : RelSignature} (I : FinInstance S) (c : Nat) : Prop :=
  c ∈ atomsVars I

/-- Definition 2 of Larroque, Ostropolski-Nalewaja, Thomazo (PODS 2025):
    A rule set `R` over `S` is UCQ-rewritable if for every CQ `q`, there exists a UCQ `Q`
    of matching arity such that for every finite instance `I` and every tuple `t` of elements
    in `adom(I)`, `Ch(I, R) ⊨ q(base ∘ t) ↔ I ⊨ Q(t)`. -/
def UCQRewritable (S : RelSignature) (R : List (ExistentialRule S)) : Prop :=
  ∀ q : ConjQuery S,
    ∃ Q : UCQ S q.ansVars.length,
      ∀ (I : FinInstance S) (t : List Nat),
        t.length = q.ansVars.length →
        (∀ c ∈ t, InActiveDom I c) →
        (SatCQ (InChase S I R) q (t.map ChaseTerm.base) ↔ SatUCQFin I Q t)

/-- Binary `E`-atom constructed from two chase terms `u, v`. -/
def edgeAtom (S : RelSignature) (u v : ChaseTerm) : Atom S ChaseTerm :=
  { pred := S.edgePred
    args := fun i => if i.val = 0 then u else v }

/-- Directed edge relation of the `E`-projection `Ch(I, R)|_E`. -/
def ChaseEdge (S : RelSignature) (I : FinInstance S) (R : List (ExistentialRule S))
    (u v : ChaseTerm) : Prop :=
  InChase S I R (edgeAtom S u v)

/-- `Ch(I, R)|_E` can be properly colored with a finite number of colors `k ≥ 1`. -/
def FinitelyColorableChase (S : RelSignature) (I : FinInstance S)
    (R : List (ExistentialRule S)) : Prop :=
  ∃ (k : Nat), 0 < k ∧
    ∃ c : ChaseTerm → Fin k,
      ∀ u v : ChaseTerm, ChaseEdge S I R u v → c u ≠ c v

/-- `Ch(I, R) ⊨ Loop_E`, i.e. `∃ x, E(x, x) ∈ Ch(I, R)`. -/
def ChaseSatisfiesLoopE (S : RelSignature) (I : FinInstance S)
    (R : List (ExistentialRule S)) : Prop :=
  ∃ x : ChaseTerm, ChaseEdge S I R x x

/-- **DB686 (Larroque, Ostropolski-Nalewaja, Thomazo — PODS 2025, arXiv:2603.09558, Conjecture 44)**:
    for every signature `S`, every UCQ-rewritable rule set `R` over `S`, and every finite
    instance `I`, if `Ch(I, R)|_E` cannot be colored with a finite number of colors, then
    `Ch(I, R) ⊨ Loop_E`. -/
def Goal : Prop :=
  ∀ (S : RelSignature) (R : List (ExistentialRule S)) (I : FinInstance S),
    UCQRewritable S R →
    ¬ FinitelyColorableChase S I R →
    ChaseSatisfiesLoopE S I R

end Boundless.Problems.Curated.ChaseFiniteColorabilityLoopE
