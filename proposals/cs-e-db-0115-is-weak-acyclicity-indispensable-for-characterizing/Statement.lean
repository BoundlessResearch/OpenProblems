/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B127db-DB673): is the
weak-acyclicity hypothesis indispensable in the ten Cate–Fontaine–Kolaitis characterization of
union-closed sets of tuple-generating dependencies (TGDs) as LAV TGDs?

Source: Balder ten Cate, Gaëlle Fontaine and Phokion G. Kolaitis, "On the Data Complexity of
Consistent Query Answering" (ICDT 2012, pp. 22–33). Theorem 4.1 shows every set of LAV TGDs is
closed under union, and conversely every *weakly acyclic* set of TGDs closed under union is
logically equivalent to a set of LAV TGDs. The paper states: "We leave it as open problem whether
or not the weak acyclicity hypothesis is indispensable in establishing Theorem 4.1."

What `Goal` states: the *dispensable* direction — for every schema `S` and every finite set of TGDs
closed under union (over finite instances), there is a finitely equivalent set of LAV TGDs. The
negation of `Goal` is the assertion that weak acyclicity is indispensable.

Modelling choices and caveats (carried into the README):
* Instances are finite (`Finset (Fact S)`) over the domain `Nat`; "logically equivalent" is read as
  finite-instance equivalence (same finite models), matching the paper's finite database setting.
* A TGD has a non-empty body and head; `IsLAV` means the body is a single atom. Satisfaction uses
  the standard valuation semantics with body-variable agreement for the extension.
* `Goal` is only the dispensable direction (negation = indispensability); this one-sided reading is
  the stated strength choice.
-/
import Mathlib.Data.Finset.Basic

namespace Boundless.Problems.Curated.WeakAcyclicityIndispensableLAV

/-- A finite relational schema specified by the list of arities of its relation symbols. -/
abbrev Schema := List Nat

/-- A ground fact over schema `S` on domain `Nat`: a relation symbol and a tuple of matching arity. -/
structure Fact (S : Schema) where
  rel : Fin S.length
  tuple : List Nat
  arity_eq : tuple.length = S[rel]
deriving DecidableEq

/-- A finite relational instance over schema `S` is a finite set of ground facts. -/
abbrev Instance (S : Schema) := Finset (Fact S)

/-- A relational atom over schema `S` with variables indexed by `Nat`. -/
structure Atom (S : Schema) where
  rel : Fin S.length
  vars : List Nat
  arity_eq : vars.length = S[rel]
deriving DecidableEq

/-- Instantiate an atom under a variable valuation `v : Nat → Nat`. -/
def Atom.eval {S : Schema} (a : Atom S) (v : Nat → Nat) : Fact S where
  rel := a.rel
  tuple := a.vars.map v
  arity_eq := by
    rw [List.length_map]
    exact a.arity_eq

/-- A tuple-generating dependency (TGD) with non-empty premise `body` and non-empty conclusion `head`. -/
structure TGD (S : Schema) where
  body : List (Atom S)
  head : List (Atom S)
  body_nonempty : body ≠ []
  head_nonempty : head ≠ []

/-- All variables occurring in a list of atoms. -/
def atomsVars {S : Schema} (atoms : List (Atom S)) : List Nat :=
  atoms.flatMap (fun a => a.vars)

/-- A TGD is local-as-view (LAV) if its left-hand side consists of a single atomic formula. -/
def IsLAV {S : Schema} (t : TGD S) : Prop :=
  t.body.length = 1

/-- Satisfaction of a single TGD by a finite instance `I`: every valuation mapping all body
atoms into `I` extends (agreeing on all body variables) to a valuation mapping all head atoms
into `I`. -/
def SatisfiesTGD {S : Schema} (I : Instance S) (t : TGD S) : Prop :=
  ∀ alpha : Nat → Nat,
    (∀ a ∈ t.body, a.eval alpha ∈ I) →
    ∃ beta : Nat → Nat,
      (∀ x ∈ atomsVars t.body, beta x = alpha x) ∧
      (∀ b ∈ t.head, b.eval beta ∈ I)

/-- Satisfaction of a finite set (list) of TGDs by a finite instance `I`. -/
def Satisfies {S : Schema} (I : Instance S) (deps : List (TGD S)) : Prop :=
  ∀ t ∈ deps, SatisfiesTGD I t

/-- A finite set of TGDs is closed under union on finite instances if whenever `I₁` and `I₂`
both satisfy `deps`, their union `I₁ ∪ I₂` also satisfies `deps`. -/
def ClosedUnderUnion {S : Schema} (deps : List (TGD S)) : Prop :=
  ∀ I₁ I₂ : Instance S, Satisfies I₁ deps → Satisfies I₂ deps → Satisfies (I₁ ∪ I₂) deps

/-- Two finite sets of TGDs are logically equivalent on finite instances if they have the same
finite models. -/
def FinitelyEquivalent {S : Schema} (deps₁ deps₂ : List (TGD S)) : Prop :=
  ∀ I : Instance S, Satisfies I deps₁ ↔ Satisfies I deps₂

/-- Does Theorem 4.1 of ten Cate–Fontaine–Kolaitis hold without weak acyclicity — i.e. is every
union-closed finite set of TGDs finitely equivalent to a set of LAV TGDs? (Its negation asserts
weak acyclicity is indispensable.) -/
def Goal : Prop :=
  ∀ (S : Schema) (deps : List (TGD S)),
    ClosedUnderUnion deps →
    ∃ lavDeps : List (TGD S),
      (∀ t ∈ lavDeps, IsLAV t) ∧ FinitelyEquivalent deps lavDeps

end Boundless.Problems.Curated.WeakAcyclicityIndispensableLAV
