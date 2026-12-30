/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B147db-DB733): the FUS/FES
conjecture. Is every BDD (FUS) theory of existential rules that is Core-Terminating (FES) also
uniformly BDD?

Source: Piotr Ostropolski-Nalewaja, Jerzy Marcinkowski, David Carral and Sebastian Rudolph, "A
Journey to the Frontiers of Query Rewritability", PODS 2022, arXiv:2012.11269v3, §6: "Conjecture 2
(The FUS/FES Conjecture). Each BDD theory which is Core-Terminating is also UBDD." An earlier
claimed proof was incorrect. The paper proves the conjecture for local theories (hence for all
binary signatures). It notes that the conjecture fails for infinite theories over infinite
schemas (Example 24).

What `Goal` states: for every finite schema and every finite set `T` of single-head existential
rules, if `T` is BDD (Definition 10) and Core-Terminating (Definition 15), then `T` is UBDD
(Definition 22). All three notions are stated with the source's predicate
`Enough(n, φ(ȳ), D, T)`: for every tuple `ā` of elements of `dom(D)`,
`Ch(T, D) ⊨ φ(ā) ⟺ Ch_n(T, D) ⊨ φ(ā)`, where `φ(ȳ)` ranges over conjunctive queries WITH answer
variables `ȳ`.

Modelling choices:
* This re-formalization repairs the supplied statement. That statement used only Boolean CQs
  without constants, which cannot tell constants apart, so its BDD and UBDD were different
  properties. Here queries have answer variables, and answers range over `dom(D)` as in the
  source. CQs with constants reduce to this form, since the rules have no constants: a constant
  outside `dom(D)` makes both sides false, and a constant in `dom(D)` can be made an answer
  variable.
* Rules `β(x̄, ȳ) → ∃w̄ α(ȳ, w̄)` have a nonempty body containing every universal variable and a
  single head atom (the source's convention). Instances are finite sets of facts over constants
  (natural numbers).
* Chase: the semi-oblivious Skolem chase of Definition 5. `Ch₀ = D`; `Ch_{i+1}` adds the head of
  every rule under every match of its body in `Ch_i`, with each existential variable replaced by
  a Skolem term on the frontier values. Skolem symbols are indexed by (rule, existential
  variable). The source instead indexes them by the head's isomorphism type and position, which
  merges symbols across rules with the same head shape. The two chases are homomorphically
  equivalent stage by stage, by maps that are the identity on `dom(D)`, so `Enough` is the same
  for both.
* Because chase stages are monotone, `Ch ⊨ φ(ā)` (a match in the union of the stages) is written
  as "some stage has a match".
* Core-Terminating is Definition 15 (`∀D ∃n ∀φ Enough(n, φ, D, T)`). The source shows it is
  equivalent to Definition 16, a `dom(D)`-preserving homomorphism `Ch → Ch_n`.
* Related site entries: CS-E-DB-0018 (the BDD/FC conjecture), CS-E-DB-0118 (Conjecture 44 on
  chase E-graphs).
-/

namespace Boundless.Problems.Curated.FusFesConjecture

/-- A finite relational schema. -/
structure Schema where
  rels : Nat
  arity : Fin rels → Nat

/-- Chase terms: constants and Skolem terms `f_{rule,var}(args)`. -/
inductive Term where
  | const (c : Nat)
  | skolem (rule var : Nat) (args : List Term)

variable {S : Schema}

/-- A ground atom. -/
structure Atom (S : Schema) where
  rel : Fin S.rels
  args : Fin (S.arity rel) → Term

/-- An atom over variables of type `V`. -/
structure VAtom (S : Schema) (V : Type) where
  rel : Fin S.rels
  vars : Fin (S.arity rel) → V

/-- Instantiate an atom by an assignment. -/
def VAtom.inst {V : Type} (σ : V → Term) (a : VAtom S V) : Atom S :=
  ⟨a.rel, fun j => σ (a.vars j)⟩

/-- A finite instance: finitely many facts over constants. -/
structure Instance (S : Schema) where
  facts : List (Atom S)
  ground : ∀ f ∈ facts, ∀ j, ∃ c : Nat, f.args j = .const c

/-- The constant `c` belongs to the active domain of `D`. -/
def Instance.dom (D : Instance S) (c : Nat) : Prop :=
  ∃ f ∈ D.facts, ∃ j, f.args j = .const c

/-- A single-head existential rule with universal variables `Fin u` (all occurring in the
    nonempty body) and existential variables `Fin e`. -/
structure Rule (S : Schema) where
  u : Nat
  e : Nat
  body : List (VAtom S (Fin u))
  head : VAtom S (Fin u ⊕ Fin e)
  body_ne : body ≠ []
  covers : ∀ v : Fin u, ∃ b ∈ body, ∃ j, b.vars j = v

/-- Frontier: the universal variables occurring in the head, in increasing order. -/
def Rule.frontier (ρ : Rule S) : List (Fin ρ.u) :=
  (List.finRange ρ.u).filter fun v =>
    (List.finRange (S.arity ρ.head.rel)).any fun j => decide (ρ.head.vars j = Sum.inl v)

/-- Head assignment of rule number `i` under a body match `σ`: existential variable `w` becomes
    the Skolem term `f_{i,w}(σ(frontier))`. -/
def headVal (i : Nat) (ρ : Rule S) (σ : Fin ρ.u → Term) : Fin ρ.u ⊕ Fin ρ.e → Term
  | .inl v => σ v
  | .inr w => .skolem i w.val (ρ.frontier.map σ)

/-- `Stage T D n a`: the atom `a` belongs to `Ch_n(T, D)`. -/
inductive Stage (T : List (Rule S)) (D : Instance S) : Nat → Atom S → Prop where
  | base {a : Atom S} : a ∈ D.facts → Stage T D 0 a
  | keep {n : Nat} {a : Atom S} : Stage T D n a → Stage T D (n + 1) a
  | fire {n : Nat} (i : Fin T.length) (σ : Fin (T.get i).u → Term)
      (h : ∀ b ∈ (T.get i).body, Stage T D n (b.inst σ)) :
      Stage T D (n + 1) ((T.get i).head.inst (headVal i.val (T.get i) σ))

/-- A conjunctive query `∃z̄ β(ȳ, z̄)` with answer variables `Fin ans` and quantified variables
    `Fin ex`; the body is a nonempty conjunction of atoms. -/
structure CQ (S : Schema) where
  ans : Nat
  ex : Nat
  atoms : List (VAtom S (Fin ans ⊕ Fin ex))
  atoms_ne : atoms ≠ []

/-- `Ch_n(T, D) ⊨ φ(ā)`. -/
def HoldsAt (T : List (Rule S)) (D : Instance S) (n : Nat) (φ : CQ S) (ā : Fin φ.ans → Nat) :
    Prop :=
  ∃ z : Fin φ.ex → Term, ∀ a ∈ φ.atoms,
    Stage T D n (a.inst (Sum.elim (fun i => Term.const (ā i)) z))

/-- `Ch(T, D) ⊨ φ(ā)`: some stage has a match (stages are monotone). -/
def Holds (T : List (Rule S)) (D : Instance S) (φ : CQ S) (ā : Fin φ.ans → Nat) : Prop :=
  ∃ n, HoldsAt T D n φ ā

/-- `Enough(n, φ(ȳ), D, T)`: `n` chase steps decide `φ` for every answer tuple from `dom(D)`. -/
def Enough (n : Nat) (φ : CQ S) (D : Instance S) (T : List (Rule S)) : Prop :=
  ∀ ā : Fin φ.ans → Nat, (∀ i, D.dom (ā i)) → (Holds T D φ ā ↔ HoldsAt T D n φ ā)

/-- Definition 10: bounded derivation depth (FUS). -/
def BDD (T : List (Rule S)) : Prop :=
  ∀ φ : CQ S, ∃ n, ∀ D : Instance S, Enough n φ D T

/-- Definition 15: Core-Terminating (FES). -/
def CoreTerminating (T : List (Rule S)) : Prop :=
  ∀ D : Instance S, ∃ n, ∀ φ : CQ S, Enough n φ D T

/-- Definition 22: uniformly BDD. -/
def UBDD (T : List (Rule S)) : Prop :=
  ∃ c, ∀ (D : Instance S) (φ : CQ S), Enough c φ D T

/-- Conjecture 2 (the FUS/FES conjecture), for finite theories over finite schemas. -/
def Goal : Prop :=
  ∀ (S : Schema) (T : List (Rule S)), BDD T → CoreTerminating T → UBDD T

end Boundless.Problems.Curated.FusFesConjecture
