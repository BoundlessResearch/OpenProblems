/-!
Open Problem DB1080 (`LIPIcs.ICDT.2016.10`, Section 5, p. 10:11):
Given a distributed Datalog (`d-datalog`) access control policy `P_pol` and goal
program `P` over a schema `sigma`, does there always exist a maximum simulation
`P_app` without `hide` of `P` under `P_pol`?

Primary Source:
- Serge Abiteboul, Pierre Bourhis, and Victor Vianu,
  "A Formal Study of Collaborative Access Control in Distributed Datalog",
  19th International Conference on Database Theory (ICDT 2016),
  LIPIcs Vol. 48, Article 10, Sections 2, 3, and 5 (Definition 5, p. 10:11).
-/

namespace DriveCurated.Batch263.DB1080

-- =========================================================================
-- Distributed Datalog (`d-datalog`) Syntax, Schemas, and Semantics
-- =========================================================================

/-- Disjoint constant domains of `d-datalog`: peers `P`, extensional relation
    symbols `Ext`, intensional relation symbols `Int`, reserved `acl`, and pure data `D_p`
    (`LIPIcs.ICDT.2016.10`, Section 2). -/
inductive DVal : Type where
  | peer (id : Nat)
  | extRel (id : Nat)
  | intRel (id : Nat)
  | aclRel
  | pure (id : Nat)
  deriving DecidableEq

/-- A `d-datalog` term is either a constant in `D` or a variable in `V`. -/
inductive DTerm : Type where
  | const (v : DVal)
  | var (x : Nat)
  deriving DecidableEq

def evalTerm (ν : Nat → DVal) : DTerm → DVal
  | .const v => v
  | .var x => ν x

/-- A body atom `R@p(x_bar)` residing at the rule's body peer `p`. -/
structure BodyAtom : Type where
  rel : DVal
  args : List DTerm

/-- A `d-datalog` rule `Z_0@z(x_0) :- R_1@p(x_1), ..., R_k@p(x_k)` (`Definition 1`). -/
structure DRule : Type where
  headRel : DTerm
  headPeer : DTerm
  headArgs : List DTerm
  bodyPeer : Nat
  body : List BodyAtom

/-- Schema `sigma`: nonempty finite set of peers `dom(sigma)` and declared non-`acl`
    relations `(peer, rel, arity)` (with reserved arity-2 `acl@p` at every `p`). -/
structure DSchema : Type where
  peers : List Nat
  peers_nonempty : 0 < peers.length
  rels : List (Nat × DVal × Nat)

def isExtVal : DVal → Prop
  | .extRel _ => True
  | _ => False

def isIntNonAclVal : DVal → Prop
  | .intRel _ => True
  | _ => False

/-- Consistency of a distributed schema `sigma`. -/
def ValidSchema (σ : DSchema) : Prop :=
  (∀ entry : Nat × DVal × Nat, entry ∈ σ.rels →
    entry.1 ∈ σ.peers ∧ (isExtVal entry.2.1 ∨ isIntNonAclVal entry.2.1)) ∧
  (∀ p r ar1 ar2,
    (p, r, ar1) ∈ σ.rels → (p, r, ar2) ∈ σ.rels → ar1 = ar2)

/-- `sigma'` extends `sigma` by preserving peers and all relations of `sigma`,
    possibly adding fresh intensional relations (`Section 5`, p. 10:11). -/
def SchemaExtends (σ σ' : DSchema) : Prop :=
  ValidSchema σ ∧
  ValidSchema σ' ∧
  σ'.peers = σ.peers ∧
  (∀ entry : Nat × DVal × Nat, entry ∈ σ.rels → entry ∈ σ'.rels) ∧
  (∀ p r ar, (p, r, ar) ∈ σ'.rels → (p, r, ar) ∉ σ.rels → isIntNonAclVal r)

/-- Ground fact `rel@peer(args)`. -/
structure GroundFact : Type where
  rel : DVal
  peer : Nat
  args : List DVal
  deriving DecidableEq

def ValidExtFact (σ : DSchema) (f : GroundFact) : Prop :=
  isExtVal f.rel ∧ (f.peer, f.rel, f.args.length) ∈ σ.rels

def ValidIntNonAclFact (σ : DSchema) (f : GroundFact) : Prop :=
  isIntNonAclVal f.rel ∧ (f.peer, f.rel, f.args.length) ∈ σ.rels

def ValidAclFact (σ : DSchema) (f : GroundFact) : Prop :=
  f.rel = .aclRel ∧ f.peer ∈ σ.peers ∧ f.args.length = 2

def ExtInstance (σ : DSchema) (I : GroundFact → Prop) : Prop :=
  ∀ f : GroundFact, I f → ValidExtFact σ f

def termHasVar (v : Nat) : DTerm → Bool
  | .const _ => false
  | .var x => decide (x = v)

def termsHaveVar (v : Nat) : List DTerm → Bool
  | [] => false
  | t :: ts => termHasVar v t || termsHaveVar v ts

def bodyHasVar (v : Nat) : List BodyAtom → Bool
  | [] => false
  | b :: bs => termsHaveVar v b.args || bodyHasVar v bs

/-- Well-formedness and range restriction of a `d-datalog` rule (`Definition 1` & Sec. 3):
    every body atom lies in `sigma(bodyPeer)` (never `acl`), and every head variable
    (including variable `headRel` or `headPeer`) appears in some body atom. -/
def ValidRule (σ : DSchema) (r : DRule) : Prop :=
  r.bodyPeer ∈ σ.peers ∧
  (∀ b ∈ r.body, ∃ ar : Nat, (r.bodyPeer, b.rel, ar) ∈ σ.rels ∧ b.args.length = ar) ∧
  (∀ v : Nat,
    (termHasVar v r.headRel = true ∨ termHasVar v r.headPeer = true ∨
      termsHaveVar v r.headArgs = true) →
    bodyHasVar v r.body = true)

/-- A goal `d-datalog` program `P` over `sigma` (all rules valid, no `acl` heads). -/
def IsGoalProgram (σ : DSchema) (P : List DRule) : Prop :=
  ∀ r ∈ P, ValidRule σ r ∧ r.headRel ≠ .const .aclRel

/-- A `d-datalog^{ac}` access control policy `P_pol` (`Section 3`): local `acl@p(Z, z)` rules. -/
def IsPolicyProgram (σ : DSchema) (Ppol : List DRule) : Prop :=
  ∀ r ∈ Ppol,
    ValidRule σ r ∧
    r.headRel = .const .aclRel ∧
    r.headPeer = .const (.peer r.bodyPeer) ∧
    r.headArgs.length = 2

/-- An application program `P_app` without `hide` (`Section 3`): non-`acl` heads. -/
def IsAppProgram (σ' : DSchema) (Papp : List DRule) : Prop :=
  ∀ r ∈ Papp, ValidRule σ' r ∧ r.headRel ≠ .const .aclRel

/-- Access-control-free least-fixpoint semantics `P(I)` (`Definition 3`, p. 10:4). -/
inductive Derives (σ : DSchema) (P : List DRule) (I : GroundFact → Prop) :
    GroundFact → Prop where
  | base {f : GroundFact} : ValidExtFact σ f → I f → Derives σ P I f
  | step {r : DRule} (ν : Nat → DVal) (pid : Nat) :
      r ∈ P →
      evalTerm ν r.headPeer = .peer pid →
      (∀ b ∈ r.body, Derives σ P I ⟨b.rel, r.bodyPeer, b.args.map (evalTerm ν)⟩) →
      ValidIntNonAclFact σ ⟨evalTerm ν r.headRel, pid, r.headArgs.map (evalTerm ν)⟩ →
      Derives σ P I ⟨evalTerm ν r.headRel, pid, r.headArgs.map (evalTerm ν)⟩

def GoalSem (σ : DSchema) (P : List DRule) (I : GroundFact → Prop) (f : GroundFact) : Prop :=
  ValidIntNonAclFact σ f ∧ Derives σ P I f

-- =========================================================================
-- Access Control State Semantics `[P_pol U P_app]` via `P_hat` (Definition 5)
-- =========================================================================

-- Mutual inductive formalizing the five clauses of Definition 5 (`LIPIcs.ICDT.2016.10`, pp. 10:5-10:6):
-- `DerivesACFact` tracks derived `acl` facts and local visible intensional facts `[P](I)`,
-- while `HasVis f q` tracks `R_hat@p(x_bar, q)` (read access of peer `q` to fact `f`).
mutual
  inductive DerivesACFact (σ' : DSchema) (Ppol Papp : List DRule) (I : GroundFact → Prop) :
      GroundFact → Prop where
    | baseExt {f : GroundFact} :
        ValidExtFact σ' f → I f → DerivesACFact σ' Ppol Papp I f
    | aclRule {r : DRule} (ν : Nat → DVal) :
        r ∈ Ppol →
        (∀ b ∈ r.body,
          HasVis σ' Ppol Papp I ⟨b.rel, r.bodyPeer, b.args.map (evalTerm ν)⟩ r.bodyPeer) →
        ValidAclFact σ' ⟨.aclRel, r.bodyPeer, r.headArgs.map (evalTerm ν)⟩ →
        DerivesACFact σ' Ppol Papp I ⟨.aclRel, r.bodyPeer, r.headArgs.map (evalTerm ν)⟩
    | localVis {f : GroundFact} :
        ValidIntNonAclFact σ' f →
        HasVis σ' Ppol Papp I f f.peer →
        DerivesACFact σ' Ppol Papp I f

  inductive HasVis (σ' : DSchema) (Ppol Papp : List DRule) (I : GroundFact → Prop) :
      GroundFact → Nat → Prop where
    | ownExt {f : GroundFact} :
        ValidExtFact σ' f → I f → HasVis σ' Ppol Papp I f f.peer
    | aclExt {f : GroundFact} (q : Nat) :
        ValidExtFact σ' f → I f → q ∈ σ'.peers →
        DerivesACFact σ' Ppol Papp I ⟨.aclRel, f.peer, [f.rel, .peer q]⟩ →
        HasVis σ' Ppol Papp I f q
    | appRule {r : DRule} (ν : Nat → DVal) (pid q : Nat) :
        r ∈ Papp →
        q ∈ σ'.peers →
        evalTerm ν r.headPeer = .peer pid →
        (∀ b ∈ r.body,
          HasVis σ' Ppol Papp I ⟨b.rel, r.bodyPeer, b.args.map (evalTerm ν)⟩ pid) →
        (∀ b ∈ r.body,
          HasVis σ' Ppol Papp I ⟨b.rel, r.bodyPeer, b.args.map (evalTerm ν)⟩ q) →
        ValidIntNonAclFact σ' ⟨evalTerm ν r.headRel, pid, r.headArgs.map (evalTerm ν)⟩ →
        HasVis σ' Ppol Papp I ⟨evalTerm ν r.headRel, pid, r.headArgs.map (evalTerm ν)⟩ q
end

/-- Access-control state semantics `[P_pol U P_app](I)` projected onto the intensional
    relations of the goal schema `sigma`. -/
def ACSem (σ σ' : DSchema) (Ppol Papp : List DRule) (I : GroundFact → Prop)
    (f : GroundFact) : Prop :=
  ValidIntNonAclFact σ f ∧ DerivesACFact σ' Ppol Papp I f

/-- `P_app` (without `hide`) simulates goal `P` under policy `P_pol` if
    `[(P_pol U P_app)] subseteq P` on all extensional instances (`Section 5`, p. 10:11). -/
def UnderApproxGoal (σ σ' : DSchema) (Ppol Papp P : List DRule) : Prop :=
  ∀ I : GroundFact → Prop, ExtInstance σ I →
    ∀ f : GroundFact, ACSem σ σ' Ppol Papp I f → GoalSem σ P I f

/-- Open Problem DB1080 (Abiteboul, Bourhis & Vianu, ICDT 2016, `LIPIcs.ICDT.2016.10`, Sec. 5):
    Does every `d-datalog` goal program `P` under every `d-datalog^{ac}` policy `P_pol`
    possess a maximum simulation `P_app` without `hide` (possibly introducing auxiliary
    intensional relations)? -/
def DB1080_MaxSimulationExists : Prop :=
  ∀ (σ : DSchema) (Ppol P : List DRule),
    ValidSchema σ →
    IsPolicyProgram σ Ppol →
    IsGoalProgram σ P →
    ∃ (σ' : DSchema) (Papp : List DRule),
      SchemaExtends σ σ' ∧
      IsAppProgram σ' Papp ∧
      UnderApproxGoal σ σ' Ppol Papp P ∧
      ∀ (σ'' : DSchema) (Papp' : List DRule),
        SchemaExtends σ σ'' →
        IsAppProgram σ'' Papp' →
        UnderApproxGoal σ σ'' Ppol Papp' P →
        ∀ I : GroundFact → Prop, ExtInstance σ I →
          ∀ f : GroundFact, ACSem σ σ'' Ppol Papp' I f → ACSem σ σ' Ppol Papp I f

-- =========================================================================
-- Sanity Witness: Self-Simulation of a 1-Peer Goal under Empty Policy
-- =========================================================================

def exSchema : DSchema where
  peers := [0]
  peers_nonempty := Nat.zero_lt_one
  rels := [(0, .extRel 0, 1), (0, .intRel 0, 1)]

def exRule : DRule where
  headRel := .const (.intRel 0)
  headPeer := .const (.peer 0)
  headArgs := [.var 0]
  bodyPeer := 0
  body := [{ rel := .extRel 0, args := [.var 0] }]

private theorem exSchema_mem (e : Nat × DVal × Nat) (h : e ∈ exSchema.rels) :
    e = (0, .extRel 0, 1) ∨ e = (0, .intRel 0, 1) := by
  change e ∈ [(0, .extRel 0, 1), (0, .intRel 0, 1)] at h
  cases h with
  | head => exact Or.inl rfl
  | tail _ h2 =>
    cases h2 with
    | head => exact Or.inr rfl
    | tail _ h3 => cases h3

theorem db1080_sanity_valid_schema : ValidSchema exSchema := by
  constructor
  · intro e he
    rcases exSchema_mem e he with rfl | rfl
    · exact ⟨List.Mem.head _, Or.inl trivial⟩
    · exact ⟨List.Mem.head _, Or.inr trivial⟩
  · intro p r ar1 ar2 h1 h2
    rcases exSchema_mem _ h1 with h1e | h1e <;> rcases exSchema_mem _ h2 with h2e | h2e
    · exact (Prod.mk.inj (Prod.mk.inj h1e).2).2.trans (Prod.mk.inj (Prod.mk.inj h2e).2).2.symm
    · exact False.elim (by cases (Prod.mk.inj (Prod.mk.inj h1e).2).1.symm.trans (Prod.mk.inj (Prod.mk.inj h2e).2).1)
    · exact False.elim (by cases (Prod.mk.inj (Prod.mk.inj h1e).2).1.symm.trans (Prod.mk.inj (Prod.mk.inj h2e).2).1)
    · exact (Prod.mk.inj (Prod.mk.inj h1e).2).2.trans (Prod.mk.inj (Prod.mk.inj h2e).2).2.symm

private theorem hasVis_ex_ext (I : GroundFact → Prop) (f : GroundFact) (q : Nat)
    (hrel : f.rel = .extRel 0)
    (hvis : HasVis exSchema [] [exRule] I f q) :
    Derives exSchema [exRule] I f := by
  cases hvis with
  | ownExt hvf hi => exact Derives.base hvf hi
  | aclExt _ hvf hi _ _ => exact Derives.base hvf hi
  | appRule _ _ _ hr _ _ _ _ _ =>
    cases hr with
    | head => dsimp [exRule, evalTerm] at hrel; cases hrel
    | tail _ hn => cases hn

private theorem hasVis_ex_derives (I : GroundFact → Prop) (f : GroundFact) (q : Nat)
    (hvis : HasVis exSchema [] [exRule] I f q) :
    Derives exSchema [exRule] I f := by
  cases hvis with
  | ownExt hvf0 hi0 => exact Derives.base hvf0 hi0
  | aclExt _ hvf0 hi0 _ _ => exact Derives.base hvf0 hi0
  | appRule ν pid _ hr _ hpeer hbodyPid _hbodyQ hhead =>
    cases hr with
    | head =>
      dsimp [exRule] at hbodyPid
      refine Derives.step ν pid (List.Mem.head _) hpeer ?_ hhead
      intro b hb
      cases hb with
      | head =>
        exact hasVis_ex_ext I _ pid rfl
          (hbodyPid { rel := .extRel 0, args := [.var 0] } (List.Mem.head _))
      | tail _ hn => cases hn
    | tail _ hn => cases hn

theorem db1080_sanity_underapprox :
    UnderApproxGoal exSchema exSchema [] [exRule] [exRule] := by
  intro I _ f ⟨hvf, hf⟩
  refine ⟨hvf, ?_⟩
  cases hf with
  | baseExt hvf0 hi0 => exact Derives.base hvf0 hi0
  | aclRule _ hr _ _ => cases hr
  | localVis _ hvis => exact hasVis_ex_derives I f f.peer hvis

end DriveCurated.Batch263.DB1080
