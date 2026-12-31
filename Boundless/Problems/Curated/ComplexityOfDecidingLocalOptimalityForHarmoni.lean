/-!
Open Problem DB1081 (`LIPIcs.ICDT.2015.291`, Section 5.2, Theorem 16, p. 303):
For a full conjunctive query `Q` without self-joins and a harmonious broadcast
dependency set (BDS) `S` for `Q` whose induced oblivious broadcasting function
`f_S` is correct for `Q`, is deciding whether `f_S` is locally optimal in `P`
(equivalently, is it `coNP`-complete or in deterministic polynomial time)?

Primary Source:
- Bas Ketsman and Frank Neven,
  "Optimal Broadcasting Strategies for Conjunctive Queries over Distributed Data",
  18th International Conference on Database Theory (ICDT 2015),
  LIPIcs Vol. 31, pp. 291-307, Section 4, Section 5.1, and Section 5.2 (Theorem 16).
-/

namespace DriveCurated.Batch263.DB1081

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Polynomial-Time Turing Machines
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodePairPF (x y : List Bool) : List Bool :=
  tagBits x ++ y

def encodeNatPairPF (p : Nat × Nat) : List Bool :=
  encodePairPF (encodeNatPF p.1) (encodeNatPF p.2)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Full Conjunctive Queries Without Self-Joins, OBFs, and Broadcast Dependency Sets
-- =========================================================================

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetOpt xs k

def listGetFin {α : Type} : (xs : List α) → Fin xs.length → α
  | [], ⟨_, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨i + 1, h⟩ => listGetFin xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def dedupNatAux : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | x :: xs, acc =>
    if acc.contains x then dedupNatAux xs acc else dedupNatAux xs (x :: acc)

def dedupNat (xs : List Nat) : List Nat :=
  dedupNatAux xs []

/-- A full conjunctive query without self-joins: each index `r < atoms.length`
    uniquely identifies a body atom `R_r(u_1, ..., u_k)` with variable list `atoms[r]`. -/
structure FullCQ : Type where
  atoms : List (List Nat)
  atoms_nonempty : 0 < atoms.length

def FullCQ.allVars (Q : FullCQ) : List Nat :=
  dedupNat (concatMap (fun vs => vs) Q.atoms)

/-- Ground fact `R_rel(vals)` over `Q`. -/
structure GroundFact : Type where
  rel : Nat
  vals : List Nat
  deriving DecidableEq

def atomVars (Q : FullCQ) (r : Nat) : List Nat :=
  match listGetOpt Q.atoms r with
  | some vs => vs
  | none => []

def ValidFact (Q : FullCQ) (f : GroundFact) : Prop :=
  ∃ vs : List Nat, listGetOpt Q.atoms f.rel = some vs ∧ f.vals.length = vs.length

def ValidInstance (Q : FullCQ) (I : List GroundFact) : Prop :=
  ∀ f : GroundFact, f ∈ I → ValidFact Q f

/-- `type(f)` is defined (`type(f) in Types(Q)`) iff `f` matches its unique query atom. -/
def HasValidType (Q : FullCQ) (f : GroundFact) : Prop :=
  ∃ (vs : List Nat) (h : Nat → Nat),
    listGetOpt Q.atoms f.rel = some vs ∧ f.vals = vs.map h

/-- Two distinct facts `f` and `g` are compatible w.r.t. `Q` (`f ~_Q g`) when a single
    valuation assigns two atoms of `Q` to `f` and `g` (`LIPIcs.ICDT.2015.291`, Sec. 4.1). -/
def FactsCompat (Q : FullCQ) (f g : GroundFact) : Prop :=
  f ≠ g ∧
  ∃ (vsf vsg : List Nat) (V : Nat → Nat),
    listGetOpt Q.atoms f.rel = some vsf ∧
    listGetOpt Q.atoms g.rel = some vsg ∧
    f.vals = vsf.map V ∧
    g.vals = vsg.map V

/-- Full-query evaluation `Q(inst)` under valuation semantics (`inst : GroundFact -> Prop`). -/
def AnswerQPred (Q : FullCQ) (inst : GroundFact → Prop) (tup : List Nat) : Prop :=
  ∃ V : Nat → Nat,
    tup = Q.allVars.map V ∧
    ∀ r : Fin Q.atoms.length, inst ⟨r.val, (listGetFin Q.atoms r).map V⟩

def renameFact (π : Nat → Nat) (f : GroundFact) : GroundFact :=
  ⟨f.rel, f.vals.map π⟩

/-- Oblivious broadcasting function `g`: subset-bounded, set-extensional, and generic
    under bijections of the infinite data domain (`Definition 2`). -/
def IsOBF (Q : FullCQ) (g : List GroundFact → GroundFact → Prop) : Prop :=
  (∀ J f, g J f → f ∈ J ∧ ValidFact Q f) ∧
  (∀ J1 J2, (∀ x, x ∈ J1 ↔ x ∈ J2) → ∀ f, g J1 f ↔ g J2 f) ∧
  (∀ (π1 π2 : Nat → Nat),
    (∀ x, π2 (π1 x) = x) → (∀ y, π1 (π2 y) = y) →
    ∀ J f, ValidInstance Q J → (g (J.map (renameFact π1)) (renameFact π1 f) ↔ g J f))

/-- Correctness of an OBF `g` for `Q` (`Definition 3`): for every instance `I` and
    distribution `H` over a nonempty network, `Q(I) = eval(Q, g, H)`. -/
def IsCorrectOBF (Q : FullCQ) (g : List GroundFact → GroundFact → Prop) : Prop :=
  IsOBF Q g ∧
  ∀ (I : List GroundFact), ValidInstance Q I →
  ∀ (numNodes : Nat), 0 < numNodes →
  ∀ (H : Fin numNodes → List GroundFact),
    (∀ c f, f ∈ H c → f ∈ I) →
    (∀ f, f ∈ I → ∃ c, f ∈ H c) →
    ∀ tup : List Nat,
      AnswerQPred Q (fun f => f ∈ I) tup ↔
      ∃ c : Fin numNodes,
        AnswerQPred Q (fun f => f ∈ H c ∨ ∃ c', g (H c') f) tup

/-- Local optimality (`Definition 7`): no strictly smaller correct OBF `g subseteq f` exists. -/
def IsLocalOptimalOBF (Q : FullCQ) (f : List GroundFact → GroundFact → Prop) : Prop :=
  IsCorrectOBF Q f ∧
  ∀ g : List GroundFact → GroundFact → Prop,
    IsCorrectOBF Q g →
    (∀ J x, ValidInstance Q J → g J x → f J x) →
    ∀ J x, ValidInstance Q J → (f J x ↔ g J x)

-- =========================================================================
-- Atomic Type Patterns (PAT), Broadcast Dependency Sets (BDS), and Harmoniousness
-- =========================================================================

/-- Atomic type pattern `(rel, eqs, neqs)` constraining equalities/inequalities on
    variables of atom `rel` (`Section 5.1`). -/
structure AtomicTypePattern : Type where
  rel : Nat
  eqs : List (Nat × Nat)
  neqs : List (Nat × Nat)
  deriving DecidableEq

/-- Equivalence closure generated by `eqs`. -/
inductive EqClosure (eqs : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (x : Nat) : EqClosure eqs x x
  | base {x y : Nat} : (x, y) ∈ eqs → EqClosure eqs x y
  | symm {x y : Nat} : EqClosure eqs x y → EqClosure eqs y x
  | trans {x y z : Nat} : EqClosure eqs x y → EqClosure eqs y z → EqClosure eqs x z

/-- Consistency and variable scoping of a `AtomicTypePattern` over `Q` (`Section 5.1`). -/
def ValidPAT (Q : FullCQ) (τ : AtomicTypePattern) : Prop :=
  ∃ vs : List Nat,
    listGetOpt Q.atoms τ.rel = some vs ∧
    (∀ p : Nat × Nat, p ∈ τ.eqs → p.1 ∈ vs ∧ p.2 ∈ vs) ∧
    (∀ p : Nat × Nat, p ∈ τ.neqs → p.1 ∈ vs ∧ p.2 ∈ vs) ∧
    (∃ h : Nat → Nat,
      (∀ p : Nat × Nat, p ∈ τ.eqs → h p.1 = h p.2) ∧
      (∀ p : Nat × Nat, p ∈ τ.neqs → h p.1 ≠ h p.2))

/-- Satisfaction `f |= tau` (`Section 5.1`). -/
def FactSatisfiesPAT (Q : FullCQ) (f : GroundFact) (τ : AtomicTypePattern) : Prop :=
  τ.rel = f.rel ∧
  ∃ (vs : List Nat) (h : Nat → Nat),
    listGetOpt Q.atoms f.rel = some vs ∧
    f.vals = vs.map h ∧
    (∀ p : Nat × Nat, p ∈ τ.eqs → h p.1 = h p.2) ∧
    (∀ p : Nat × Nat, p ∈ τ.neqs → h p.1 ≠ h p.2)

/-- `Vars(tau') subseteq_{tau'} Vars(tau)` modulo equalities of `tau'` (`Definition 10(3)`). -/
def VarsSubsetMod (Q : FullCQ) (τ' τ : AtomicTypePattern) : Prop :=
  ∀ y : Nat, y ∈ atomVars Q τ'.rel →
    y ∈ atomVars Q τ.rel ∨ ∃ x : Nat, x ∈ atomVars Q τ.rel ∧ EqClosure τ'.eqs x y

abbrev BDSRule : Type := AtomicTypePattern × List AtomicTypePattern
abbrev BDS : Type := List BDSRule

/-- Valid broadcast dependency set (`Definition 10`). -/
def ValidBDS (Q : FullCQ) (S : BDS) : Prop :=
  (∀ rule ∈ S,
    ValidPAT Q rule.1 ∧
    ∀ τ' ∈ rule.2, ValidPAT Q τ' ∧ VarsSubsetMod Q τ' rule.1) ∧
  (∀ r1 ∈ S, ∀ r2 ∈ S,
    (∃ f : GroundFact, FactSatisfiesPAT Q f r1.1 ∧ FactSatisfiesPAT Q f r2.1) →
    r1.1 = r2.1 ∧ r1.2 = r2.2)

/-- OBF `f_S` induced by BDS `S` (`Definition 11`). -/
def BroadcastsBDS (Q : FullCQ) (S : BDS) (J : List GroundFact) (f : GroundFact) : Prop :=
  f ∈ J ∧
  HasValidType Q f ∧
  (∀ rule ∈ S, FactSatisfiesPAT Q f rule.1 →
    ∃ τ' ∈ rule.2, ∃ g : GroundFact,
      FactsCompat Q f g ∧ FactSatisfiesPAT Q g τ' ∧ ¬ g ∈ J)

def allBDSTypes (S : BDS) : List AtomicTypePattern :=
  S.map Prod.fst ++ concatMap Prod.snd S

/-- `S` is harmonious (`Section 5.1`, p. 301) if every two `AtomicTypePattern` entries
    occurring in `S` are either extensionally equal or disjoint. -/
def IsHarmonious (Q : FullCQ) (S : BDS) : Prop :=
  ∀ τ1 ∈ allBDSTypes S, ∀ τ2 ∈ allBDSTypes S,
    (∀ f : GroundFact, FactSatisfiesPAT Q f τ1 ↔ FactSatisfiesPAT Q f τ2) ∨
    (∀ f : GroundFact, ¬ (FactSatisfiesPAT Q f τ1 ∧ FactSatisfiesPAT Q f τ2))

def encodeFullCQPF (Q : FullCQ) : List Bool :=
  encodeListPF (encodeListPF encodeNatPF) Q.atoms

def encodePATPF (τ : AtomicTypePattern) : List Bool :=
  encodeNatPF τ.rel ++
    encodePairPF (encodeListPF encodeNatPairPF τ.eqs) (encodeListPF encodeNatPairPF τ.neqs)

def encodeBDSPF (S : BDS) : List Bool :=
  encodeListPF (fun r => encodePairPF (encodePATPF r.1) (encodeListPF encodePATPF r.2)) S

def encodeInstancePF (Q : FullCQ) (S : BDS) : List Bool :=
  encodePairPF (encodeFullCQPF Q) (encodeBDSPF S)

/-- Open Problem DB1081 (Ketsman & Neven, ICDT 2015, `LIPIcs.ICDT.2015.291`, Theorem 16):
    Given a full conjunctive query `Q` without self-joins and a harmonious broadcast
    dependency set `S` for `Q` whose induced OBF `f_S` is correct for `Q`,
    can one decide in deterministic polynomial time whether `f_S` is locally optimal
    (as opposed to `coNP`-completeness)? -/
def DB1081_HarmoniousBDSLocalOptInP : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    ∀ (Q : FullCQ) (S : BDS),
      ValidBDS Q S →
      IsHarmonious Q S →
      IsCorrectOBF Q (BroadcastsBDS Q S) →
      let inp := encodeInstancePF Q S
      ∃ b : Bool,
        runDet tm inp (polyBound c d inp.length) = some b ∧
        (b = true ↔ IsLocalOptimalOBF Q (BroadcastsBDS Q S))

-- =========================================================================
-- Sanity Witness: 2-Atom Query `Q(x,y) <- A(x,y), B(x,y)` and Harmonious BDS
-- =========================================================================

def exCQ : FullCQ where
  atoms := [[0, 1], [0, 1]]
  atoms_nonempty := Nat.zero_lt_succ 1

def exTauA : AtomicTypePattern := { rel := 0, eqs := [], neqs := [] }
def exTauB : AtomicTypePattern := { rel := 1, eqs := [], neqs := [] }
def exBDS : BDS := [(exTauB, [exTauA]), (exTauA, [])]

private theorem exTauA_valid : ValidPAT exCQ exTauA := by
  refine ⟨[0, 1], rfl, ?_, ?_, fun x => x, ?_, ?_⟩ <;> intro _ h <;> cases h

private theorem exTauB_valid : ValidPAT exCQ exTauB := by
  refine ⟨[0, 1], rfl, ?_, ?_, fun x => x, ?_, ?_⟩ <;> intro _ h <;> cases h

theorem db1081_sanity_valid_bds : ValidBDS exCQ exBDS := by
  constructor
  · intro rule hr
    dsimp [exBDS] at hr
    cases hr with
    | head =>
      refine ⟨exTauB_valid, ?_⟩
      intro τ' hτ'
      cases hτ' with
      | head => exact ⟨exTauA_valid, fun y hy => Or.inl hy⟩
      | tail _ hn => cases hn
    | tail _ hr2 =>
      cases hr2 with
      | head =>
        refine ⟨exTauA_valid, ?_⟩
        intro τ' hτ'
        cases hτ'
      | tail _ hn => cases hn
  · intro r1 hr1 r2 hr2 ⟨f, hf1, hf2⟩
    have hrel : r1.1.rel = r2.1.rel := hf1.1.trans hf2.1.symm
    dsimp [exBDS] at hr1 hr2
    cases hr1 with
    | head =>
      cases hr2 with
      | head => exact ⟨rfl, rfl⟩
      | tail _ h2 =>
        cases h2 with
        | head => dsimp [exTauB, exTauA] at hrel; cases hrel
        | tail _ hn => cases hn
    | tail _ h1 =>
      cases h1 with
      | head =>
        cases hr2 with
        | head => dsimp [exTauA, exTauB] at hrel; cases hrel
        | tail _ h2 =>
          cases h2 with
          | head => exact ⟨rfl, rfl⟩
          | tail _ hn => cases hn
      | tail _ hn => cases hn

private theorem exBDS_mem {τ : AtomicTypePattern}
    (h : τ ∈ [exTauB, exTauA, exTauA]) : τ = exTauB ∨ τ = exTauA := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h1 =>
    cases h1 with
    | head => exact Or.inr rfl
    | tail _ h2 =>
      cases h2 with
      | head => exact Or.inr rfl
      | tail _ h3 => cases h3

theorem db1081_sanity_harmonious : IsHarmonious exCQ exBDS := by
  intro τ1 h1 τ2 h2
  change τ1 ∈ [exTauB, exTauA, exTauA] at h1
  change τ2 ∈ [exTauB, exTauA, exTauA] at h2
  rcases exBDS_mem h1 with rfl | rfl <;> rcases exBDS_mem h2 with rfl | rfl
  · exact Or.inl (fun _ => Iff.rfl)
  · exact Or.inr (fun f ⟨hf1, hf2⟩ => by
      have h := hf1.1.trans hf2.1.symm
      dsimp [exTauB, exTauA] at h
      cases h)
  · exact Or.inr (fun f ⟨hf1, hf2⟩ => by
      have h := hf1.1.trans hf2.1.symm
      dsimp [exTauA, exTauB] at h
      cases h)
  · exact Or.inl (fun _ => Iff.rfl)

end DriveCurated.Batch263.DB1081
