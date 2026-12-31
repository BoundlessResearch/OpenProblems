/-!
Open Problem DB1093 (`LIPIcs.ICDT.2016.15`, Section 5):
Is knowledge-base satisfiability decidable for the expressive description logic
`ZOI` (`ALCOIb^{Self}_{reg}`) extended with roles that must be interpreted as
single-valued (functional) relations?

Following Calvanese, Ortiz, and Šimkus (ICDT 2016, Definitions 1 and 2), `ZOI`
includes atomic concepts, nominal concepts `{a}`, concept negation/conjunction/
disjunction, universal/existential restrictions over complex roles, `Self`
concepts over simple roles, nominal roles `{(a, b)}`, inverse roles `r^-`,
bottom role `B`, Boolean combinations of simple roles (`∩`, `∪`, `\`), and
complex roles with universal role `T`, identity `ε`, test `id(C)`, union `∪`,
composition `◦`, and reflexive-transitive closure `*`. Knowledge bases are
arbitrary Boolean combinations of concept inclusions, simple role inclusions,
concept/role assertions, and individual inequalities. The open extension marks a
finite subset of role names that must be interpreted as functional (at most
one target per source element) in any model.

Primary Source:
- Diego Calvanese, Magdalena Ortiz, and Mantas Šimkus,
  "Verification of Evolving Graph-structured Data under Expressive Path Constraints",
  19th International Conference on Database Theory (ICDT 2016), LIPIcs Vol. 48,
  Article 15 (`10.4230/LIPIcs.ICDT.2016.15`), Section 2 (Definitions 1 & 2) and Section 5.
-/

namespace DriveCurated.Batch267.DB1093

-- =========================================================================
-- Core List Helpers and Prefix-Free Binary Encoding
-- =========================================================================

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def natBitsFuel : Nat → Nat → List Bool
  | _, 0 => []
  | 0, _ + 1 => []
  | n + 1, fuel + 1 =>
    decide ((n + 1) % 2 = 1) :: natBitsFuel ((n + 1) / 2) fuel

/-- Self-delimiting binary encoding of natural numbers. -/
def encodeNatPF (n : Nat) : List Bool :=
  concatMap (fun b => [false, b]) (natBitsFuel n (n + 1)) ++ [true]

def encodeListPF {α : Type} (enc : α → List Bool) (xs : List α) : List Bool :=
  encodeNatPF xs.length ++ concatMap enc xs

-- =========================================================================
-- Standalone Core Lean 4 Deterministic Turing Machine (`DetTM`)
-- =========================================================================

inductive Move : Type
  | left
  | stay
  | right
  deriving DecidableEq

def moveHead (head : Nat) : Move → Nat
  | .left => head - 1
  | .stay => head
  | .right => head + 1

def readTape {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => readTape xs n

def writeTape {α : Type} : List (Option α) → Nat → Option α → List (Option α)
  | [], 0, v => [v]
  | [], n + 1, v => none :: writeTape [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: writeTape xs n v

structure DetTM : Type where
  numStates : Nat
  hStates : 0 < numStates
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetDecideLoop (tm : DetTM) (q : Fin tm.numStates)
    (tape : List (Option Bool)) (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (q.val == tm.accept.val)
    | some (q', w, m) =>
      runDetDecideLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetDecide (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetDecideLoop tm tm.start (inp.map some) 0 fuel

def DecidableLang (L : List Bool → Prop) : Prop :=
  ∃ tm : DetTM, ∀ inp : List Bool, ∃ fuel : Nat, ∃ res : Bool,
    runDetDecide tm inp fuel = some res ∧ (res = true ↔ L inp)

-- =========================================================================
-- Description Logic ZOI Syntax and Semantics (ICDT 2016 Definitions 1 & 2)
-- =========================================================================

inductive SimpleRole : Type
  | botR
  | atomR (r : Nat)
  | invR (r : Nat)
  | nominalR (a b : Nat)
  | interS (s1 s2 : SimpleRole)
  | unionS (s1 s2 : SimpleRole)
  | diffS (s1 s2 : SimpleRole)

mutual
  inductive Concept : Type
    | topC
    | botC
    | atomC (id : Nat)
    | nominalC (a : Nat)
    | negC (c : Concept)
    | andC (c1 c2 : Concept)
    | orC (c1 c2 : Concept)
    | forallC (r : ComplexRole) (c : Concept)
    | existsC (r : ComplexRole) (c : Concept)
    | selfC (s : SimpleRole)

  inductive ComplexRole : Type
    | topR
    | epsR
    | idC (c : Concept)
    | simpleR (s : SimpleRole)
    | unionR (r1 r2 : ComplexRole)
    | compR (r1 r2 : ComplexRole)
    | starR (r : ComplexRole)
end

inductive ZOIKB : Type
  | conceptInc (c1 c2 : Concept)
  | roleInc (s1 s2 : SimpleRole)
  | conceptAssert (c : Concept) (a : Nat)
  | roleAssert (s : SimpleRole) (a b : Nat)
  | ineqAssert (a b : Nat)
  | andKB (k1 k2 : ZOIKB)
  | orKB (k1 k2 : ZOIKB)
  | negKB (k : ZOIKB)

structure ZOIInterp (D : Type) : Type where
  concept : Nat → D → Prop
  role : Nat → D → D → Prop
  ind : Nat → D

def evalSimpleRole {D : Type} (I : ZOIInterp D) : SimpleRole → D → D → Prop
  | .botR => fun _ _ => False
  | .atomR r => I.role r
  | .invR r => fun x y => I.role r y x
  | .nominalR a b => fun x y => x = I.ind a ∧ y = I.ind b
  | .interS s1 s2 => fun x y => evalSimpleRole I s1 x y ∧ evalSimpleRole I s2 x y
  | .unionS s1 s2 => fun x y => evalSimpleRole I s1 x y ∨ evalSimpleRole I s2 x y
  | .diffS s1 s2 => fun x y => evalSimpleRole I s1 x y ∧ ¬ evalSimpleRole I s2 x y

mutual
  def evalConcept {D : Type} (I : ZOIInterp D) : Concept → D → Prop
    | .topC => fun _ => True
    | .botC => fun _ => False
    | .atomC id => I.concept id
    | .nominalC a => fun x => x = I.ind a
    | .negC c => fun x => ¬ evalConcept I c x
    | .andC c1 c2 => fun x => evalConcept I c1 x ∧ evalConcept I c2 x
    | .orC c1 c2 => fun x => evalConcept I c1 x ∨ evalConcept I c2 x
    | .forallC r c => fun x => ∀ y : D, evalComplexRole I r x y → evalConcept I c y
    | .existsC r c => fun x => ∃ y : D, evalComplexRole I r x y ∧ evalConcept I c y
    | .selfC s => fun x => evalSimpleRole I s x x

  def evalComplexRole {D : Type} (I : ZOIInterp D) : ComplexRole → D → D → Prop
    | .topR => fun _ _ => True
    | .epsR => fun x y => x = y
    | .idC c => fun x y => x = y ∧ evalConcept I c x
    | .simpleR s => evalSimpleRole I s
    | .unionR r1 r2 => fun x y => evalComplexRole I r1 x y ∨ evalComplexRole I r2 x y
    | .compR r1 r2 => fun x y => ∃ z : D, evalComplexRole I r1 x z ∧ evalComplexRole I r2 z y
    | .starR r => fun x y =>
        ∃ (n : Nat) (path : Nat → D),
          path 0 = x ∧ path n = y ∧ ∀ i : Nat, i < n → evalComplexRole I r (path i) (path (i + 1))
end

def evalKB {D : Type} (I : ZOIInterp D) : ZOIKB → Prop
  | .conceptInc c1 c2 => ∀ x : D, evalConcept I c1 x → evalConcept I c2 x
  | .roleInc s1 s2 => ∀ x y : D, evalSimpleRole I s1 x y → evalSimpleRole I s2 x y
  | .conceptAssert c a => evalConcept I c (I.ind a)
  | .roleAssert s a b => evalSimpleRole I s (I.ind a) (I.ind b)
  | .ineqAssert a b => I.ind a ≠ I.ind b
  | .andKB k1 k2 => evalKB I k1 ∧ evalKB I k2
  | .orKB k1 k2 => evalKB I k1 ∨ evalKB I k2
  | .negKB k => ¬ evalKB I k

/-- A binary relation `R` is a single-valued mapping (every `x` has at most one `R`-successor). -/
def IsFuncRole {D : Type} (R : D → D → Prop) : Prop :=
  ∀ x y z : D, R x y → R x z → y = z

/-- An instance of ZOI satisfiability extended with functional role constraints. -/
structure ZOIPFInstance : Type where
  kb : ZOIKB
  funcRoles : List Nat

/-- A ZOI+PF instance is satisfiable iff it admits a model over a non-empty domain
    interpreting every designated role in `funcRoles` as a single-valued function. -/
def ZOIPFSat (inst : ZOIPFInstance) : Prop :=
  ∃ (D : Type) (_ : D) (I : ZOIInterp D),
    (∀ r : Nat, r ∈ inst.funcRoles → IsFuncRole (I.role r)) ∧ evalKB I inst.kb

-- =========================================================================
-- Prefix-Free Binary Encoding of ZOI+PF Instances
-- =========================================================================

def encodeSimpleRole : SimpleRole → List Bool
  | .botR => [false, false, false]
  | .atomR r => [false, false, true] ++ encodeNatPF r
  | .invR r => [false, true, false] ++ encodeNatPF r
  | .nominalR a b => [false, true, true] ++ encodeNatPF a ++ encodeNatPF b
  | .interS s1 s2 => [true, false, false] ++ encodeSimpleRole s1 ++ encodeSimpleRole s2
  | .unionS s1 s2 => [true, false, true] ++ encodeSimpleRole s1 ++ encodeSimpleRole s2
  | .diffS s1 s2 => [true, true, false] ++ encodeSimpleRole s1 ++ encodeSimpleRole s2

mutual
  def encodeConcept : Concept → List Bool
    | .topC => [false, false, false, false]
    | .botC => [false, false, false, true]
    | .atomC id => [false, false, true, false] ++ encodeNatPF id
    | .nominalC a => [false, false, true, true] ++ encodeNatPF a
    | .negC c => [false, true, false, false] ++ encodeConcept c
    | .andC c1 c2 => [false, true, false, true] ++ encodeConcept c1 ++ encodeConcept c2
    | .orC c1 c2 => [false, true, true, false] ++ encodeConcept c1 ++ encodeConcept c2
    | .forallC r c => [false, true, true, true] ++ encodeComplexRole r ++ encodeConcept c
    | .existsC r c => [true, false, false, false] ++ encodeComplexRole r ++ encodeConcept c
    | .selfC s => [true, false, false, true] ++ encodeSimpleRole s

  def encodeComplexRole : ComplexRole → List Bool
    | .topR => [false, false, false]
    | .epsR => [false, false, true]
    | .idC c => [false, true, false] ++ encodeConcept c
    | .simpleR s => [false, true, true] ++ encodeSimpleRole s
    | .unionR r1 r2 => [true, false, false] ++ encodeComplexRole r1 ++ encodeComplexRole r2
    | .compR r1 r2 => [true, false, true] ++ encodeComplexRole r1 ++ encodeComplexRole r2
    | .starR r => [true, true, false] ++ encodeComplexRole r
end

def encodeZOIKB : ZOIKB → List Bool
  | .conceptInc c1 c2 => [false, false, false] ++ encodeConcept c1 ++ encodeConcept c2
  | .roleInc s1 s2 => [false, false, true] ++ encodeSimpleRole s1 ++ encodeSimpleRole s2
  | .conceptAssert c a => [false, true, false] ++ encodeConcept c ++ encodeNatPF a
  | .roleAssert s a b => [false, true, true] ++ encodeSimpleRole s ++ encodeNatPF a ++ encodeNatPF b
  | .ineqAssert a b => [true, false, false] ++ encodeNatPF a ++ encodeNatPF b
  | .andKB k1 k2 => [true, false, true] ++ encodeZOIKB k1 ++ encodeZOIKB k2
  | .orKB k1 k2 => [true, true, false] ++ encodeZOIKB k1 ++ encodeZOIKB k2
  | .negKB k => [true, true, true] ++ encodeZOIKB k

def encodeZOIPF (inst : ZOIPFInstance) : List Bool :=
  encodeZOIKB inst.kb ++ encodeListPF encodeNatPF inst.funcRoles

def ZOIPFSatLang (inp : List Bool) : Prop :=
  ∃ inst : ZOIPFInstance, encodeZOIPF inst = inp ∧ ZOIPFSat inst

/-- Open Problem DB1093 (`LIPIcs.ICDT.2016.15`, Section 5):
    Decidability of knowledge-base satisfiability for ZOI extended with roles
    constrained to be single-valued functions. -/
def ZOIPartialFunctionDecidable : Prop :=
  DecidableLang ZOIPFSatLang

-- =========================================================================
-- Sanity Witnesses
-- =========================================================================

theorem db1093_sanity_yes :
    ZOIPFSat {
      kb := .andKB (.roleAssert (.atomR 0) 0 0)
                   (.conceptInc .topC (.existsC (.simpleR (.atomR 0)) .topC)),
      funcRoles := [0]
    } := by
  let I : ZOIInterp Unit := {
    concept := fun _ _ => False,
    role := fun _ _ _ => True,
    ind := fun _ => ()
  }
  refine ⟨Unit, (), I, ?_, ?_⟩
  · intro r _ x y z _ _
    cases y
    cases z
    rfl
  · exact ⟨True.intro, fun _ _ => ⟨(), True.intro, True.intro⟩⟩

theorem db1093_sanity_no :
    ¬ ZOIPFSat {
      kb := .andKB (.roleAssert (.atomR 0) 0 1)
                   (.andKB (.roleAssert (.atomR 0) 0 2) (.ineqAssert 1 2)),
      funcRoles := [0]
    } := by
  rintro ⟨D, _, I, hFunc, hkb⟩
  change I.role 0 (I.ind 0) (I.ind 1) ∧
      (I.role 0 (I.ind 0) (I.ind 2) ∧ I.ind 1 ≠ I.ind 2) at hkb
  rcases hkb with ⟨h1, h2, hne⟩
  have hf : IsFuncRole (I.role 0) := hFunc 0 (by simp)
  exact hne (hf (I.ind 0) (I.ind 1) (I.ind 2) h1 h2)

end DriveCurated.Batch267.DB1093
