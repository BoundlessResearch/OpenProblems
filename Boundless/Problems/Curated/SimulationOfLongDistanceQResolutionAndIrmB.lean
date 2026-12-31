/-!
Open Problem SE1055 (arXiv:2205.13428v5, LMCS 2024):
Does Merge Resolution (`M-Res`) simulate Long-Distance Q-Resolution (`LD-Q-Res`)
or Instantiation-Resolution-Merge (`IRM`)?

Primary Source:
- Meena Mahajan and Gaurav Sood, "QBF Merge Resolution is powerful but unnatural",
  Logical Methods in Computer Science 20(3):22 (Sep 2024) / arXiv:2205.13428v5,
  Section 5 (Conclusions and open problems).

Proof system references:
- `M-Res`: Beyersdorff, Blinkhorn, and Mahajan (JAR 2020); Mahajan and Sood (LMCS 2024, Sec. 2.3).
- `LD-Q-Res`: Balabanov and Jiang (FMSD 2012); Balabanov, Widl, and Jiang (SAT 2014).
- `IRM`: Beyersdorff, Chew, and Janota (ACM ToCT 2019).
-/

namespace DriveCurated.Batch254.SE1055

/-- Append associativity proved in core Init. -/
theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

/-- Prefix-injective binary encoding predicate. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

theorem inj_of_prefixInj {α : Type} {enc : α → List Bool} (hp : PrefixInj enc) :
    ∀ a b, enc a = enc b → a = b := by
  intro a b h
  have h' : enc a ++ [] = enc b ++ [] := by rw [h]
  exact (hp a b [] [] h').1

def encodeBoolPF : Bool → List Bool
  | false => [false]
  | true => [true]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeBoolPF] at h
  · injection h with _ hr; exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · injection h with _ hr; exact ⟨rfl, hr⟩

def bitVal : Bool → Nat
  | false => 0
  | true => 1

def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => incBits (natToBits n)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => bitVal b + 2 * bitsToNat bs

theorem bitsToNat_incBits : ∀ bs : List Bool, bitsToNat (incBits bs) = bitsToNat bs + 1
  | [] => rfl
  | false :: _ => by dsimp [incBits, bitsToNat, bitVal]; omega
  | true :: bs => by
    dsimp [incBits, bitsToNat, bitVal]
    have ih := bitsToNat_incBits bs
    omega

theorem bitsToNat_natToBits : ∀ n : Nat, bitsToNat (natToBits n) = n
  | 0 => rfl
  | n + 1 => by
    dsimp [natToBits]
    rw [bitsToNat_incBits, bitsToNat_natToBits n]

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro a
  induction a with
  | nil =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ htl
      exact ⟨rfl, htl⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro b r1 r2 h
    cases b with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have heq := res.1
      subst hb; subst heq
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool := tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  have eqA := ra.1; have eqB := rb.1
  subst eqA; subst eqB
  exact ⟨rfl, rb.2⟩

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

theorem prefixInj_encodeListPF {α : Type} {ea : α → List Bool}
    (ha : PrefixInj ea) : PrefixInj (encodeListPF ea) := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [encodeListPF] at h
      cases h
  | cons x xs ih =>
    intro ys r1 r2 h
    cases ys with
    | nil =>
      dsimp [encodeListPF] at h
      cases h
    | cons y ys =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [append_assoc_local, append_assoc_local] at h1
      have rx := ha x y (encodeListPF ea xs ++ r1) (encodeListPF ea ys ++ r2) h1
      have rxs := ih ys r1 r2 rx.2
      have eqX := rx.1; have eqXs := rxs.1
      subst eqX; subst eqXs
      exact ⟨rfl, rxs.2⟩

/-- Deterministic single-tape Turing transducer with write-only binary output tape. -/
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

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

/-- Propositional / QBF literal: variable index + polarity. -/
structure Lit : Type where
  var : Nat
  pol : Bool
  deriving DecidableEq

/--
Prenex CNF QBF `Φ = Q · φ`.
Variables `0 .. qPrefix.length - 1` appear left-to-right in the quantifier prefix:
`true` denotes existential (`∃`), `false` denotes universal (`∀`).
-/
structure PrenexQBF : Type where
  qPrefix : List Bool
  clauses : List (List Lit)
  deriving DecidableEq

def nthBool : List Bool → Nat → Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => nthBool bs k

def isExistVar (Φ : PrenexQBF) (v : Nat) : Bool :=
  match nthBool Φ.qPrefix v with
  | some true => true
  | _ => false

def isUnivVar (Φ : PrenexQBF) (v : Nat) : Bool :=
  match nthBool Φ.qPrefix v with
  | some false => true
  | _ => false

def memLit (l : Lit) : List Lit → Bool
  | [] => false
  | x :: xs => decide (x = l) || memLit l xs

def eraseLit (l : Lit) : List Lit → List Lit
  | [] => []
  | x :: xs => if x = l then eraseLit l xs else x :: eraseLit l xs

def ValidPrenexQBF (Φ : PrenexQBF) : Prop :=
  (∀ C ∈ Φ.clauses,
    (∀ l ∈ C, l.var < Φ.qPrefix.length) ∧
    (∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1.pol = l2.pol))

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

-- =========================================================================
-- 1. Merge Resolution (`M-Res`, Mahajan-Sood 2024 Sec. 2.3)
-- =========================================================================

inductive MergeLeaf : Type
  | undef | zero | one
  deriving DecidableEq

inductive MergeInstr : Type
  | leaf (b : MergeLeaf)
  | branch (x j k : Nat)
  deriving DecidableEq

structure MergeMap : Type where
  lead : Nat
  instrs : List (Nat × MergeInstr)
  deriving DecidableEq

def mapMergeInstr (f : Nat → Nat) : MergeInstr → MergeInstr
  | .leaf b => .leaf b
  | .branch x j k => .branch x (f j) (f k)

def memId (i : Nat) : List (Nat × MergeInstr) → Bool
  | [] => false
  | p :: ps => decide (p.1 = i) || memId i ps

def distinctInstrIds : List (Nat × MergeInstr) → Bool
  | [] => true
  | p :: ps => !(memId p.1 ps) && distinctInstrIds ps

def ValidMergeMap (Φ : PrenexQBF) (u : Nat) (M : MergeMap) : Prop :=
  distinctInstrIds M.instrs = true ∧
  memId M.lead M.instrs = true ∧
  ∀ i inst, (i, inst) ∈ M.instrs →
    0 < i ∧
    match inst with
    | .leaf _ => True
    | .branch x j k =>
      isExistVar Φ x = true ∧ x < u ∧
      j < i ∧ k < i ∧
      memId j M.instrs = true ∧ memId k M.instrs = true

def isTrivialMergeMap (M : MergeMap) : Bool :=
  match M.instrs with
  | [(i, .leaf .undef)] => decide (M.lead = i)
  | _ => false

def MergeConsistent (M1 M2 : MergeMap) : Prop :=
  ∀ i inst1 inst2, (i, inst1) ∈ M1.instrs → (i, inst2) ∈ M2.instrs → inst1 = inst2

def MergeMapIso (M1 M2 : MergeMap) : Prop :=
  ∃ (f g : Nat → Nat),
    f M1.lead = M2.lead ∧
    (∀ i, memId i M1.instrs = true → memId (f i) M2.instrs = true ∧ g (f i) = i) ∧
    (∀ j, memId j M2.instrs = true → memId (g j) M1.instrs = true ∧ f (g j) = j) ∧
    (∀ p, p ∈ M1.instrs → (f p.1, mapMergeInstr f p.2) ∈ M2.instrs) ∧
    (∀ q, q ∈ M2.instrs → (g q.1, mapMergeInstr g q.2) ∈ M1.instrs)

structure MResLine : Type where
  clause : List Lit
  maps : List (Nat × MergeMap)
  deriving DecidableEq

def lookupMap (ms : List (Nat × MergeMap)) (u : Nat) : Option MergeMap :=
  match ms with
  | [] => none
  | (k, m) :: rest => if k = u then some m else lookupMap rest u

def ValidExClause (Φ : PrenexQBF) (C : List Lit) : Prop :=
  (∀ l ∈ C, isExistVar Φ l.var = true) ∧
  (∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1.pol = l2.pol)

def MResAxiomLine (Φ : PrenexQBF) (lineIdx : Nat) (L : MResLine) : Prop :=
  0 < lineIdx ∧
  ∃ A ∈ Φ.clauses,
    ValidExClause Φ L.clause ∧
    (∀ l, l ∈ L.clause ↔ l ∈ A ∧ isExistVar Φ l.var = true) ∧
    ∀ u, isUnivVar Φ u = true →
      ∃ M, lookupMap L.maps u = some M ∧
        M = { lead := lineIdx
              instrs := [(lineIdx, .leaf (if memLit { var := u, pol := true } A then .zero
                                          else if memLit { var := u, pol := false } A then .one
                                          else .undef))] }

def MResResolveStep (Φ : PrenexQBF) (lineIdx : Nat)
    (L0 L1 L : MResLine) (x : Nat) : Prop :=
  0 < lineIdx ∧
  isExistVar Φ x = true ∧
  { var := x, pol := true } ∈ L0.clause ∧
  { var := x, pol := false } ∈ L1.clause ∧
  ValidExClause Φ L.clause ∧
  (∀ l, l ∈ L.clause ↔
    (l ∈ L0.clause ∧ l ≠ { var := x, pol := true }) ∨
    (l ∈ L1.clause ∧ l ≠ { var := x, pol := false })) ∧
  ∀ u, isUnivVar Φ u = true →
    ∃ M0 M1 M,
      lookupMap L0.maps u = some M0 ∧
      lookupMap L1.maps u = some M1 ∧
      lookupMap L.maps u = some M ∧
      ValidMergeMap Φ u M ∧
      ((isTrivialMergeMap M0 = true ∧ M = M1) ∨
       (isTrivialMergeMap M1 = true ∧ M = M0) ∨
       (MergeMapIso M0 M1 ∧ M = M0) ∨
       (x < u ∧ MergeConsistent M0 M1 ∧
        M.lead = lineIdx ∧
        (∀ p, p ∈ M.instrs ↔
          p = (lineIdx, .branch x M0.lead M1.lead) ∨ p ∈ M0.instrs ∨ p ∈ M1.instrs)))

def nthMResLine : List MResLine → Nat → Option MResLine
  | [], _ => none
  | l :: _, 0 => some l
  | _ :: ls, k + 1 => nthMResLine ls k

def ValidMResPrefix (Φ : PrenexQBF) : List MResLine → List MResLine → Nat → Prop
  | _, [], _ => True
  | acc, L :: rest, idx =>
    (MResAxiomLine Φ idx L ∨
     ∃ a b x La Lb,
       a + 1 < idx ∧ b + 1 < idx ∧
       nthMResLine acc a = some La ∧
       nthMResLine acc b = some Lb ∧
       MResResolveStep Φ idx La Lb L x) ∧
    ValidMResPrefix Φ (acc ++ [L]) rest (idx + 1)

def mResSize (lines : List MResLine) : Nat := lines.length

def ValidMResRefutation (Φ : PrenexQBF) (lines : List MResLine) : Prop :=
  ValidMResPrefix Φ [] lines 1 ∧
  ∃ L_last, nthMResLine lines (lines.length - 1) = some L_last ∧
    0 < lines.length ∧ L_last.clause = []

-- =========================================================================
-- 2. Long-Distance Q-Resolution (`LD-Q-Res`, Balabanov-Jiang 2012)
-- =========================================================================

inductive LDLitKind : Type
  | pos | neg | merged
  deriving DecidableEq

structure LDLit : Type where
  var : Nat
  kind : LDLitKind
  deriving DecidableEq

abbrev LDClause := List LDLit

def ValidLDClause (Φ : PrenexQBF) (C : LDClause) : Prop :=
  (∀ l ∈ C, l.var < Φ.qPrefix.length) ∧
  (∀ l ∈ C, isExistVar Φ l.var = true → l.kind ≠ .merged) ∧
  (∀ l1 ∈ C, ∀ l2 ∈ C, l1.var = l2.var → l1 = l2)

inductive LDQResStep : Type
  | axiomStep (A : List Lit) (C : LDClause)
  | redStep (prev u : Nat) (C : LDClause)
  | resStep (p1 p2 x : Nat) (C : LDClause)
  deriving DecidableEq

def ldStepClause : LDQResStep → LDClause
  | .axiomStep _ C => C
  | .redStep _ _ C => C
  | .resStep _ _ _ C => C

def nthLDStep : List LDQResStep → Nat → Option LDQResStep
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, k + 1 => nthLDStep ss k

def toLDLit (l : Lit) : LDLit :=
  { var := l.var, kind := if l.pol then .pos else .neg }

def ValidLDStep (Φ : PrenexQBF) (prevs : List LDQResStep) : LDQResStep → Prop
  | .axiomStep A C =>
    A ∈ Φ.clauses ∧
    ValidLDClause Φ C ∧
    (∀ l, l ∈ C ↔ ∃ l0 ∈ A, l = toLDLit l0)
  | .redStep prev u C =>
    isUnivVar Φ u = true ∧
    ∃ sp, prev < prevs.length ∧ nthLDStep prevs prev = some sp ∧
      ValidLDClause Φ C ∧
      (∀ l ∈ ldStepClause sp, isExistVar Φ l.var = true → l.var < u) ∧
      (∀ l, l ∈ C ↔ l ∈ ldStepClause sp ∧ l.var ≠ u)
  | .resStep p1 p2 x C =>
    isExistVar Φ x = true ∧
    ∃ s1 s2,
      p1 < prevs.length ∧ p2 < prevs.length ∧
      nthLDStep prevs p1 = some s1 ∧ nthLDStep prevs p2 = some s2 ∧
      let C1 := ldStepClause s1
      let C2 := ldStepClause s2
      { var := x, kind := .pos } ∈ C1 ∧
      { var := x, kind := .neg } ∈ C2 ∧
      ValidLDClause Φ C ∧
      (∀ l1 ∈ C1, ∀ l2 ∈ C2, l1.var = l2.var → l1.var ≠ x →
        isExistVar Φ l1.var = true → l1 = l2) ∧
      (∀ l1 ∈ C1, ∀ l2 ∈ C2, l1.var = l2.var →
        isUnivVar Φ l1.var = true → l1.var < x →
        l1 = l2 ∧ l1.kind ≠ .merged) ∧
      (∀ l, l ∈ C ↔
        (isExistVar Φ l.var = true ∧ l.var ≠ x ∧ (l ∈ C1 ∨ l ∈ C2)) ∨
        (isUnivVar Φ l.var = true ∧
          ((l ∈ C1 ∧ ∀ l2 ∈ C2, l2.var ≠ l.var) ∨
           (l ∈ C2 ∧ ∀ l1 ∈ C1, l1.var ≠ l.var) ∨
           (∃ l1 ∈ C1, ∃ l2 ∈ C2, l1.var = l.var ∧ l2.var = l.var ∧
             ((l1 = l2 ∧ l = l1) ∨
              (x < l.var ∧ (l1 ≠ l2 ∨ l1.kind = .merged ∨ l2.kind = .merged) ∧
               l.kind = .merged))))))

def ValidLDQResPrefix (Φ : PrenexQBF) : List LDQResStep → List LDQResStep → Prop
  | _, [] => True
  | acc, s :: rest => ValidLDStep Φ acc s ∧ ValidLDQResPrefix Φ (acc ++ [s]) rest

def ValidLDQResRefutation (Φ : PrenexQBF) (steps : List LDQResStep) : Prop :=
  ValidLDQResPrefix Φ [] steps ∧
  ∃ s_last, 0 < steps.length ∧ nthLDStep steps (steps.length - 1) = some s_last ∧
    ldStepClause s_last = []

-- =========================================================================
-- 3. Instantiation-Resolution-Merge (`IRM-calc`, Beyersdorff-Chew-Janota 2019)
-- =========================================================================

inductive AnnSlot : Type
  | undef | zero | one | star
  deriving DecidableEq

structure AnnLit : Type where
  var : Nat
  pol : Bool
  ann : List AnnSlot
  deriving DecidableEq

abbrev AnnClause := List AnnLit

def slotAt : List AnnSlot → Nat → AnnSlot
  | [], _ => .undef
  | s :: _, 0 => s
  | _ :: ss, k + 1 => slotAt ss k

def mkAnnAux (n : Nat) (f : Nat → AnnSlot) : Nat → List AnnSlot
  | 0 => []
  | k + 1 => f (n - (k + 1)) :: mkAnnAux n f k

def mkAnn (n : Nat) (f : Nat → AnnSlot) : List AnnSlot :=
  mkAnnAux n f n

def restAnn (Φ : PrenexQBF) (x : Nat) (τ : List AnnSlot) : List AnnSlot :=
  mkAnn Φ.qPrefix.length (fun u =>
    if decide (u < x) && isUnivVar Φ u then slotAt τ u else .undef)

def completeAnn (Φ : PrenexQBF) (x : Nat) (ξ τ : List AnnSlot) : List AnnSlot :=
  mkAnn Φ.qPrefix.length (fun u =>
    if decide (u < x) && isUnivVar Φ u then
      match slotAt ξ u with
      | .undef => slotAt τ u
      | v => v
    else .undef)

def unionAnn (Φ : PrenexQBF) (τ ξ : List AnnSlot) : List AnnSlot :=
  mkAnn Φ.qPrefix.length (fun u =>
    match slotAt τ u with
    | .undef => slotAt ξ u
    | v => v)

def mergeAnns (Φ : PrenexQBF) (μ σ : List AnnSlot) : List AnnSlot :=
  mkAnn Φ.qPrefix.length (fun u =>
    match slotAt μ u, slotAt σ u with
    | .undef, _ => .undef
    | _, .undef => .undef
    | a, b => if a = b then a else .star)

def instAnnLit (Φ : PrenexQBF) (τ : List AnnSlot) (l : AnnLit) : AnnLit :=
  { var := l.var, pol := l.pol, ann := completeAnn Φ l.var l.ann τ }

def ValidAnn (Φ : PrenexQBF) (x : Nat) (ann : List AnnSlot) : Prop :=
  ann.length = Φ.qPrefix.length ∧
  ∀ u, slotAt ann u ≠ .undef → isUnivVar Φ u = true ∧ u < x

def ValidAnnClause (Φ : PrenexQBF) (C : AnnClause) : Prop :=
  ∀ l ∈ C, isExistVar Φ l.var = true ∧ ValidAnn Φ l.var l.ann

def IsOrdUnivAssign (Φ : PrenexQBF) (τ : List AnnSlot) : Prop :=
  τ.length = Φ.qPrefix.length ∧
  ∀ u, slotAt τ u ≠ .undef → isUnivVar Φ u = true ∧ slotAt τ u ≠ .star

def DisjointAnns (n : Nat) (a b : List AnnSlot) : Prop :=
  ∀ u, u < n → slotAt a u = .undef ∨ slotAt b u = .undef

def SameDomainAnns (n : Nat) (a b : List AnnSlot) : Prop :=
  ∀ u, u < n → (slotAt a u = .undef ↔ slotAt b u = .undef)

inductive IRMStep : Type
  | axiomStep (A : List Lit) (C : AnnClause)
  | instStep (prev : Nat) (τ : List AnnSlot) (C : AnnClause)
  | resStep (p1 p2 x : Nat) (τ ξ σ : List AnnSlot) (C : AnnClause)
  | mergeStep (prev x : Nat) (pol : Bool) (μ σ : List AnnSlot) (C : AnnClause)
  deriving DecidableEq

def irmStepClause : IRMStep → AnnClause
  | .axiomStep _ C => C
  | .instStep _ _ C => C
  | .resStep _ _ _ _ _ _ C => C
  | .mergeStep _ _ _ _ _ C => C

def nthIRMStep : List IRMStep → Nat → Option IRMStep
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, k + 1 => nthIRMStep ss k

def ValidIRMStep (Φ : PrenexQBF) (prevs : List IRMStep) : IRMStep → Prop
  | .axiomStep A C =>
    A ∈ Φ.clauses ∧
    ValidAnnClause Φ C ∧
    let τ := mkAnn Φ.qPrefix.length (fun u =>
      if isUnivVar Φ u then
        if memLit { var := u, pol := true } A then .zero
        else if memLit { var := u, pol := false } A then .one
        else .undef
      else .undef)
    (∀ a, a ∈ C ↔ ∃ l ∈ A, isExistVar Φ l.var = true ∧
      a = { var := l.var, pol := l.pol, ann := restAnn Φ l.var τ })
  | .instStep prev τ C =>
    IsOrdUnivAssign Φ τ ∧
    ∃ sp, prev < prevs.length ∧ nthIRMStep prevs prev = some sp ∧
      ValidAnnClause Φ C ∧
      (∀ a, a ∈ C ↔ ∃ l ∈ irmStepClause sp, a = instAnnLit Φ τ l)
  | .resStep p1 p2 x τ ξ σ C =>
    isExistVar Φ x = true ∧
    IsOrdUnivAssign Φ τ ∧
    ξ.length = Φ.qPrefix.length ∧ σ.length = Φ.qPrefix.length ∧
    DisjointAnns Φ.qPrefix.length τ ξ ∧
    DisjointAnns Φ.qPrefix.length τ σ ∧
    DisjointAnns Φ.qPrefix.length ξ σ ∧
    ∃ s1 s2,
      p1 < prevs.length ∧ p2 < prevs.length ∧
      nthIRMStep prevs p1 = some s1 ∧ nthIRMStep prevs p2 = some s2 ∧
      let lPos : AnnLit := { var := x, pol := true, ann := unionAnn Φ τ ξ }
      let lNeg : AnnLit := { var := x, pol := false, ann := unionAnn Φ τ σ }
      lPos ∈ irmStepClause s1 ∧
      lNeg ∈ irmStepClause s2 ∧
      ValidAnnClause Φ C ∧
      (∀ a, a ∈ C ↔
        (∃ l1 ∈ irmStepClause s1, l1 ≠ lPos ∧ a = instAnnLit Φ σ l1) ∨
        (∃ l2 ∈ irmStepClause s2, l2 ≠ lNeg ∧ a = instAnnLit Φ ξ l2))
  | .mergeStep prev x pol μ σ C =>
    isExistVar Φ x = true ∧
    μ.length = Φ.qPrefix.length ∧ σ.length = Φ.qPrefix.length ∧
    SameDomainAnns Φ.qPrefix.length μ σ ∧
    ∃ sp, prev < prevs.length ∧ nthIRMStep prevs prev = some sp ∧
      let l1 : AnnLit := { var := x, pol := pol, ann := μ }
      let l2 : AnnLit := { var := x, pol := pol, ann := σ }
      let lm : AnnLit := { var := x, pol := pol, ann := mergeAnns Φ μ σ }
      l1 ∈ irmStepClause sp ∧
      l2 ∈ irmStepClause sp ∧
      ValidAnnClause Φ C ∧
      (∀ a, a ∈ C ↔ a = lm ∨ (a ∈ irmStepClause sp ∧ a ≠ l1 ∧ a ≠ l2))

def ValidIRMPrefix (Φ : PrenexQBF) : List IRMStep → List IRMStep → Prop
  | _, [] => True
  | acc, s :: rest => ValidIRMStep Φ acc s ∧ ValidIRMPrefix Φ (acc ++ [s]) rest

def ValidIRMRefutation (Φ : PrenexQBF) (steps : List IRMStep) : Prop :=
  ValidIRMPrefix Φ [] steps ∧
  ∃ s_last, 0 < steps.length ∧ nthIRMStep steps (steps.length - 1) = some s_last ∧
    irmStepClause s_last = []

-- =========================================================================
-- 4. Prefix-Free Binary Encodings for Formulas & Proofs
-- =========================================================================

def encodeLitPF (l : Lit) : List Bool :=
  encodePairPF encodeNatPF encodeBoolPF (l.var, l.pol)

theorem prefixInj_encodeLitPF : PrefixInj encodeLitPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeBoolPF
    (a.var, a.pol) (b.var, b.pol) r1 r2 h
  cases a; cases b
  dsimp at res
  have hv := congrArg Prod.fst res.1
  have hp := congrArg Prod.snd res.1
  dsimp at hv hp
  subst hv; subst hp
  exact ⟨rfl, res.2⟩

def encodePrenexQBFPF (Φ : PrenexQBF) : List Bool :=
  encodePairPF (encodeListPF encodeBoolPF) (encodeListPF (encodeListPF encodeLitPF))
    (Φ.qPrefix, Φ.clauses)

theorem prefixInj_encodePrenexQBFPF : PrefixInj encodePrenexQBFPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF
    (prefixInj_encodeListPF prefixInj_encodeBoolPF)
    (prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeLitPF))
    (a.qPrefix, a.clauses) (b.qPrefix, b.clauses) r1 r2 h
  cases a; cases b
  dsimp at res
  have h1 := congrArg Prod.fst res.1
  have h2 := congrArg Prod.snd res.1
  dsimp at h1 h2
  subst h1; subst h2
  exact ⟨rfl, res.2⟩

def encodeMergeLeafPF : MergeLeaf → List Bool
  | .undef => [false, false]
  | .zero => [false, true]
  | .one => [true]

theorem prefixInj_encodeMergeLeafPF : PrefixInj encodeMergeLeafPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeMergeLeafPF] at h
  · injection h with _ h1; injection h1 with _ hr; exact ⟨rfl, hr⟩
  · injection h with _ h1; cases h1
  · cases h
  · injection h with _ h1; cases h1
  · injection h with _ h1; injection h1 with _ hr; exact ⟨rfl, hr⟩
  · cases h
  · cases h
  · cases h
  · injection h with _ hr; exact ⟨rfl, hr⟩

def encodeMergeInstrPF : MergeInstr → List Bool
  | .leaf b => false :: encodeMergeLeafPF b
  | .branch x j k => true :: (encodeNatPF x ++ encodeNatPF j ++ encodeNatPF k)

theorem prefixInj_encodeMergeInstrPF : PrefixInj encodeMergeInstrPF := by
  intro a b r1 r2 h
  cases a <;> cases b <;> dsimp [encodeMergeInstrPF] at h
  · injection h with _ h1
    have rb := prefixInj_encodeMergeLeafPF _ _ r1 r2 h1
    rw [rb.1]; exact ⟨rfl, rb.2⟩
  · cases h
  · cases h
  · injection h with _ h1
    rw [append_assoc_local, append_assoc_local, append_assoc_local, append_assoc_local] at h1
    have rx := prefixInj_encodeNatPF _ _ _ _ h1
    have rj := prefixInj_encodeNatPF _ _ _ _ rx.2
    have rk := prefixInj_encodeNatPF _ _ r1 r2 rj.2
    rw [rx.1, rj.1, rk.1]; exact ⟨rfl, rk.2⟩

def encodeMergeMapPF (M : MergeMap) : List Bool :=
  encodePairPF encodeNatPF (encodeListPF (encodePairPF encodeNatPF encodeMergeInstrPF))
    (M.lead, M.instrs)

theorem prefixInj_encodeMergeMapPF : PrefixInj encodeMergeMapPF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF prefixInj_encodeNatPF
    (prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeMergeInstrPF))
    (a.lead, a.instrs) (b.lead, b.instrs) r1 r2 h
  cases a; cases b
  dsimp at res
  have h1 := congrArg Prod.fst res.1
  have h2 := congrArg Prod.snd res.1
  dsimp at h1 h2
  subst h1; subst h2
  exact ⟨rfl, res.2⟩

def encodeMResLinePF (L : MResLine) : List Bool :=
  encodePairPF (encodeListPF encodeLitPF)
    (encodeListPF (encodePairPF encodeNatPF encodeMergeMapPF))
    (L.clause, L.maps)

theorem prefixInj_encodeMResLinePF : PrefixInj encodeMResLinePF := by
  intro a b r1 r2 h
  have res := prefixInj_encodePairPF (prefixInj_encodeListPF prefixInj_encodeLitPF)
    (prefixInj_encodeListPF (prefixInj_encodePairPF prefixInj_encodeNatPF prefixInj_encodeMergeMapPF))
    (a.clause, a.maps) (b.clause, b.maps) r1 r2 h
  cases a; cases b
  dsimp at res
  have h1 := congrArg Prod.fst res.1
  have h2 := congrArg Prod.snd res.1
  dsimp at h1 h2
  subst h1; subst h2
  exact ⟨rfl, res.2⟩

def encodeMResRefutationPF : List MResLine → List Bool :=
  encodeListPF encodeMResLinePF

theorem encodeMResRefutationPF_injective :
    ∀ p1 p2, encodeMResRefutationPF p1 = encodeMResRefutationPF p2 → p1 = p2 :=
  inj_of_prefixInj (prefixInj_encodeListPF prefixInj_encodeMResLinePF)

def encodeLDLitKindPF : LDLitKind → List Bool
  | .pos => [false, false]
  | .neg => [false, true]
  | .merged => [true]

def encodeLDLitPF (l : LDLit) : List Bool :=
  encodePairPF encodeNatPF encodeLDLitKindPF (l.var, l.kind)

def encodeLDQResStepPF : LDQResStep → List Bool
  | .axiomStep A C =>
    false :: false :: (encodeListPF encodeLitPF A ++ encodeListPF encodeLDLitPF C)
  | .redStep prev u C =>
    false :: true :: (encodeNatPF prev ++ encodeNatPF u ++ encodeListPF encodeLDLitPF C)
  | .resStep p1 p2 x C =>
    true :: (encodeNatPF p1 ++ encodeNatPF p2 ++ encodeNatPF x ++ encodeListPF encodeLDLitPF C)

def encodeAnnSlotPF : AnnSlot → List Bool
  | .undef => [false, false]
  | .zero => [false, true]
  | .one => [true, false]
  | .star => [true, true]

def encodeAnnLitPF (l : AnnLit) : List Bool :=
  encodeNatPF l.var ++ encodeBoolPF l.pol ++ encodeListPF encodeAnnSlotPF l.ann

def encodeIRMStepPF : IRMStep → List Bool
  | .axiomStep A C =>
    false :: false :: (encodeListPF encodeLitPF A ++ encodeListPF encodeAnnLitPF C)
  | .instStep prev τ C =>
    false :: true :: (encodeNatPF prev ++ encodeListPF encodeAnnSlotPF τ ++ encodeListPF encodeAnnLitPF C)
  | .resStep p1 p2 x τ ξ σ C =>
    true :: false ::
      (encodeNatPF p1 ++ encodeNatPF p2 ++ encodeNatPF x ++
       encodeListPF encodeAnnSlotPF τ ++ encodeListPF encodeAnnSlotPF ξ ++
       encodeListPF encodeAnnSlotPF σ ++ encodeListPF encodeAnnLitPF C)
  | .mergeStep prev x pol μ σ C =>
    true :: true ::
      (encodeNatPF prev ++ encodeNatPF x ++ encodeBoolPF pol ++
       encodeListPF encodeAnnSlotPF μ ++ encodeListPF encodeAnnSlotPF σ ++
       encodeListPF encodeAnnLitPF C)

-- =========================================================================
-- 5. Open Question SE1055: Simulation of LD-Q-Res and IRM by M-Res
-- =========================================================================

/--
`M-Res` simulates `LD-Q-Res` (Cook-Reckhow simulation: computable transformation
with at most polynomial size blow-up; Mahajan-Sood 2024 Definition 2.2 & Section 5).
-/
def MResSimulatesLDQRes : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ (Φ : PrenexQBF) (pi_ld : List LDQResStep),
    ValidPrenexQBF Φ →
    ValidLDQResRefutation Φ pi_ld →
    let inp := encodePairPF encodePrenexQBFPF (encodeListPF encodeLDQResStepPF) (Φ, pi_ld)
    ∃ (fuel : Nat) (out : List Bool) (pi_m : List MResLine),
      runDetOut tm inp fuel = some out ∧
      out = encodeMResRefutationPF pi_m ∧
      ValidMResRefutation Φ pi_m ∧
      mResSize pi_m ≤ c * (pi_ld.length ^ d + 1)

/--
`M-Res` simulates `IRM` (computable transformation with polynomial size blow-up).
-/
def MResSimulatesIRM : Prop :=
  ∃ (tm : DetOutTM) (c d : Nat), ∀ (Φ : PrenexQBF) (pi_irm : List IRMStep),
    ValidPrenexQBF Φ →
    ValidIRMRefutation Φ pi_irm →
    let inp := encodePairPF encodePrenexQBFPF (encodeListPF encodeIRMStepPF) (Φ, pi_irm)
    ∃ (fuel : Nat) (out : List Bool) (pi_m : List MResLine),
      runDetOut tm inp fuel = some out ∧
      out = encodeMResRefutationPF pi_m ∧
      ValidMResRefutation Φ pi_m ∧
      mResSize pi_m ≤ c * (pi_irm.length ^ d + 1)

/--
Open Problem SE1055 (`arXiv:2205.13428v5`, Section 5):
"it remains open whether M-Res can actually simulate LD-Q-Res or even IRM."
-/
def SE1055_MResSimulatesLDQResAndIRM : Prop :=
  MResSimulatesLDQRes ∧ MResSimulatesIRM

-- =========================================================================
-- 6. Non-Vacuity and Soundness Sanity Checks
-- =========================================================================

/-- False QBF `∃ x0, ∀ u1. (x0 ∨ u1) ∧ (¬x0 ∨ ¬u1)` (`[true, false]`). -/
def falseExUnivQBF : PrenexQBF :=
  { qPrefix := [true, false]
    clauses :=
      [ [{ var := 0, pol := true }, { var := 1, pol := true }]
      , [{ var := 0, pol := false }, { var := 1, pol := false }] ] }

theorem slotAt_two_undef : ∀ u : Nat, slotAt [.undef, .undef] u = .undef
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem mem_append_or_local {α : Type} {x : α} :
    ∀ xs ys : List α, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | y :: ys, zs, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ ht =>
      cases mem_append_or_local ys zs ht with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem sanity_falseExUniv_valid : ValidPrenexQBF falseExUnivQBF := by
  intro C hC
  dsimp [falseExUnivQBF] at hC
  cases hC with
  | head =>
    constructor
    · intro l hl
      cases hl with
      | head => decide
      | tail _ hl2 => cases hl2 with | head => decide | tail _ h3 => cases h3
    · intro l1 h1 l2 h2 heq
      cases h1 with
      | head => cases h2 with | head => rfl | tail _ h2b => cases h2b with | head => cases heq | tail _ h3 => cases h3
      | tail _ h1b => cases h1b with
        | head => cases h2 with | head => cases heq | tail _ h2b => cases h2b with | head => rfl | tail _ h3 => cases h3
        | tail _ h3 => cases h3
  | tail _ hC2 =>
    cases hC2 with
    | head =>
      constructor
      · intro l hl
        cases hl with
        | head => decide
        | tail _ hl2 => cases hl2 with | head => decide | tail _ h3 => cases h3
      · intro l1 h1 l2 h2 heq
        cases h1 with
        | head => cases h2 with | head => rfl | tail _ h2b => cases h2b with | head => cases heq | tail _ h3 => cases h3
        | tail _ h1b => cases h1b with
          | head => cases h2 with | head => cases heq | tail _ h2b => cases h2b with | head => rfl | tail _ h3 => cases h3
          | tail _ h3 => cases h3
    | tail _ h3 => cases h3

/-- Short `M-Res` refutation of `falseExUnivQBF`. -/
def falseExUnivMResProof : List MResLine :=
  [ { clause := [{ var := 0, pol := true }]
      maps := [(1, { lead := 1, instrs := [(1, .leaf .zero)] })] }
  , { clause := [{ var := 0, pol := false }]
      maps := [(1, { lead := 2, instrs := [(2, .leaf .one)] })] }
  , { clause := []
      maps := [(1, { lead := 3, instrs := [(3, .branch 0 1 2), (1, .leaf .zero), (2, .leaf .one)] })] } ]

theorem falseExUniv_univ_eq_one (u : Nat) (hu : isUnivVar falseExUnivQBF u = true) : u = 1 := by
  dsimp [isUnivVar, falseExUnivQBF, nthBool] at hu
  cases u with
  | zero => cases hu
  | succ u1 =>
    cases u1 with
    | zero => rfl
    | succ _ => cases hu

theorem sanity_mres_refutes_falseExUniv :
    ValidMResRefutation falseExUnivQBF falseExUnivMResProof := by
  refine ⟨?_, ?_⟩
  · refine ⟨Or.inl ⟨by decide, ⟨[{ var := 0, pol := true }, { var := 1, pol := true }], List.Mem.head _, ?_, ?_, ?_⟩⟩, ?_⟩
    · refine ⟨(fun l hl => by cases hl with | head => rfl | tail _ h => cases h),
        (fun l1 h1 l2 h2 _ => by cases h1 with | head => (cases h2 with | head => rfl | tail _ h => cases h) | tail _ h => cases h)⟩
    · intro l; constructor
      · intro hl; cases hl with | head => exact ⟨List.Mem.head _, rfl⟩ | tail _ h => cases h
      · rintro ⟨hlA, hex⟩
        cases hlA with
        | head => exact List.Mem.head _
        | tail _ h => cases h with | head => cases hex | tail _ h2 => cases h2
    · intro u hu
      have hu1 := falseExUniv_univ_eq_one u hu
      subst hu1
      exact ⟨{ lead := 1, instrs := [(1, .leaf .zero)] }, rfl, rfl⟩
    · refine ⟨Or.inl ⟨by decide, ⟨[{ var := 0, pol := false }, { var := 1, pol := false }], List.Mem.tail _ (List.Mem.head _), ?_, ?_, ?_⟩⟩, ?_⟩
      · refine ⟨(fun l hl => by cases hl with | head => rfl | tail _ h => cases h),
          (fun l1 h1 l2 h2 _ => by cases h1 with | head => (cases h2 with | head => rfl | tail _ h => cases h) | tail _ h => cases h)⟩
      · intro l; constructor
        · intro hl; cases hl with | head => exact ⟨List.Mem.head _, rfl⟩ | tail _ h => cases h
        · rintro ⟨hlA, hex⟩
          cases hlA with
          | head => exact List.Mem.head _
          | tail _ h => cases h with | head => cases hex | tail _ h2 => cases h2
      · intro u hu
        have hu1 := falseExUniv_univ_eq_one u hu
        subst hu1
        exact ⟨{ lead := 2, instrs := [(2, .leaf .one)] }, rfl, rfl⟩
      · refine ⟨Or.inr ⟨0, 1, 0, _, _, by decide, by decide, rfl, rfl, ?_⟩, trivial⟩
        refine ⟨by decide, rfl, List.Mem.head _, List.Mem.head _, ⟨(fun _ h => by cases h), (fun _ h _ _ _ => by cases h)⟩, ?_, ?_⟩
        · intro l; constructor
          · intro hl; cases hl
          · intro h; cases h with
            | inl ha => exact False.elim (ha.2 (by cases ha.1 with | head => rfl | tail _ ht => cases ht))
            | inr hb => exact False.elim (hb.2 (by cases hb.1 with | head => rfl | tail _ ht => cases ht))
        · intro u hu
          have hu1 := falseExUniv_univ_eq_one u hu
          subst hu1
          refine ⟨{ lead := 1, instrs := [(1, .leaf .zero)] },
                  { lead := 2, instrs := [(2, .leaf .one)] },
                  { lead := 3, instrs := [(3, .branch 0 1 2), (1, .leaf .zero), (2, .leaf .one)] },
                  rfl, rfl, rfl, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
          · refine ⟨rfl, rfl, ?_⟩
            intro i inst hi
            cases hi with
            | head => exact ⟨by decide, rfl, by decide, by decide, by decide, rfl, rfl⟩
            | tail _ hi2 => cases hi2 with
              | head => exact ⟨by decide, trivial⟩
              | tail _ hi3 => cases hi3 with | head => exact ⟨by decide, trivial⟩ | tail _ h => cases h
          · refine ⟨by decide, ?_, rfl, ?_⟩
            · intro i inst1 inst2 h1 h2
              have hi1 : i = 1 := by cases h1 with | head => rfl | tail _ ht => cases ht
              have hi2 : i = 2 := by cases h2 with | head => rfl | tail _ ht => cases ht
              cases hi1.symm.trans hi2
            · intro p; constructor
              · intro hp
                cases hp with
                | head => exact Or.inl rfl
                | tail _ hp2 => cases hp2 with
                  | head => exact Or.inr (Or.inl (List.Mem.head _))
                  | tail _ hp3 => cases hp3 with | head => exact Or.inr (Or.inr (List.Mem.head _)) | tail _ h => cases h
              · intro hp
                cases hp with
                | inl heq => rw [heq]; exact List.Mem.head _
                | inr hr => cases hr with
                  | inl h0 => cases h0 with | head => exact List.Mem.tail _ (List.Mem.head _) | tail _ ht => cases ht
                  | inr h1 => cases h1 with | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)) | tail _ ht => cases ht
  · exact ⟨_, rfl, by decide, rfl⟩

/-- Short `LD-Q-Res` refutation of `falseExUnivQBF`. -/
def falseExUnivLDProof : List LDQResStep :=
  [ .axiomStep [{ var := 0, pol := true }, { var := 1, pol := true }]
               [{ var := 0, kind := .pos }, { var := 1, kind := .pos }]
  , .axiomStep [{ var := 0, pol := false }, { var := 1, pol := false }]
               [{ var := 0, kind := .neg }, { var := 1, kind := .neg }]
  , .redStep 0 1 [{ var := 0, kind := .pos }]
  , .redStep 1 1 [{ var := 0, kind := .neg }]
  , .resStep 2 3 0 [] ]

theorem sanity_ldqres_refutes_falseExUniv :
    ValidLDQResRefutation falseExUnivQBF falseExUnivLDProof := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨List.Mem.head _, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro l hl; cases hl with | head => decide | tail _ ht => cases ht with | head => decide | tail _ h => cases h
    · intro l hl hex; cases hl with | head => intro hk; cases hk | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
    · intro l1 h1 l2 h2 heq; cases h1 with
      | head => (cases h2 with | head => rfl | tail _ ht => cases ht with | head => cases heq | tail _ h => cases h)
      | tail _ ht => (cases ht with | head => (cases h2 with | head => cases heq | tail _ h2b => cases h2b with | head => rfl | tail _ h => cases h) | tail _ h => cases h)
    · intro l; constructor
      · intro hl; cases hl with
        | head => exact ⟨{ var := 0, pol := true }, List.Mem.head _, rfl⟩
        | tail _ ht => cases ht with | head => exact ⟨{ var := 1, pol := true }, List.Mem.tail _ (List.Mem.head _), rfl⟩ | tail _ h => cases h
      · rintro ⟨l0, hl0, heq⟩; subst heq
        cases hl0 with
        | head => exact List.Mem.head _
        | tail _ ht => cases ht with | head => exact List.Mem.tail _ (List.Mem.head _) | tail _ h => cases h
    · refine ⟨⟨List.Mem.tail _ (List.Mem.head _), ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro l hl; cases hl with | head => decide | tail _ ht => cases ht with | head => decide | tail _ h => cases h
      · intro l hl hex; cases hl with | head => intro hk; cases hk | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
      · intro l1 h1 l2 h2 heq; cases h1 with
        | head => (cases h2 with | head => rfl | tail _ ht => cases ht with | head => cases heq | tail _ h => cases h)
        | tail _ ht => (cases ht with | head => (cases h2 with | head => cases heq | tail _ h2b => cases h2b with | head => rfl | tail _ h => cases h) | tail _ h => cases h)
      · intro l; constructor
        · intro hl; cases hl with
          | head => exact ⟨{ var := 0, pol := false }, List.Mem.head _, rfl⟩
          | tail _ ht => cases ht with | head => exact ⟨{ var := 1, pol := false }, List.Mem.tail _ (List.Mem.head _), rfl⟩ | tail _ h => cases h
        · rintro ⟨l0, hl0, heq⟩; subst heq
          cases hl0 with
          | head => exact List.Mem.head _
          | tail _ ht => cases ht with | head => exact List.Mem.tail _ (List.Mem.head _) | tail _ h => cases h
      · refine ⟨⟨rfl, _, by decide, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · intro l hl; cases hl with | head => decide | tail _ h => cases h
        · intro l hl _; cases hl with | head => intro hk; cases hk | tail _ h => cases h
        · intro l1 h1 l2 h2 _; cases h1 with | head => (cases h2 with | head => rfl | tail _ h => cases h) | tail _ h => cases h
        · intro l hl hex; cases hl with | head => decide | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
        · intro l; constructor
          · intro hl; cases hl with | head => exact ⟨List.Mem.head _, by decide⟩ | tail _ h => cases h
          · rintro ⟨hl, hne⟩; cases hl with | head => exact List.Mem.head _ | tail _ ht => cases ht with | head => exact absurd rfl hne | tail _ h => cases h
        · refine ⟨⟨rfl, _, by decide, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
          · intro l hl; cases hl with | head => decide | tail _ h => cases h
          · intro l hl _; cases hl with | head => intro hk; cases hk | tail _ h => cases h
          · intro l1 h1 l2 h2 _; cases h1 with | head => (cases h2 with | head => rfl | tail _ h => cases h) | tail _ h => cases h
          · intro l hl hex; cases hl with | head => decide | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
          · intro l; constructor
            · intro hl; cases hl with | head => exact ⟨List.Mem.head _, by decide⟩ | tail _ h => cases h
            · rintro ⟨hl, hne⟩; cases hl with | head => exact List.Mem.head _ | tail _ ht => cases ht with | head => exact absurd rfl hne | tail _ h => cases h
          · refine ⟨⟨rfl, _, _, by decide, by decide, rfl, rfl, ?_⟩, trivial⟩
            dsimp only
            refine ⟨List.Mem.head _, List.Mem.head _,
              ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h _ _ _ => by cases h)⟩, ?_, ?_, ?_⟩
            · intro l1 h1 l2 h2 _ hne
              cases h1 with | head => (cases h2 with | head => exact absurd rfl hne | tail _ ht => cases ht) | tail _ ht => cases ht
            · intro l1 h1 l2 h2 _ huni
              cases h1 with | head => cases huni | tail _ ht => cases ht
            · intro l; constructor
              · intro hl; cases hl
              · intro h; cases h with
                | inl ha => rcases ha with ⟨_, hne, hl⟩; cases hl with
                  | inl h1 => cases h1 with | head => exact absurd rfl hne | tail _ ht => cases ht
                  | inr h2 => cases h2 with | head => exact absurd rfl hne | tail _ ht => cases ht
                | inr hb => rcases hb with ⟨huni, hrest⟩; cases hrest with
                  | inl h1 => cases h1.1 with | head => cases huni | tail _ ht => cases ht
                  | inr hr => cases hr with
                    | inl h2 => cases h2.1 with | head => cases huni | tail _ ht => cases ht
                    | inr h3 => rcases h3 with ⟨l1, hl1, _, _, heq1, _⟩; cases hl1 with
                      | head => rw [← heq1] at huni; cases huni
                      | tail _ ht => cases ht
  · exact ⟨_, by decide, rfl, rfl⟩

/-- Short `IRM` refutation of `falseExUnivQBF`. -/
def falseExUnivIRMProof : List IRMStep :=
  [ .axiomStep [{ var := 0, pol := true }, { var := 1, pol := true }]
               [{ var := 0, pol := true, ann := [.undef, .undef] }]
  , .axiomStep [{ var := 0, pol := false }, { var := 1, pol := false }]
               [{ var := 0, pol := false, ann := [.undef, .undef] }]
  , .resStep 0 1 0 [.undef, .undef] [.undef, .undef] [.undef, .undef] [] ]

theorem sanity_irm_refutes_falseExUniv :
    ValidIRMRefutation falseExUnivQBF falseExUnivIRMProof := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨List.Mem.head _, ?_, ?_⟩, ?_⟩
    · intro l hl; cases hl with
      | head => exact ⟨rfl, rfl, fun u hu => by rw [slotAt_two_undef] at hu; exact absurd rfl hu⟩
      | tail _ h => cases h
    · dsimp only
      intro a; constructor
      · intro ha; cases ha with | head => exact ⟨{ var := 0, pol := true }, List.Mem.head _, rfl, rfl⟩ | tail _ h => cases h
      · rintro ⟨l, hl, hex, heq⟩; subst heq
        cases hl with | head => exact List.Mem.head _ | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
    · refine ⟨⟨List.Mem.tail _ (List.Mem.head _), ?_, ?_⟩, ?_⟩
      · intro l hl; cases hl with
        | head => exact ⟨rfl, rfl, fun u hu => by rw [slotAt_two_undef] at hu; exact absurd rfl hu⟩
        | tail _ h => cases h
      · dsimp only
        intro a; constructor
        · intro ha; cases ha with | head => exact ⟨{ var := 0, pol := false }, List.Mem.head _, rfl, rfl⟩ | tail _ h => cases h
        · rintro ⟨l, hl, hex, heq⟩; subst heq
          cases hl with | head => exact List.Mem.head _ | tail _ ht => cases ht with | head => cases hex | tail _ h => cases h
      · refine ⟨⟨rfl, ⟨rfl, fun u hu => by rw [slotAt_two_undef] at hu; exact absurd rfl hu⟩,
          rfl, rfl,
          fun u _ => Or.inl (slotAt_two_undef u),
          fun u _ => Or.inl (slotAt_two_undef u),
          fun u _ => Or.inl (slotAt_two_undef u),
          _, _, by decide, by decide, rfl, rfl, ?_⟩, trivial⟩
        dsimp only
        refine ⟨List.Mem.head _, List.Mem.head _, ?_, ?_⟩
        · intro _ h; cases h
        · intro a; constructor
          · intro ha; cases ha
          · intro h; cases h with
            | inl ha => rcases ha with ⟨l1, hl1, hne, _⟩; cases hl1 with | head => exact absurd rfl hne | tail _ ht => cases ht
            | inr hb => rcases hb with ⟨l2, hl2, hne, _⟩; cases hl2 with | head => exact absurd rfl hne | tail _ ht => cases ht
  · exact ⟨_, by decide, rfl, rfl⟩

/-- Soundness sanity check: true QBF `∃ x0. (x0)` cannot be refuted in `M-Res`. -/
def trueUnitQBF : PrenexQBF :=
  { qPrefix := [true]
    clauses := [[{ var := 0, pol := true }]] }

theorem nthMResLine_mem :
    ∀ (xs : List MResLine) (k : Nat) (x0 : MResLine), nthMResLine xs k = some x0 → x0 ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by dsimp [nthMResLine] at h; injection h with h'; rw [h']; exact List.Mem.head _
  | _ :: ys, k + 1, x0, h => List.Mem.tail _ (nthMResLine_mem ys k x0 h)

theorem mres_prefix_preserves_pos0 :
    ∀ (lines acc : List MResLine) (idx : Nat),
      (∀ L ∈ acc, { var := 0, pol := true } ∈ L.clause ∧ ValidExClause trueUnitQBF L.clause) →
      ValidMResPrefix trueUnitQBF acc lines idx →
      ∀ L ∈ lines, { var := 0, pol := true } ∈ L.clause
  | [], _, _, _, _, L, hL => by cases hL
  | L0 :: rest, acc, idx, hAcc, hVal, L, hL => by
    have hL0Pair : { var := 0, pol := true } ∈ L0.clause ∧ ValidExClause trueUnitQBF L0.clause := by
      cases hVal.1 with
      | inl hAx =>
        rcases hAx with ⟨_, A, hA, hEx, hCl, _⟩
        have hAeq : A = [{ var := 0, pol := true }] := by
          dsimp [trueUnitQBF] at hA
          cases hA with | head => rfl | tail _ ht => cases ht
        subst hAeq
        exact ⟨(hCl { var := 0, pol := true }).2 ⟨List.Mem.head _, rfl⟩, hEx⟩
      | inr hRes =>
        rcases hRes with ⟨a, b, x, La, Lb, _, _, ha, hb, hStep⟩
        have hLbPair := hAcc Lb (nthMResLine_mem acc b Lb hb)
        have hLbNeg := hStep.2.2.2.1
        have hx0 : x = 0 := by
          have hxex := hStep.2.1
          dsimp [isExistVar, trueUnitQBF, nthBool] at hxex
          cases x with | zero => rfl | succ _ => cases hxex
        subst hx0
        have hSame := hLbPair.2.2 { var := 0, pol := false } hLbNeg { var := 0, pol := true } hLbPair.1 rfl
        cases hSame
    cases hL with
    | head => exact hL0Pair.1
    | tail _ hL' =>
      apply mres_prefix_preserves_pos0 rest (acc ++ [L0]) (idx + 1) _ hVal.2 L hL'
      intro X hX
      cases mem_append_or_local acc [L0] hX with
      | inl h1 => exact hAcc X h1
      | inr h2 => cases h2 with | head => exact hL0Pair | tail _ h3 => cases h3

theorem sanity_trueUnitQBF_unprovable_mres (pi : List MResLine) :
    ¬ ValidMResRefutation trueUnitQBF pi := by
  intro ⟨hPref, L_last, hLast, _, hEmp⟩
  have hMemLast := nthMResLine_mem pi (pi.length - 1) L_last hLast
  have hPos := mres_prefix_preserves_pos0 pi [] 1 (fun _ h => by cases h) hPref L_last hMemLast
  rw [hEmp] at hPos
  cases hPos

end DriveCurated.Batch254.SE1055
