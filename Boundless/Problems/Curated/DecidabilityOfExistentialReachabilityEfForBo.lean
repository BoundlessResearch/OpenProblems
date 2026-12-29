/-!
# SE1033 — Decidability of Bounded 1-Clock Parametric Timed Broadcast Protocols (EF Reachability)

Primary source:
  Étienne André, Benoît Delahaye, Paulin Fournier, and Didier Lime (2019),
  "Parametric Timed Broadcast Protocols",
  arXiv:1811.12576v2 [cs.LO] (April 2019), Section 6 ("Conclusion").
  URL: https://arxiv.org/abs/1811.12576

Verbatim open quote (`TPN.tex` L1531):
  "In addition, EF problems are still open for bounded 1-clock PTBP (\cref{thm:reconf-PTBP} requires
   unbounded parameters), and for 1-c L/U with unbounded parameters in the clique semantics."

Immediately following sentence (`TPN.tex` L1532):
  "Finally, for the decidable subclasses we exhibited, it remains to be studied whether exact
   synthesis can be achieved, \ie{} obtaining the set of sizes of processes and timing parameter
   valuations for which EF or AF holds."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of the central bounded 1-clock PTBP
    reachability problem (`∃-EF-existence` in the reconfigurable broadcast semantics).
  - Eliminates Batch 247's discrete-time bug (`clk : Fin N → Nat`, `dt : Nat`, `pval : Nat` which
    made reachability trivially decidable over finitely many integer parameter valuations) by
    formalizing exact non-negative rational time delays and rational parameter valuations `NonnegRat`
    (equivalent to real-time delays for 1-clock PTBP with rational constants and parameters).
  - Models the full 1-clock PTBP syntax and semantics from Section 3 of `arXiv:1811.12576v2`:
    comparison guards `{<, ≤, =, ≥, >}` against `ℚ_{≥0} ∪ P`, clock reset or retention updates,
    internal (`ε`), broadcast (`!!m`), and non-blocking reception (`??m`) actions, and arbitrary
    non-empty integer-endpoint parameter intervals `[a,b]`, `(a,b]`, `[a,b)`, `(a,b)` (`a,b ∈ ℕ`).
  - Uses a concrete prefix-free injective binary encoder `encodeBounded1CPTBP`
    (`encodeBounded1CPTBP_injective`) and a deterministic single-tape Turing machine decidability
    predicate `DecidesLanguage`.
  - Sanity proofs verify `encodeBounded1CPTBP_injective`, a fractional rational-time positive witness
    (`t = 3/2`, `λ₀ = 3/2 ∈ [1,2]`, `se1033_sanity_yes`), and an unsatisfiable strict-zero negative
    witness (`x < 0`, `se1033_sanity_no`).
-/

namespace DriveCurated.Batch247.SE1033

/-! ### Standalone Deterministic Finite-State Turing Machine Model -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

def DecidesLanguage (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q), ∀ x : List Bool, ∃ steps : Nat,
    (L x → runDetSteps M x steps = some true) ∧
    (¬ L x → runDetSteps M x steps = some false)

/-! ### Prefix-Free Injective Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  dsimp only [encodeBoolPF] at h
  injection h with hab hr
  exact ⟨hab, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

def encodePairPF {α β : Type} (encA : α → List Bool) (encB : β → List Bool) : α × β → List Bool
  | (a, b) => encA a ++ encB b

theorem prefixInj_encodePairPF {α β : Type} {encA : α → List Bool} {encB : β → List Bool}
    (ha : PrefixInj encA) (hb : PrefixInj encB) : PrefixInj (encodePairPF encA encB) := by
  intro p₁ p₂ r₁ r₂ heq
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  dsimp only [encodePairPF] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := ha a₁ a₂ _ _ heq
  obtain ⟨rfl, h2⟩ := hb b₁ b₂ r₁ r₂ h1
  exact ⟨rfl, h2⟩

/-! ### Dense Non-Negative Rational Arithmetic (`ℚ_{≥0}`) -/

structure NonnegRat where
  num : Nat
  denSucc : Nat
  deriving DecidableEq, Repr

def NonnegRat.zero : NonnegRat := { num := 0, denSucc := 0 }
def NonnegRat.ofNat (n : Nat) : NonnegRat := { num := n, denSucc := 0 }

def NonnegRat.eqVal (a b : NonnegRat) : Bool :=
  a.num * (b.denSucc + 1) == b.num * (a.denSucc + 1)

def NonnegRat.leVal (a b : NonnegRat) : Bool :=
  decide (a.num * (b.denSucc + 1) ≤ b.num * (a.denSucc + 1))

def NonnegRat.ltVal (a b : NonnegRat) : Bool :=
  decide (a.num * (b.denSucc + 1) < b.num * (a.denSucc + 1))

def NonnegRat.add (a b : NonnegRat) : NonnegRat :=
  { num := a.num * (b.denSucc + 1) + b.num * (a.denSucc + 1)
    denSucc := (a.denSucc + 1) * (b.denSucc + 1) - 1 }

/-! ### Bounded 1-Clock Parametric Timed Broadcast Protocols -/

inductive CompOp where
  | lt | le | eq | ge | gt
  deriving DecidableEq, Repr

def CompOp.toNat : CompOp → Nat
  | .lt => 0
  | .le => 1
  | .eq => 2
  | .ge => 3
  | .gt => 4

theorem CompOp.toNat_inj {a b : CompOp} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

inductive GuardRHS where
  | const (q : NonnegRat)
  | param (idx : Nat)
  deriving DecidableEq, Repr

structure AtomConstraint where
  op : CompOp
  rhs : GuardRHS
  deriving DecidableEq, Repr

abbrev Guard := List AtomConstraint

inductive Action where
  | internal
  | send (msg : Nat)
  | recv (msg : Nat)
  deriving DecidableEq, Repr

structure Edge where
  src : Nat
  guard : Guard
  act : Action
  reset : Bool
  dst : Nat
  deriving DecidableEq, Repr

structure ParamBound where
  lo : Nat
  hi : Nat
  loClosed : Bool
  hiClosed : Bool
  deriving DecidableEq, Repr

structure Bounded1CPTBP where
  numLocs : Nat
  numMsgs : Nat
  numParams : Nat
  initLoc : Nat
  targetLoc : Nat
  bounds : List ParamBound
  edges : List Edge
  deriving DecidableEq, Repr

def evalComp (op : CompOp) (lhs rhs : NonnegRat) : Bool :=
  match op with
  | .lt => lhs.ltVal rhs
  | .le => lhs.leVal rhs
  | .eq => lhs.eqVal rhs
  | .ge => rhs.leVal lhs
  | .gt => rhs.ltVal lhs

def satConstraint (pval : Nat → NonnegRat) (x : NonnegRat) (c : AtomConstraint) : Bool :=
  let rhsVal := match c.rhs with
    | .const q => q
    | .param idx => pval idx
  evalComp c.op x rhsVal

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allList p xs

def satGuard (pval : Nat → NonnegRat) (x : NonnegRat) (g : Guard) : Bool :=
  allList (satConstraint pval x) g

def ParamBound.valid (b : ParamBound) : Bool :=
  decide (b.lo < b.hi) || (decide (b.lo = b.hi) && b.loClosed && b.hiClosed)

def ParamBound.contains (b : ParamBound) (q : NonnegRat) : Bool :=
  let loOk := if b.loClosed then (NonnegRat.ofNat b.lo).leVal q else (NonnegRat.ofNat b.lo).ltVal q
  let hiOk := if b.hiClosed then q.leVal (NonnegRat.ofNat b.hi) else q.ltVal (NonnegRat.ofNat b.hi)
  loOk && hiOk

def validRHS (numParams : Nat) : GuardRHS → Bool
  | .const _ => true
  | .param idx => decide (idx < numParams)

def validAction (numMsgs : Nat) : Action → Bool
  | .internal => true
  | .send m => decide (m < numMsgs)
  | .recv m => decide (m < numMsgs)

def validEdge (P : Bounded1CPTBP) (e : Edge) : Bool :=
  decide (e.src < P.numLocs) &&
  decide (e.dst < P.numLocs) &&
  allList (fun c => validRHS P.numParams c.rhs) e.guard &&
  validAction P.numMsgs e.act

def validPTBP (P : Bounded1CPTBP) : Bool :=
  decide (1 ≤ P.numLocs) &&
  decide (P.initLoc < P.numLocs) &&
  decide (P.targetLoc < P.numLocs) &&
  decide (P.bounds.length = P.numParams) &&
  allList ParamBound.valid P.bounds &&
  allList (validEdge P) P.edges

def defaultBound : ParamBound :=
  { lo := 0, hi := 0, loClosed := true, hiClosed := true }

def nthBound : List ParamBound → Nat → ParamBound
  | [], _ => defaultBound
  | b :: _, 0 => b
  | _ :: bs, k + 1 => nthBound bs k

def validParamVal (P : Bounded1CPTBP) (pval : Nat → NonnegRat) : Prop :=
  ∀ idx : Nat, idx < P.numParams →
    (nthBound P.bounds idx).contains (pval idx) = true

abbrev Config (N : Nat) := Fin N → Nat × NonnegRat

def initConfig (P : Bounded1CPTBP) (N : Nat) : Config N :=
  fun _ => (P.initLoc, NonnegRat.zero)

def updateClock (reset : Bool) (x : NonnegRat) : NonnegRat :=
  if reset then NonnegRat.zero else x

def ReconfStep (P : Bounded1CPTBP) (pval : Nat → NonnegRat) {N : Nat}
    (c c' : Config N) : Prop :=
  ∃ (dt : NonnegRat) (sender : Fin N) (e : Edge) (recvSet : Fin N → Bool),
    e ∈ P.edges ∧
    (c sender).1 = e.src ∧
    satGuard pval ((c sender).2.add dt) e.guard = true ∧
    c' sender = (e.dst, updateClock e.reset ((c sender).2.add dt)) ∧
    match e.act with
    | .recv _ => False
    | .internal =>
        ∀ j : Fin N, j ≠ sender → c' j = ((c j).1, (c j).2.add dt)
    | .send m =>
        ∀ j : Fin N, j ≠ sender →
          let locj := (c j).1
          let xj := (c j).2.add dt
          if recvSet j then
            (∃ er : Edge, er ∈ P.edges ∧ er.src = locj ∧ er.act = .recv m ∧
              satGuard pval xj er.guard = true ∧
              c' j = (er.dst, updateClock er.reset xj)) ∨
            ((∀ er : Edge, er ∈ P.edges → er.src = locj → er.act = .recv m →
              satGuard pval xj er.guard = false) ∧
             c' j = (locj, xj))
          else
            c' j = (locj, xj)

inductive ReconfReach (P : Bounded1CPTBP) (pval : Nat → NonnegRat) (N : Nat) :
    Config N → Prop where
  | init : ReconfReach P pval N (initConfig P N)
  | step {c c' : Config N} :
      ReconfReach P pval N c → ReconfStep P pval c c' → ReconfReach P pval N c'

def ExistsEFExistence (P : Bounded1CPTBP) : Prop :=
  ∃ (N : Nat), 1 ≤ N ∧
    ∃ (pval : Nat → NonnegRat), validParamVal P pval ∧
      ∃ (c : Config N), ReconfReach P pval N c ∧
        ∃ pid : Fin N, (c pid).1 = P.targetLoc

/-! ### Prefix-Free Encoding of Bounded 1-Clock PTBP Instances -/

def encodeNonnegRat (q : NonnegRat) : List Bool :=
  encodeNatPF q.num ++ encodeNatPF q.denSucc

theorem prefixInj_encodeNonnegRat : PrefixInj encodeNonnegRat := by
  intro a b r₁ r₂ heq
  rcases a with ⟨na, da⟩
  rcases b with ⟨nb, db⟩
  dsimp only [encodeNonnegRat] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF da db r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeCompOp (op : CompOp) : List Bool :=
  encodeNatPF op.toNat

theorem prefixInj_encodeCompOp : PrefixInj encodeCompOp := by
  intro a b r₁ r₂ heq
  obtain ⟨hnat, hr⟩ := prefixInj_encodeNatPF a.toNat b.toNat r₁ r₂ heq
  exact ⟨CompOp.toNat_inj hnat, hr⟩

def encodeGuardRHS : GuardRHS → List Bool
  | .const q => false :: encodeNonnegRat q
  | .param idx => true :: encodeNatPF idx

theorem prefixInj_encodeGuardRHS : PrefixInj encodeGuardRHS := by
  intro a b r₁ r₂ heq
  cases a with
  | const qa =>
      cases b with
      | const qb =>
          dsimp only [encodeGuardRHS] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNonnegRat qa qb r₁ r₂ htail
          exact ⟨rfl, hr⟩
      | param _ =>
          dsimp only [encodeGuardRHS] at heq
          cases heq
  | param ia =>
      cases b with
      | const _ =>
          dsimp only [encodeGuardRHS] at heq
          cases heq
      | param ib =>
          dsimp only [encodeGuardRHS] at heq
          injection heq with _ htail
          obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF ia ib r₁ r₂ htail
          exact ⟨rfl, hr⟩

def encodeAtomConstraint (c : AtomConstraint) : List Bool :=
  encodeCompOp c.op ++ encodeGuardRHS c.rhs

theorem prefixInj_encodeAtomConstraint : PrefixInj encodeAtomConstraint := by
  intro a b r₁ r₂ heq
  rcases a with ⟨oa, ra⟩
  rcases b with ⟨ob, rb⟩
  dsimp only [encodeAtomConstraint] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeCompOp oa ob _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeGuardRHS ra rb r₁ r₂ h1
  exact ⟨rfl, h2⟩

def encodeAction : Action → List Bool
  | .internal => [false]
  | .send m => true :: false :: encodeNatPF m
  | .recv m => true :: true :: encodeNatPF m

theorem prefixInj_encodeAction : PrefixInj encodeAction := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> dsimp only [encodeAction] at heq
  · injection heq with _ hr; exact ⟨rfl, hr⟩
  · cases heq
  · cases heq
  · cases heq
  · injection heq with _ h1; injection h1 with _ h2
    obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF _ _ r₁ r₂ h2
    exact ⟨rfl, hr⟩
  · injection heq with _ h1; cases h1
  · cases heq
  · injection heq with _ h1; cases h1
  · injection heq with _ h1; injection h1 with _ h2
    obtain ⟨rfl, hr⟩ := prefixInj_encodeNatPF _ _ r₁ r₂ h2
    exact ⟨rfl, hr⟩

def encodeEdge (e : Edge) : List Bool :=
  encodeNatPF e.src ++
  encodeListPF encodeAtomConstraint e.guard ++
  encodeAction e.act ++
  encodeBoolPF e.reset ++
  encodeNatPF e.dst

theorem prefixInj_encodeEdge : PrefixInj encodeEdge := by
  intro a b r₁ r₂ heq
  rcases a with ⟨sa, ga, aa, ra, da⟩
  rcases b with ⟨sb, gb, ab, rb, db⟩
  dsimp only [encodeEdge] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF sa sb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeListPF prefixInj_encodeAtomConstraint ga gb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeAction aa ab _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeBoolPF ra rb _ _ h3
  obtain ⟨rfl, h5⟩ := prefixInj_encodeNatPF da db r₁ r₂ h4
  exact ⟨rfl, h5⟩

def encodeParamBound (b : ParamBound) : List Bool :=
  encodeNatPF b.lo ++ encodeNatPF b.hi ++ encodeBoolPF b.loClosed ++ encodeBoolPF b.hiClosed

theorem prefixInj_encodeParamBound : PrefixInj encodeParamBound := by
  intro a b r₁ r₂ heq
  rcases a with ⟨la, ha, lca, hca⟩
  rcases b with ⟨lb, hb, lcb, hcb⟩
  dsimp only [encodeParamBound] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF la lb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF ha hb _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeBoolPF lca lcb _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeBoolPF hca hcb r₁ r₂ h3
  exact ⟨rfl, h4⟩

def encodeBounded1CPTBP (P : Bounded1CPTBP) : List Bool :=
  encodeNatPF P.numLocs ++
  encodeNatPF P.numMsgs ++
  encodeNatPF P.numParams ++
  encodeNatPF P.initLoc ++
  encodeNatPF P.targetLoc ++
  encodeListPF encodeParamBound P.bounds ++
  encodeListPF encodeEdge P.edges

theorem prefixInj_encodeBounded1CPTBP : PrefixInj encodeBounded1CPTBP := by
  intro a b r₁ r₂ heq
  rcases a with ⟨l1, m1, p1, i1, t1, b1, e1⟩
  rcases b with ⟨l2, m2, p2, i2, t2, b2, e2⟩
  dsimp only [encodeBounded1CPTBP] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF l1 l2 _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF m1 m2 _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeNatPF p1 p2 _ _ h2
  obtain ⟨rfl, h4⟩ := prefixInj_encodeNatPF i1 i2 _ _ h3
  obtain ⟨rfl, h5⟩ := prefixInj_encodeNatPF t1 t2 _ _ h4
  obtain ⟨rfl, h6⟩ := prefixInj_encodeListPF prefixInj_encodeParamBound b1 b2 _ _ h5
  obtain ⟨rfl, h7⟩ := prefixInj_encodeListPF prefixInj_encodeEdge e1 e2 r₁ r₂ h6
  exact ⟨rfl, h7⟩

theorem encodeBounded1CPTBP_injective : Function.Injective encodeBounded1CPTBP := by
  intro a b heq
  have ha : encodeBounded1CPTBP a ++ [] = encodeBounded1CPTBP b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeBounded1CPTBP a b [] [] ha).1

def Bounded1CPTBP_EFExistence_Lang (x : List Bool) : Prop :=
  ∃ P : Bounded1CPTBP, validPTBP P = true ∧ encodeBounded1CPTBP P = x ∧ ExistsEFExistence P

/--
**SE1033 (`arXiv:1811.12576v2`, Section 6 Conclusion):**
Is the `∃-EF-existence` reachability problem decidable for bounded 1-clock parametric timed
broadcast protocols under reconfigurable broadcast semantics?
-/
def Bounded1ClockPTBPEFExistenceDecidable : Prop :=
  DecidesLanguage Bounded1CPTBP_EFExistence_Lang

/-! ### Non-Vacuity Sanity Witnesses -/

private def halfThree : NonnegRat := { num := 3, denSucc := 1 }

private def ptbpYes : Bounded1CPTBP :=
  { numLocs := 3
    numMsgs := 1
    numParams := 1
    initLoc := 0
    targetLoc := 2
    bounds := [{ lo := 1, hi := 2, loClosed := true, hiClosed := true }]
    edges :=
      [ { src := 0, guard := [], act := .send 0, reset := true, dst := 1 }
      , { src := 0, guard := [], act := .recv 0, reset := false, dst := 1 }
      , { src := 1, guard := [{ op := .eq, rhs := .param 0 }], act := .internal, reset := false, dst := 2 }
      ] }

/-- Sanity witness (YES): a 2-process broadcast reaches `targetLoc = 2` at dense rational time
`t = 3/2` for rational parameter valuation `λ₀ = 3/2 ∈ [1, 2]`. -/
theorem se1033_sanity_yes : validPTBP ptbpYes = true ∧ ExistsEFExistence ptbpYes := by
  refine ⟨rfl, 2, (by omega), (fun _ => halfThree), ?_, ?_⟩
  · intro idx hidx
    dsimp only [ptbpYes] at hidx
    have hzero : idx = 0 := by omega
    subst hzero
    rfl
  · let c1 : Config 2 := fun _ => (1, NonnegRat.zero)
    let c2 : Config 2 := fun pid => if pid.val == 1 then (2, halfThree) else (1, halfThree)
    have hr1 : ReconfReach ptbpYes (fun _ => halfThree) 2 c1 := by
      refine ReconfReach.step ReconfReach.init ?_
      refine ⟨NonnegRat.zero, ⟨0, by omega⟩,
        { src := 0, guard := [], act := .send 0, reset := true, dst := 1 },
        (fun _ => true), (by simp [ptbpYes]), rfl, rfl, rfl, ?_⟩
      · intro j hj
        rcases j with ⟨_ | _ | m, hm⟩
        · exact absurd rfl hj
        · dsimp only
          refine Or.inl ⟨{ src := 0, guard := [], act := .recv 0, reset := false, dst := 1 },
            (by simp [ptbpYes]), rfl, rfl, rfl, rfl⟩
        · omega
    have hr2 : ReconfReach ptbpYes (fun _ => halfThree) 2 c2 := by
      refine ReconfReach.step hr1 ?_
      refine ⟨halfThree, ⟨1, by omega⟩,
        { src := 1, guard := [{ op := .eq, rhs := .param 0 }], act := .internal, reset := false, dst := 2 },
        (fun _ => false), (by simp [ptbpYes]), rfl, rfl, rfl, ?_⟩
      · intro j hj
        rcases j with ⟨_ | _ | m, hm⟩
        · rfl
        · exact absurd rfl hj
        · omega
    exact ⟨c2, hr2, ⟨1, by omega⟩, rfl⟩

private def ptbpNo : Bounded1CPTBP :=
  { numLocs := 2
    numMsgs := 1
    numParams := 1
    initLoc := 0
    targetLoc := 1
    bounds := [{ lo := 1, hi := 2, loClosed := true, hiClosed := true }]
    edges :=
      [{ src := 0, guard := [{ op := .lt, rhs := .const NonnegRat.zero }],
         act := .internal, reset := false, dst := 1 }] }

private theorem nonnegRat_lt_zero_false (q : NonnegRat) :
    NonnegRat.ltVal q NonnegRat.zero = false := by
  dsimp only [NonnegRat.ltVal, NonnegRat.zero]
  exact decide_eq_false (by omega)

private theorem ptbpNo_unreachable (pval : Nat → NonnegRat) (N : Nat) {c : Config N}
    (hr : ReconfReach ptbpNo pval N c) : ∀ pid : Fin N, (c pid).1 ≠ 1 := by
  induction hr with
  | init =>
      intro pid
      dsimp only [initConfig, ptbpNo]
      omega
  | step _ hstep _ =>
      rcases hstep with ⟨dt, sender, e, _, he, _, hguard, _⟩
      dsimp only [ptbpNo] at he
      simp only [List.mem_singleton] at he
      subst he
      dsimp only [satGuard, allList, satConstraint, evalComp] at hguard
      rw [nonnegRat_lt_zero_false] at hguard
      cases hguard

/-- Sanity witness (NO): the strict negative clock guard `x < 0` prevents reaching `targetLoc = 1`
in any network size under any parameter valuation. -/
theorem se1033_sanity_no : validPTBP ptbpNo = true ∧ ¬ ExistsEFExistence ptbpNo := by
  refine ⟨rfl, ?_⟩
  rintro ⟨N, _, pval, _, c, hreach, pid, htarget⟩
  exact ptbpNo_unreachable pval N hreach pid htarget

end DriveCurated.Batch247.SE1033
