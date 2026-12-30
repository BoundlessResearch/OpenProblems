/-!
# SE1027: Decidability and coNP-Completeness of Finite Edit Distance FED(DFA, DPDA)

Open problem (Section 5, Conjecture 5.3) from:
Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen, and Jan Otop,
"Edit Distance for Pushdown Automata", LMCS 2017 / arXiv:1504.08259v4.

Is `FED(DFA, DPDA)` — given a deterministic finite automaton `A` and a deterministic
pushdown automaton `P`, deciding whether there exists a finite bound `k` such that every word
accepted by `A` has edit distance at most `k` to some word accepted by `P` — decidable, and in
particular in `coNP` (matching the proved `coNP`-hardness)?

Both `DFA` and `DPDA` follow Section 2 of the paper: `DPDA` has no epsilon transitions, starts
in `(initState, [])` (empty stack), can transition on empty stack (`none`) as well as non-empty
stack (`some top`), and accepts when reaching an accepting state with an empty stack.
-/

namespace DriveCurated.Batch245.SE1027

/-- Head movement direction for a one-tape Turing machine. -/
inductive Dir where
  | left
  | right
  deriving DecidableEq, Repr

/-- Transition action of a one-tape Turing machine with `q + 1` states. -/
inductive Step (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Bool) (dir : Dir)
  deriving DecidableEq, Repr

/-- Deterministic one-tape Turing machine transition table. -/
abbrev Table (q : Nat) := Fin (q + 1) → Bool → Step q

/-- Bi-infinite Boolean Turing machine tape (`left` stored head-closest-first). -/
structure Tape where
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def initTape (x : List Bool) : Tape :=
  { left := [], right := x }

def headSym (t : Tape) : Bool :=
  match t.right with
  | [] => false
  | b :: _ => b

def move (t : Tape) (write : Bool) : Dir → Tape
  | .left =>
    let rest := match t.right with | [] => [] | _ :: tl => tl
    match t.left with
    | [] => { left := [], right := false :: write :: rest }
    | l :: ls => { left := ls, right := l :: write :: rest }
  | .right =>
    let rest := match t.right with | [] => [] | _ :: tl => tl
    { left := write :: t.left, right := rest }

/-- Bounded-fuel deterministic one-tape Turing machine execution. -/
def runDetOpt {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, state, tape =>
    match m state (headSym tape) with
    | .accept => some true
    | .reject => some false
    | .step next write dir => runDetOpt m fuel next (move tape write dir)

/-- Total halting decidability on `List Bool`. -/
def TotalDecidable (L : List Bool → Prop) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x : List Bool,
    ∃ (steps : Nat) (b : Bool),
      runDetOpt m steps 0 (initTape x) = some b ∧ (b = true ↔ L x)

/-- Polynomial bound `c · (n + 1)^e`. -/
def polyBound (c e n : Nat) : Nat := c * (n + 1) ^ e

/-- Self-delimiting pairing of two bitstrings `(x, y)` in linear time. -/
def pairBits (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ y

/-- Nondeterministic polynomial-time membership via a deterministic polynomial-time verifier. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (q c e : Nat) (m : Table q), 0 < c ∧
    ∀ x : List Bool, L x ↔
      ∃ cert : List Bool, cert.length ≤ polyBound c e x.length ∧
        ∃ steps : Nat, steps ≤ polyBound c e (pairBits x cert).length ∧
          runDetOpt m steps 0 (initTape (pairBits x cert)) = some true

/-- `coNP` membership (`L ∈ coNP` iff `¬ L ∈ NP`). -/
def InCoNP (L : List Bool → Prop) : Prop :=
  InNP (fun x => ¬ L x)

/-- Deterministic finite automaton over alphabet `Fin alphaSize`. -/
structure DFA where
  alphaSize : Nat
  alphaPos : 0 < alphaSize
  numStates : Nat
  statesPos : 0 < numStates
  initState : Fin numStates
  delta : Fin numStates → Fin alphaSize → Fin numStates
  accepting : Fin numStates → Bool

def dfaRun (A : DFA) : Fin A.numStates → List (Fin A.alphaSize) → Fin A.numStates
  | q, [] => q
  | q, c :: rest => dfaRun A (A.delta q c) rest

def dfaAccepts (A : DFA) (w : List (Fin A.alphaSize)) : Prop :=
  A.accepting (dfaRun A A.initState w) = true

/-- Deterministic pushdown automaton over alphabet `Fin alphaSize` (Chatterjee et al., Sec. 2):
    transitions read `(state, inputLetter, topOfStack?)` where `none` denotes empty stack `⊥`
    and `some top` denotes top symbol `top`, returning next state and pushed stack prefix
    (stack stored top-first). -/
structure DPDA (alphaSize : Nat) where
  numStates : Nat
  statesPos : 0 < numStates
  stackAlpha : Nat
  stackPos : 0 < stackAlpha
  initState : Fin numStates
  delta : Fin numStates → Fin alphaSize → Option (Fin stackAlpha) →
    Fin numStates × List (Fin stackAlpha)
  accepting : Fin numStates → Bool

def dpdaRun {a : Nat} (P : DPDA a) :
    Fin P.numStates → List (Fin P.stackAlpha) → List (Fin a) →
      Fin P.numStates × List (Fin P.stackAlpha)
  | q, st, [] => (q, st)
  | q, [], c :: rest =>
    let res := P.delta q c none
    dpdaRun P res.1 res.2 rest
  | q, top :: restStack, c :: restWord =>
    let res := P.delta q c (some top)
    dpdaRun P res.1 (res.2 ++ restStack) restWord

/-- `P` accepts `w` iff starting from `(P.initState, [])`, reading `w` ends in an accepting state
    with empty stack `[]`. -/
def dpdaAccepts {a : Nat} (P : DPDA a) (w : List (Fin a)) : Prop :=
  let res := dpdaRun P P.initState [] w
  P.accepting res.1 = true ∧ res.2 = []

/-- Levenshtein edit distance `≤ k` between two words (insertion, deletion, substitution). -/
inductive EditDistLe {α : Type} : List α → List α → Nat → Prop where
  | nil_nil (k : Nat) : EditDistLe [] [] k
  | match_hd {a : α} {u v : List α} {k : Nat} :
      EditDistLe u v k → EditDistLe (a :: u) (a :: v) k
  | ins {a : α} {u v : List α} {k : Nat} :
      EditDistLe u v k → EditDistLe u (a :: v) (k + 1)
  | del {a : α} {u v : List α} {k : Nat} :
      EditDistLe u v k → EditDistLe (a :: u) v (k + 1)
  | sub {a b : α} {u v : List α} {k : Nat} :
      EditDistLe u v k → EditDistLe (a :: u) (b :: v) (k + 1)

/-- Finite edit distance `FED(A, P)`: there exists `k` such that every word accepted by `A`
    is within edit distance `k` of some word accepted by `P`. -/
def FiniteEditDistDFADPDA (A : DFA) (P : DPDA A.alphaSize) : Prop :=
  ∃ k : Nat, ∀ w : List (Fin A.alphaSize), dfaAccepts A w →
    ∃ w' : List (Fin A.alphaSize), dpdaAccepts P w' ∧ EditDistLe w w' k

/-- Input instance for `FED(DFA, DPDA)`. -/
structure FEDInst where
  dfa : DFA
  dpda : DPDA dfa.alphaSize

/-!
### Concrete Self-Delimiting Binary Encoding and Polynomial-Time Parser
-/

private def finEmpty {α : Type} (i : Fin 0) : α := nomatch i

private def finCons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def encodeNat (n : Nat) : List Bool :=
  List.replicate n true ++ [false]

def decodeNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match decodeNat rest with
    | none => none
    | some (n, rem) => some (n + 1, rem)

theorem decodeNat_encodeNat (n : Nat) (sfx : List Bool) :
    decodeNat (encodeNat n ++ sfx) = some (n, sfx) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change decodeNat (true :: (encodeNat k ++ sfx)) = some (k + 1, sfx)
    dsimp [decodeNat]
    rw [ih]

def encFin {m : Nat} (x : Fin m) : List Bool := encodeNat x.val

def decodeFin (m : Nat) (bs : List Bool) : Option (Fin m × List Bool) :=
  match decodeNat bs with
  | none => none
  | some (k, rest) =>
    if hk : k < m then some (⟨k, hk⟩, rest) else none

theorem decodeFin_encFin {m : Nat} (x : Fin m) (sfx : List Bool) :
    decodeFin m (encFin x ++ sfx) = some (x, sfx) := by
  unfold decodeFin encFin
  rw [decodeNat_encodeNat x.val sfx]
  dsimp only
  split
  · rfl
  · rename_i hnot
    exact False.elim (hnot x.isLt)

def encBool (b : Bool) : List Bool := [b]

def decodeBool : List Bool → Option (Bool × List Bool)
  | [] => none
  | b :: rest => some (b, rest)

theorem decodeBool_encBool (b : Bool) (sfx : List Bool) :
    decodeBool (encBool b ++ sfx) = some (b, sfx) := rfl

def encVec {α : Type} (enc : α → List Bool) : (n : Nat) → (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
    enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encVec enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def decodeVec {α : Type} (dec : List Bool → Option (α × List Bool)) :
    (n : Nat) → List Bool → Option ((Fin n → α) × List Bool)
  | 0, bs => some (finEmpty, bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (a, bs1) =>
      match decodeVec dec n bs1 with
      | none => none
      | some (f, bs2) => some (finCons a f, bs2)

theorem decodeVec_encVec {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (hround : ∀ x sfx, dec (enc x ++ sfx) = some (x, sfx)) :
    ∀ (n : Nat) (f : Fin n → α) (sfx : List Bool),
      decodeVec dec n (encVec enc n f ++ sfx) = some (f, sfx) := by
  intro n
  induction n with
  | zero =>
    intro f sfx
    change some (finEmpty, sfx) = some (f, sfx)
    exact congrArg (fun g => some (g, sfx)) (by funext i; exact nomatch i)
  | succ n ih =>
    intro f sfx
    dsimp [encVec, decodeVec]
    rw [List.append_assoc, hround]
    dsimp
    rw [ih]
    dsimp
    exact congrArg (fun g => some (g, sfx)) (by
      funext i
      rcases i with ⟨_ | k, hk⟩
      · rfl
      · rfl)

def encListBody {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => []
  | x :: xs => enc x ++ encListBody enc xs

def encList {α : Type} (enc : α → List Bool) (xs : List α) : List Bool :=
  encodeNat xs.length ++ encListBody enc xs

def decodeListLen {α : Type} (dec : List Bool → Option (α × List Bool)) :
    Nat → List Bool → Option (List α × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match dec bs with
    | none => none
    | some (a, bs1) =>
      match decodeListLen dec k bs1 with
      | none => none
      | some (tl, bs2) => some (a :: tl, bs2)

def decodeList {α : Type} (dec : List Bool → Option (α × List Bool)) (bs : List Bool) :
    Option (List α × List Bool) :=
  match decodeNat bs with
  | none => none
  | some (k, bs1) => decodeListLen dec k bs1

theorem decodeListLen_encListBody {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (hround : ∀ x sfx, dec (enc x ++ sfx) = some (x, sfx)) :
    ∀ (xs : List α) (sfx : List Bool),
      decodeListLen dec xs.length (encListBody enc xs ++ sfx) = some (xs, sfx) := by
  intro xs
  induction xs with
  | nil => intro sfx; rfl
  | cons x tl ih =>
    intro sfx
    dsimp [List.length, encListBody, decodeListLen]
    rw [List.append_assoc, hround]
    dsimp
    rw [ih]

theorem decodeList_encList {α : Type} (enc : α → List Bool)
    (dec : List Bool → Option (α × List Bool))
    (hround : ∀ x sfx, dec (enc x ++ sfx) = some (x, sfx))
    (xs : List α) (sfx : List Bool) :
    decodeList dec (encList enc xs ++ sfx) = some (xs, sfx) := by
  unfold decodeList encList
  rw [List.append_assoc, decodeNat_encodeNat]
  dsimp
  exact decodeListLen_encListBody enc dec hround xs sfx

def encTrans (nP sA : Nat) (p : Fin nP × List (Fin sA)) : List Bool :=
  encFin p.1 ++ encList encFin p.2

def decodeTrans (nP sA : Nat) (bs : List Bool) :
    Option ((Fin nP × List (Fin sA)) × List Bool) :=
  match decodeFin nP bs with
  | none => none
  | some (q', bs1) =>
    match decodeList (decodeFin sA) bs1 with
    | none => none
    | some (push, bs2) => some ((q', push), bs2)

theorem decodeTrans_encTrans (nP sA : Nat) (p : Fin nP × List (Fin sA)) (sfx : List Bool) :
    decodeTrans nP sA (encTrans nP sA p ++ sfx) = some (p, sfx) := by
  unfold decodeTrans encTrans
  rw [List.append_assoc, decodeFin_encFin]
  dsimp
  rw [decodeList_encList encFin (decodeFin sA) (fun x s => decodeFin_encFin x s)]

def encodeFED (inst : FEDInst) : List Bool :=
  let A := inst.dfa
  let P := inst.dpda
  encodeNat A.alphaSize ++
    encodeNat A.numStates ++
    encFin A.initState ++
    encVec (encVec encFin A.alphaSize) A.numStates A.delta ++
    encVec encBool A.numStates A.accepting ++
    encodeNat P.numStates ++
    encodeNat P.stackAlpha ++
    encFin P.initState ++
    encVec (encVec (encTrans P.numStates P.stackAlpha) A.alphaSize) P.numStates
      (fun q a => P.delta q a none) ++
    encVec (encVec (encVec (encTrans P.numStates P.stackAlpha) P.stackAlpha) A.alphaSize) P.numStates
      (fun q a top => P.delta q a (some top)) ++
    encVec encBool P.numStates P.accepting

def decodeFED (bs : List Bool) : Option FEDInst :=
  match decodeNat bs with
  | none => none
  | some (aSz, bs1) =>
    if ha : 0 < aSz then
      match decodeNat bs1 with
      | none => none
      | some (nA, bs2) =>
        if hnA : 0 < nA then
          match decodeFin nA bs2 with
          | none => none
          | some (initA, bs3) =>
            match decodeVec (decodeVec (decodeFin nA) aSz) nA bs3 with
            | none => none
            | some (deltaA, bs4) =>
              match decodeVec decodeBool nA bs4 with
              | none => none
              | some (accA, bs5) =>
                match decodeNat bs5 with
                | none => none
                | some (nP, bs6) =>
                  if hnP : 0 < nP then
                    match decodeNat bs6 with
                    | none => none
                    | some (sA, bs7) =>
                      if hsA : 0 < sA then
                        match decodeFin nP bs7 with
                        | none => none
                        | some (initP, bs8) =>
                          match decodeVec (decodeVec (decodeTrans nP sA) aSz) nP bs8 with
                          | none => none
                          | some (deltaP0, bs9) =>
                            match decodeVec (decodeVec (decodeVec (decodeTrans nP sA) sA) aSz) nP bs9 with
                            | none => none
                            | some (deltaP1, bs10) =>
                              match decodeVec decodeBool nP bs10 with
                              | none => none
                              | some (accP, bs11) =>
                                match bs11 with
                                | [] =>
                                  some
                                    { dfa :=
                                        { alphaSize := aSz
                                          alphaPos := ha
                                          numStates := nA
                                          statesPos := hnA
                                          initState := initA
                                          delta := deltaA
                                          accepting := accA }
                                      dpda :=
                                        { numStates := nP
                                          statesPos := hnP
                                          stackAlpha := sA
                                          stackPos := hsA
                                          initState := initP
                                          delta := fun q a sOpt =>
                                            match sOpt with
                                            | none => deltaP0 q a
                                            | some top => deltaP1 q a top
                                          accepting := accP } }
                                | _ :: _ => none
                      else none
                  else none
        else none
    else none

theorem decodeFED_encode (inst : FEDInst) : decodeFED (encodeFED inst) = some inst := by
  unfold decodeFED encodeFED
  have h1 := fun (x : Fin inst.dfa.numStates) s => decodeFin_encFin x s
  have h2 := decodeVec_encVec encFin (decodeFin inst.dfa.numStates) h1
  have h3 := decodeVec_encVec (encVec encFin inst.dfa.alphaSize)
    (decodeVec (decodeFin inst.dfa.numStates) inst.dfa.alphaSize) (h2 inst.dfa.alphaSize)
  have h4 := decodeVec_encVec encBool decodeBool decodeBool_encBool
  have h5 := fun (x : Fin inst.dpda.numStates × List (Fin inst.dpda.stackAlpha)) s =>
    decodeTrans_encTrans inst.dpda.numStates inst.dpda.stackAlpha x s
  have h6 := decodeVec_encVec (encTrans inst.dpda.numStates inst.dpda.stackAlpha)
    (decodeTrans inst.dpda.numStates inst.dpda.stackAlpha) h5
  have h7 := decodeVec_encVec (encVec (encTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dfa.alphaSize)
    (decodeVec (decodeTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dfa.alphaSize)
    (h6 inst.dfa.alphaSize)
  have h8 := decodeVec_encVec (encVec (encTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dpda.stackAlpha)
    (decodeVec (decodeTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dpda.stackAlpha)
    (h6 inst.dpda.stackAlpha)
  have h9 := decodeVec_encVec
    (encVec (encVec (encTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dpda.stackAlpha) inst.dfa.alphaSize)
    (decodeVec (decodeVec (decodeTrans inst.dpda.numStates inst.dpda.stackAlpha) inst.dpda.stackAlpha) inst.dfa.alphaSize)
    (h8 inst.dfa.alphaSize)
  simp only [List.append_assoc]
  rw [decodeNat_encodeNat]; dsimp
  split
  · rename_i ha
    rw [decodeNat_encodeNat]; dsimp
    split
    · rename_i hnA
      rw [decodeFin_encFin]; dsimp
      rw [h3]; dsimp
      rw [h4]; dsimp
      rw [decodeNat_encodeNat]; dsimp
      split
      · rename_i hnP
        rw [decodeNat_encodeNat]; dsimp
        split
        · rename_i hsA
          rw [decodeFin_encFin]; dsimp
          rw [h7]; dsimp
          rw [h9]; dsimp
          rw [← List.append_nil (encVec encBool inst.dpda.numStates inst.dpda.accepting)]
          rw [h4 inst.dpda.numStates inst.dpda.accepting []]
          dsimp
          refine congrArg
            (fun d => some ({ dfa := inst.dfa, dpda := { inst.dpda with delta := d } } : FEDInst)) ?_
          funext q a sOpt
          cases sOpt <;> rfl
        · rename_i hnot; exact False.elim (hnot inst.dpda.stackPos)
      · rename_i hnot; exact False.elim (hnot inst.dpda.statesPos)
    · rename_i hnot; exact False.elim (hnot inst.dfa.statesPos)
  · rename_i hnot; exact False.elim (hnot inst.dfa.alphaPos)

/-- Language of valid `FED(DFA, DPDA)` YES-instances under the concrete parser `decodeFED`. -/
def FEDLanguage (w : List Bool) : Prop :=
  match decodeFED w with
  | some inst => FiniteEditDistDFADPDA inst.dfa inst.dpda
  | none => False

/-- **SE1027 Open Problem** (Chatterjee, Henzinger, Ibsen-Jensen & Otop, LMCS 2017, Conjecture 5.3):
    Is `FED(DFA, DPDA)` decidable and in `coNP` (matching the proved `coNP`-hardness)? -/
def SE1027_FED_DFA_DPDA_DecidableAndCoNP : Prop :=
  TotalDecidable FEDLanguage ∧ InCoNP FEDLanguage

private abbrev sanityDFA : DFA :=
  { alphaSize := 1
    alphaPos := by omega
    numStates := 3
    statesPos := by omega
    initState := ⟨0, by omega⟩
    delta := fun q _ =>
      match q.val with
      | 0 => ⟨1, by omega⟩
      | _ => ⟨2, by omega⟩
    accepting := fun q => q.val == 1 }

private abbrev sanityDPDA : DPDA 1 :=
  { numStates := 2
    statesPos := by omega
    stackAlpha := 1
    stackPos := by omega
    initState := ⟨0, by omega⟩
    delta := fun q _ sOpt =>
      match sOpt with
      | none =>
        match q.val with
        | 0 => (⟨1, by omega⟩, [])
        | _ => (⟨0, by omega⟩, [])
      | some _ => (⟨0, by omega⟩, [])
    accepting := fun q => q.val == 1 }

/-- Non-vacuity sanity witness: the 3-state DFA accepting only `[0]` and the 2-state DPDA
    accepting `[0]` on empty stack have edit distance `0`. -/
theorem se1027_sanity_witness :
    ∃ inst : FEDInst, FiniteEditDistDFADPDA inst.dfa inst.dpda := by
  refine ⟨{ dfa := sanityDFA, dpda := sanityDPDA }, 0, ?_⟩
  intro w hw
  cases w with
  | nil =>
    simp [dfaAccepts, dfaRun] at hw
  | cons c rest =>
    cases rest with
    | nil =>
      refine ⟨[c], ?_, EditDistLe.match_hd (EditDistLe.nil_nil 0)⟩
      exact ⟨rfl, rfl⟩
    | cons _ rest2 =>
      have hsink : ∀ xs : List (Fin 1), dfaRun sanityDFA ⟨2, by decide⟩ xs = ⟨2, by decide⟩ := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ tl ih =>
          dsimp [dfaRun, sanityDFA]
          exact ih
      change sanityDFA.accepting (dfaRun sanityDFA ⟨2, by decide⟩ rest2) = true at hw
      rw [hsink rest2] at hw
      simp at hw

end DriveCurated.Batch245.SE1027
