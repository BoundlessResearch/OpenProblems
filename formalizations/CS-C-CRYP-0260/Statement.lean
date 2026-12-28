/-!
# CS-C-CRYP-0260: Does P ≠ NP imply the existence of a semantically secure encryption scheme?

Primary source:
- Oded Goldreich and Shafi Goldwasser,
  *On the Possibility of Basing Cryptography on the Assumption that P ≠ NP*,
  1998 (https://www.wisdom.weizmann.ac.il/~oded/PSX/npc-crypto.pdf).

Problem statement:
Does the worst-case complexity assumption `P ≠ NP` imply the existence of a semantically
secure probabilistic encryption scheme?
-/

namespace Boundless.Curated.CS_C_CRYP_0260

/-- Tape head movement direction for a single-tape deterministic Turing machine. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A single-tape deterministic Turing machine over tape alphabet `Option Bool`
(`none` = blank, `some false` = `'0'`, `some true` = `'1'`). -/
structure DetTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Fin numStates × Option Bool × Dir

/-- Machine configuration: control state, two-way infinite tape, and head position. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tape : Int → Option Bool
  head : Int

/-- Initial tape placing `input` at cells `0, 1, ..., input.length - 1` and blank elsewhere. -/
def initTape (input : List Bool) : Int → Option Bool :=
  fun pos =>
    if h : 0 ≤ pos ∧ pos.toNat < input.length then
      some (input.get ⟨pos.toNat, h.2⟩)
    else
      none

/-- Single transition step; halting states (`state = M.accept`) remain fixed. -/
def stepConfig (M : DetTM) (cfg : Config M) : Config M :=
  if cfg.state = M.accept then
    cfg
  else
    let sym := cfg.tape cfg.head
    let (nextState, writeSym, dir) := M.step cfg.state sym
    let nextTape : Int → Option Bool := fun pos =>
      if pos = cfg.head then writeSym else cfg.tape pos
    let nextHead : Int :=
      match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    { state := nextState, tape := nextTape, head := nextHead }

/-- Run `M` on `input` for `steps` transitions. -/
def runSteps (M : DetTM) (input : List Bool) : Nat → Config M
  | 0 => { state := M.start, tape := initTape input, head := 0 }
  | t + 1 => stepConfig M (runSteps M input t)

/-- Read contiguous non-blank output bits starting from tape cell `0`, up to `bound` cells. -/
def readTapeOutputAux (tape : Int → Option Bool) (pos : Nat) : Nat → List Bool
  | 0 => []
  | fuel + 1 =>
    match tape (Int.ofNat pos) with
    | none => []
    | some b => b :: readTapeOutputAux tape (pos + 1) fuel

def readTapeOutput (tape : Int → Option Bool) (bound : Nat) : List Bool :=
  readTapeOutputAux tape 0 bound

/-- Binary representation of a natural number (least-significant bit first; `0 ↦ []`). -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let m := n + 1
    (m % 2 == 1) :: natToBits (m / 2)
termination_by n => n

/-- Prefix-free binary encoding of a natural number with length `2 * bitLen(n) + 1`. -/
def encodeSelfDelimNat (n : Nat) : List Bool :=
  (natToBits n).flatMap (fun b => [true, b]) ++ [false]

/-- Decode a self-delimiting natural number from the prefix of a bitstring. -/
def decodeSelfDelimNatAux (acc pow2 : Nat) : List Bool → Option (Nat × List Bool)
  | false :: rest => some (acc, rest)
  | true :: b :: rest =>
    decodeSelfDelimNatAux (if b then acc + pow2 else acc) (2 * pow2) rest
  | _ => none

/-- Prefix-free encoding of a bitstring via its self-delimiting length followed by its bits. -/
def encodeBitstring (bs : List Bool) : List Bool :=
  encodeSelfDelimNat bs.length ++ bs

/-- Decode a length-prefixed bitstring from the front of a stream. -/
def decodeBitstring (bs : List Bool) : Option (List Bool × List Bool) :=
  match decodeSelfDelimNatAux 0 1 bs with
  | none => none
  | some (len, rest) =>
    if len ≤ rest.length then
      some (rest.take len, rest.drop len)
    else
      none

/-- Decode a triple `(m0, m1, state)` encoded as
`encodeBitstring m0 ++ encodeBitstring m1 ++ state`. -/
def decodeTriple (bs : List Bool) : Option (List Bool × List Bool × List Bool) :=
  match decodeBitstring bs with
  | none => none
  | some (m0, r1) =>
    match decodeBitstring r1 with
    | none => none
    | some (m1, st) => some (m0, m1, st)

/-- Unary security parameter `1^n`. -/
def unary (n : Nat) : List Bool :=
  List.replicate n true

/-- Enumeration of all `2^len` bitstrings of length `len`. -/
def allBitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBitstrings k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Evaluate a deterministic machine `M` on `input` within `t` steps. -/
def evalDet (M : DetTM) (input : List Bool) (t : Nat) : Option (List Bool) :=
  let cfg := runSteps M input t
  if cfg.state == M.accept then
    some (readTapeOutput cfg.tape t)
  else
    none

/-- A language `L : List Bool → Prop` is in `P`. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ (M : DetTM) (c k : Nat),
    ∀ x : List Bool,
      let t := c * (x.length + 1) ^ k
      let cfg := runSteps M x t
      cfg.state = M.accept ∧ (L x ↔ readTapeOutput cfg.tape t = [true])

/-- A language `L : List Bool → Prop` is in `NP`. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : DetTM) (cW kW cV kV : Nat),
    ∀ x : List Bool,
      L x ↔
        ∃ w : List Bool, w.length ≤ cW * (x.length + 1) ^ kW ∧
          let inp := encodeBitstring x ++ encodeBitstring w
          let t := cV * (x.length + 1) ^ kV
          let cfg := runSteps V inp t
          cfg.state = V.accept ∧ readTapeOutput cfg.tape t = [true]

/-- The worst-case separation assumption `P ≠ NP`. -/
def PNeqNP : Prop :=
  ∃ L : List Bool → Prop, InNP L ∧ ¬ InP L

/-- A probabilistic polynomial-time algorithm with polynomial randomness and time bounds. -/
structure PPTAlg where
  tm : DetTM
  cRand : Nat
  kRand : Nat
  cTime : Nat
  kTime : Nat

def PPTAlg.randBound (A : PPTAlg) (size : Nat) : Nat :=
  A.cRand * (size + 1) ^ A.kRand

def PPTAlg.timeBound (A : PPTAlg) (size : Nat) : Nat :=
  A.cTime * (size + 1) ^ A.kTime

/-- A private-key probabilistic encryption scheme `(Gen, Enc, Dec)` supporting arbitrary
polynomial-length messages with a key generated by `Gen(1^n)`. (Supporting messages longer
than the key rules out the information-theoretic one-time pad and captures the minimal
computational notion of semantic security in Goldreich and Goldwasser 1998.) -/
structure SymEncScheme where
  gen : PPTAlg
  enc : PPTAlg
  dec : DetTM
  cDec : Nat
  kDec : Nat

def runGen (S : SymEncScheme) (n : Nat) (rGen : List Bool) : Option (List Bool) :=
  let inp := encodeBitstring (unary n) ++ encodeBitstring rGen
  evalDet S.gen.tm inp (S.gen.timeBound n)

def runEnc (S : SymEncScheme) (n : Nat) (k m rEnc : List Bool) : Option (List Bool) :=
  let inp :=
    encodeBitstring (unary n) ++ encodeBitstring k ++ encodeBitstring m ++ encodeBitstring rEnc
  evalDet S.enc.tm inp (S.enc.timeBound (n + m.length))

def runDec (S : SymEncScheme) (n : Nat) (k ct : List Bool) : Option (List Bool) :=
  let inp := encodeBitstring (unary n) ++ encodeBitstring k ++ encodeBitstring ct
  evalDet S.dec inp (S.cDec * (n + ct.length + 1) ^ S.kDec)

/-- Two-stage PPT adversary `(A1, A2)` for Goldwasser–Micali semantic security
(indistinguishability of encryptions of chosen equal-length messages). -/
structure SemSecAdv where
  a1 : PPTAlg
  a2 : PPTAlg

/-- Whether adversary `(A1, A2)` outputs `[true]` when given the encryption of `m_b`
(`b = false` chooses `m0`, `b = true` chooses `m1`) on randomness `(rGen, rA1, rEnc, rA2)`. -/
def advDistinguishes (S : SymEncScheme) (A : SemSecAdv) (n : Nat) (b : Bool)
    (omega : List Bool) : Bool :=
  let rG := S.gen.randBound n
  let r1 := A.a1.randBound n
  let maxMsgLen := A.a1.timeBound n
  let rE := S.enc.randBound (n + maxMsgLen)
  let rGen := omega.take rG
  let rest1 := omega.drop rG
  let rA1 := rest1.take r1
  let rest2 := rest1.drop r1
  let rEncAll := rest2.take rE
  let rA2 := rest2.drop rE
  match evalDet A.a1.tm (encodeBitstring (unary n) ++ encodeBitstring rA1) (A.a1.timeBound n) with
  | none => false
  | some out1 =>
    match decodeTriple out1 with
    | none => false
    | some (m0, m1, st) =>
      if m0.length != m1.length then
        false
      else
        let msg := if b then m1 else m0
        let rEnc := rEncAll.take (S.enc.randBound (n + msg.length))
        match runGen S n rGen with
        | none => false
        | some key =>
          match runEnc S n key msg rEnc with
          | none => false
          | some ct =>
            let inp2 :=
              encodeBitstring (unary n) ++
              encodeBitstring st ++
              encodeBitstring ct ++
              encodeBitstring rA2
            evalDet A.a2.tm inp2 (A.a2.timeBound (n + st.length + ct.length)) == some [true]

/-- Existence of a semantically secure private-key probabilistic encryption scheme for
arbitrary polynomial-length messages:
1. Correctness: for every polynomial length bound `cM * (n + 1) ^ kM` and every message `m`
   of length at most that bound, `Dec(k, Enc(k, m)) = m` fails with negligible probability.
2. Semantic security (IND): for every PPT adversary `(A1, A2)` choosing two equal-length
   messages `(m0, m1)`, `|Pr[A2(st, Enc(k, m0)) = 1] - Pr[A2(st, Enc(k, m1)) = 1]|` is
   negligible in `n`. -/
def ExistsSemSecEnc : Prop :=
  ∃ S : SymEncScheme,
    (∀ (cM kM d : Nat), ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∀ m : List Bool, m.length ≤ cM * (n + 1) ^ kM →
        let rG := S.gen.randBound n
        let rE := S.enc.randBound (n + m.length)
        let errCount :=
          (allBitstrings (rG + rE)).countP (fun omega =>
            let rGen := omega.take rG
            let rEnc := omega.drop rG
            match runGen S n rGen with
            | none => true
            | some key =>
              match runEnc S n key m rEnc with
              | none => true
              | some ct => runDec S n key ct != some m)
        errCount * (n + 1) ^ d ≤ 2 ^ (rG + rE)) ∧
    (∀ (A : SemSecAdv) (d : Nat), ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      let maxMsgLen := A.a1.timeBound n
      let maxCtLen := S.enc.timeBound (n + maxMsgLen)
      let totalR :=
        S.gen.randBound n +
        A.a1.randBound n +
        S.enc.randBound (n + maxMsgLen) +
        A.a2.randBound (n + maxMsgLen + maxCtLen)
      let space := allBitstrings totalR
      let cnt0 := space.countP (fun omega => advDistinguishes S A n false omega)
      let cnt1 := space.countP (fun omega => advDistinguishes S A n true omega)
      Int.natAbs ((cnt0 : Int) - (cnt1 : Int)) * (n + 1) ^ d ≤ 2 ^ totalR)

/-- **CS-C-CRYP-0260**: Does `P ≠ NP` imply the existence of a semantically secure
probabilistic encryption scheme? -/
def OpenProblem : Prop :=
  PNeqNP → ExistsSemSecEnc

end Boundless.Curated.CS_C_CRYP_0260
