/-!
# CS-C-CRYP-0253: Do one-way functions imply public-key encryption (Minicrypt vs. Cryptomania)?

Primary sources:
- Mohammed Barhoush and Amit Behera,
  *Quantum Cryptomania with Classical Communication without One-Way Functions*,
  arXiv:2610.32145 (2026), Section 1.2.
- Russell Impagliazzo and Steven Rudich,
  *Limits on the Provable Consequences of One-Way Permutations*,
  STOC 1989 (https://dl.acm.org/doi/10.1145/73007.73012).
- Russell Impagliazzo,
  *A Personal View of Average-Case Complexity*,
  Structure in Complexity Theory 1995 (https://ieeexplore.ieee.org/document/514853).

Problem statement:
Does the existence of a one-way function imply the existence of an IND-CPA-secure public-key
encryption scheme?
-/

namespace Boundless.Curated.CS_C_CRYP_0253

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

/-- Decode a length-prefixed pair of bitstrings `(a, b)` encoded as
`encodeSelfDelimNat a.length ++ a ++ b`. -/
def decodePair (bs : List Bool) : Option (List Bool × List Bool) :=
  match decodeSelfDelimNatAux 0 1 bs with
  | none => none
  | some (lenA, rest) =>
    if lenA ≤ rest.length then
      some (rest.take lenA, rest.drop lenA)
    else
      none

/-- Prefix-free encoding of a bitstring via its self-delimiting length followed by its bits. -/
def encodeBitstring (bs : List Bool) : List Bool :=
  encodeSelfDelimNat bs.length ++ bs

/-- Unary security parameter `1^n`. -/
def unary (n : Nat) : List Bool :=
  List.replicate n true

/-- Enumeration of all `2^len` bitstrings of length `len` (uniform sample space `{0, 1}^len`). -/
def allBitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBitstrings k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- A probabilistic polynomial-time (PPT) algorithm: a deterministic Turing machine together
with polynomial bounds on its random-tape length and running time in the security parameter `n`. -/
structure PPTAlg where
  tm : DetTM
  cRand : Nat
  kRand : Nat
  cTime : Nat
  kTime : Nat

def PPTAlg.randLen (A : PPTAlg) (n : Nat) : Nat :=
  A.cRand * (n + 1) ^ A.kRand

def PPTAlg.timeBound (A : PPTAlg) (n : Nat) : Nat :=
  A.cTime * (n + 1) ^ A.kTime

/-- Evaluate a deterministic polynomial-time machine `M` on `input` within `t` steps;
returns `some out` if `M` halts in `accept` within `t` steps, and `none` otherwise. -/
def evalDet (M : DetTM) (input : List Bool) (t : Nat) : Option (List Bool) :=
  let cfg := runSteps M input t
  if cfg.state == M.accept then
    some (readTapeOutput cfg.tape t)
  else
    none

/-- Existence of a (strong) one-way function `f : {0, 1}^* → {0, 1}^*`:
1. `f` is computable in deterministic polynomial time `cF * (x.length + 1) ^ kF`.
2. Every PPT adversary `A`, given `(1^n, f(x))` for uniform `x ∈ {0, 1}^n` and uniform
   randomness `r ∈ {0, 1}^{A.randLen n}`, finds any preimage `x'` with `f(x') = f(x)`
   with negligible probability in `n`. -/
def ExistsOWF : Prop :=
  ∃ (Mf : DetTM) (cF kF : Nat),
    let evalF (x : List Bool) : Option (List Bool) :=
      evalDet Mf x (cF * (x.length + 1) ^ kF)
    (∀ x : List Bool, (evalF x).isSome) ∧
    ∀ A : PPTAlg, ∀ d : Nat, ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      let rLen := A.randLen n
      let tA := A.timeBound n
      let invertCount :=
        (allBitstrings (n + rLen)).countP (fun omega =>
          let x := omega.take n
          let coins := omega.drop n
          match evalF x with
          | none => false
          | some y =>
            let advInput := encodeBitstring (unary n) ++ encodeBitstring y ++ encodeBitstring coins
            match evalDet A.tm advInput tA with
            | none => false
            | some x' => evalF x' == some y)
      invertCount * (n + 1) ^ d ≤ 2 ^ (n + rLen)

/-- A public-key bit-encryption scheme `(Gen, Enc, Dec)` with polynomial-time algorithms.
(`Gen` outputs `encodeBitstring pk ++ sk`, decoded via `decodePair`.) -/
structure PKEScheme where
  gen : PPTAlg
  enc : PPTAlg
  dec : DetTM
  cDec : Nat
  kDec : Nat

def PKEScheme.decTime (S : PKEScheme) (n : Nat) : Nat :=
  S.cDec * (n + 1) ^ S.kDec

/-- Run `Gen(1^n; rGen)` and parse `(pk, sk)`. -/
def runGen (S : PKEScheme) (n : Nat) (rGen : List Bool) : Option (List Bool × List Bool) :=
  let inp := encodeBitstring (unary n) ++ encodeBitstring rGen
  match evalDet S.gen.tm inp (S.gen.timeBound n) with
  | none => none
  | some out => decodePair out

/-- Run `Enc(1^n, pk, m; rEnc)`. -/
def runEnc (S : PKEScheme) (n : Nat) (pk : List Bool) (m : Bool) (rEnc : List Bool) :
    Option (List Bool) :=
  let inp := encodeBitstring (unary n) ++ encodeBitstring pk ++ [m] ++ encodeBitstring rEnc
  evalDet S.enc.tm inp (S.enc.timeBound n)

/-- Run `Dec(1^n, sk, ct)`. -/
def runDec (S : PKEScheme) (n : Nat) (sk ct : List Bool) : Option (List Bool) :=
  let inp := encodeBitstring (unary n) ++ encodeBitstring sk ++ encodeBitstring ct
  evalDet S.dec inp (S.decTime n)

/-- Whether adversary `A` outputs `[true]` on `(1^n, pk, Enc(pk, b))` under randomness
`(rGen, rEnc, rAdv)`. -/
def advOutputsTrue (S : PKEScheme) (A : PPTAlg) (n : Nat) (b : Bool) (omega : List Bool) : Bool :=
  let rG := S.gen.randLen n
  let rE := S.enc.randLen n
  let rGen := omega.take rG
  let rest := omega.drop rG
  let rEnc := rest.take rE
  let rAdv := rest.drop rE
  match runGen S n rGen with
  | none => false
  | some (pk, _) =>
    match runEnc S n pk b rEnc with
    | none => false
    | some ct =>
      let advInput :=
        encodeBitstring (unary n) ++ encodeBitstring pk ++ encodeBitstring ct ++ encodeBitstring rAdv
      evalDet A.tm advInput (A.timeBound n) == some [true]

/-- Existence of an IND-CPA-secure public-key encryption scheme (bit-encryption formulation,
equivalent by a standard hybrid argument to multi-bit IND-CPA PKE):
1. Correctness: for every bit `m : Bool`, `Dec(sk, Enc(pk, m)) = [m]` fails with at most
   negligible probability in `n`.
2. IND-CPA security: for every PPT adversary `A`,
   `|Pr[A(1^n, pk, Enc(pk, false)) = 1] - Pr[A(1^n, pk, Enc(pk, true)) = 1]|` is negligible
   in `n`. -/
def ExistsINDCPAPKE : Prop :=
  ∃ S : PKEScheme,
    (∀ (m : Bool) (d : Nat), ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      let rG := S.gen.randLen n
      let rE := S.enc.randLen n
      let errCount :=
        (allBitstrings (rG + rE)).countP (fun omega =>
          let rGen := omega.take rG
          let rEnc := omega.drop rG
          match runGen S n rGen with
          | none => true
          | some (pk, sk) =>
            match runEnc S n pk m rEnc with
            | none => true
            | some ct => runDec S n sk ct != some [m])
      errCount * (n + 1) ^ d ≤ 2 ^ (rG + rE)) ∧
    (∀ (A : PPTAlg) (d : Nat), ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      let totalR := S.gen.randLen n + S.enc.randLen n + A.randLen n
      let space := allBitstrings totalR
      let cnt0 := space.countP (fun omega => advOutputsTrue S A n false omega)
      let cnt1 := space.countP (fun omega => advOutputsTrue S A n true omega)
      Int.natAbs ((cnt0 : Int) - (cnt1 : Int)) * (n + 1) ^ d ≤ 2 ^ totalR)

/-- **CS-C-CRYP-0253**: Does the existence of one-way functions imply the existence of an
IND-CPA-secure public-key encryption scheme (Minicrypt vs. Cryptomania)? -/
def OpenProblem : Prop :=
  ExistsOWF → ExistsINDCPAPKE

end Boundless.Curated.CS_C_CRYP_0253
