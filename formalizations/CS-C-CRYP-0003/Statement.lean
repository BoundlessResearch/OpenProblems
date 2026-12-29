import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Totient

/-!
# CS-C-CRYP-0003: Is breaking RSA as hard as factoring?

Let `N = p * q` be a product of two distinct primes and `e` an exponent coprime to `φ(N)`.
The RSA problem asks, given `(N, e, y)` with `y ∈ (ℤ/Nℤ)*`, to find `x` satisfying
`x^e ≡ y (mod N)`. This problem asks whether there exists a probabilistic polynomial-time
oracle reduction that factors every RSA modulus `N = p * q` (with probability at least `2/3`)
given black-box access to any valid RSA oracle for `N` (allowing the reduction to choose
valid exponents `e` coprime to `φ(N)` and residues `y` coprime to `N`).

References:
- D. Boneh and R. Venkatesan, "Breaking RSA may not be equivalent to factoring",
  EUROCRYPT 1998.
- D. Aggarwal and U. Maurer, "Breaking RSA Generically is Equivalent to Factoring",
  EUROCRYPT 2009 (IACR ePrint 2008/260; IEEE Trans. Inf. Theory 2016).
-/

namespace Boundless.Curated.CS_C_CRYP_0003

/-- Single-tape deterministic Turing machine over `{none, some false, some true}`
with halting state `0` and initial state `1`. -/
structure DetTM where
  numStates : Nat
  transition : Nat → Option Bool → Nat × Option Bool × Int

/-- Instantaneous configuration of a `DetTM`. -/
structure TMConfig where
  state : Nat
  head : Int
  tape : Int → Option Bool

/-- Single transition step of a `DetTM`. -/
def tmStep (M : DetTM) (cfg : TMConfig) : TMConfig :=
  if cfg.state = 0 then cfg
  else
    let (nextState, writeSym, move) := M.transition cfg.state (cfg.tape cfg.head)
    let newHead :=
      if move < 0 then cfg.head - 1
      else if move > 0 then cfg.head + 1
      else cfg.head
    { state := nextState
      head := newHead
      tape := fun pos => if pos = cfg.head then writeSym else cfg.tape pos }

/-- Run a `DetTM` for `t` steps. -/
def tmRun (M : DetTM) : Nat → TMConfig → TMConfig
  | 0, cfg => cfg
  | t + 1, cfg => tmRun M t (tmStep M cfg)

/-- Initial tape holding `input` at cells `0, ..., input.length - 1`. -/
def initConfig (input : List Bool) : TMConfig :=
  { state := 1
    head := 0
    tape := fun pos =>
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some b => some b
        | none => none
      else none }

/-- Read contiguous non-blank output bits starting from tape cell `0` up to bound `fuel`. -/
def readOutputAux (tape : Int → Option Bool) (pos : Nat) : Nat → List Bool
  | 0 => []
  | fuel + 1 =>
      match tape (pos : Int) with
      | none => []
      | some b => b :: readOutputAux tape (pos + 1) fuel

/-- Run `M` on `input` for at most `steps` steps; returns `some out` iff `M` halts. -/
def runTM (M : DetTM) (steps : Nat) (input : List Bool) : Option (List Bool) :=
  let finalCfg := tmRun M steps (initConfig input)
  if finalCfg.state = 0 then
    some (readOutputAux finalCfg.tape 0 (steps + input.length + 1))
  else
    none

/-- Prefix-free binary encoding of a bitstring: each bit is doubled and terminated by `[false, true]`. -/
def encodeBitstring (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [b, b]) ++ [false, true]

/-- Little-endian binary representation of a natural number. -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Decode a little-endian bit list to a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Decode one prefix-free encoded bitstring, returning `(decoded, rest)` if well-formed. -/
def decodeBitstring : List Bool → Option (List Bool × List Bool)
  | false :: true :: rest => some ([], rest)
  | b1 :: b2 :: rest =>
      if b1 == b2 then
        match decodeBitstring rest with
        | some (bs, rem) => some (b1 :: bs, rem)
        | none => none
      else none
  | _ => none

/-- Prefix-free encoding of a natural number. -/
def encodeNat (k : Nat) : List Bool :=
  encodeBitstring (natToBits k)

/-- Decode one prefix-free natural number, returning `(k, rest)`. -/
def decodeNat (bs : List Bool) : Option (Nat × List Bool) :=
  match decodeBitstring bs with
  | some (bits, rem) => some (bitsToNat bits, rem)
  | none => none

/-- Decode a pair of prefix-free natural numbers `(e, y)`. -/
def decodeNatPair (bs : List Bool) : Option (Nat × Nat) :=
  match decodeNat bs with
  | some (e, rem) =>
      match decodeNat rem with
      | some (y, _) => some (e, y)
      | none => none
  | none => none

/-- Bit-length of `N` (at least `1`). -/
def bitLen (N : Nat) : Nat :=
  Nat.max 1 (Nat.log2 N + 1)

/-- `N` is an RSA modulus: a product of two distinct prime numbers `p` and `q`. -/
def IsRSAModulus (N : Nat) : Prop :=
  ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ N = p * q

/-- `O : Nat → Nat → Nat` is a valid RSA oracle for modulus `N`: for every exponent `e ≥ 2`
coprime to `φ(N)` and every residue `y < N` coprime to `N`, `O e y` returns an `e`-th root
of `y` modulo `N`. -/
def IsRSAOracle (N : Nat) (O : Nat → Nat → Nat) : Prop :=
  ∀ e y : Nat,
    2 ≤ e → Nat.Coprime e (Nat.totient N) →
    y < N → Nat.Coprime y N →
    O e y < N ∧ (O e y) ^ e % N = y % N

/-- Encode the reduction's state `(N, coins, oracleHistory)` for the next adaptive round. -/
def encodeRoundInput (N : Nat) (coins : List Bool) (hist : List (Nat × Nat × Nat)) : List Bool :=
  encodeNat N ++
  encodeBitstring coins ++
  hist.flatMap (fun (e, y, x) => encodeNat e ++ encodeNat y ++ encodeNat x)

/-- Run an adaptive oracle reduction `M` with RSA oracle `O` on modulus `N` and random coins
`coins` for at most `rounds` adaptive oracle queries and `stepBound` TM steps per round.
In each round, if `M` outputs `false :: rest` it terminates and decodes a candidate factor;
if `M` outputs `true :: rest` it decodes an oracle query `(e, y)`, queries `O e y` (if valid,
else `0`), appends `(e, y, ans)` to the transcript, and continues. -/
def runReduction (M : DetTM) (O : Nat → Nat → Nat) (N : Nat) (coins : List Bool)
    (stepBound : Nat) : Nat → List (Nat × Nat × Nat) → Option Nat
  | 0, _ => none
  | rounds + 1, hist =>
      match runTM M stepBound (encodeRoundInput N coins hist) with
      | some (false :: rest) =>
          match decodeNat rest with
          | some (d, _) => some d
          | none => none
      | some (true :: rest) =>
          match decodeNatPair rest with
          | some (e, y) =>
              let ans :=
                if 2 ≤ e ∧ Nat.Coprime e (Nat.totient N) ∧ y < N ∧ Nat.Coprime y N then
                  O e y
                else 0
              runReduction M O N coins stepBound rounds (hist ++ [(e, y, ans)])
          | none => none
      | _ => none

/-- **CS-C-CRYP-0003 (Is breaking RSA as hard as factoring?)**:
Does there exist a probabilistic polynomial-time adaptive oracle reduction `M` that, for
every RSA modulus `N = p * q` and every valid RSA oracle `O` for `N`, outputs a nontrivial
factor `d` of `N` (`1 < d < N`, `d ∣ N`) with probability at least `2/3` over its random
coins, using polynomially many steps, rounds, and random bits in `bitLen N`? -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (rFn qFn tFn : Nat → Nat) (c k : Nat),
    (∀ L ≥ 1, rFn L ≤ c * L ^ k ∧ qFn L ≤ c * L ^ k ∧ tFn L ≤ c * L ^ k) ∧
    (∀ (N : Nat), IsRSAModulus N →
      ∀ (O : Nat → Nat → Nat), IsRSAOracle N O →
        let L := bitLen N
        let r := rFn L
        let q := qFn L
        let t := tFn L
        ((Finset.univ.filter (fun coins : Fin r → Bool =>
          (match runReduction M O N (List.ofFn coins) t q [] with
          | some d => decide (1 < d ∧ d < N ∧ d ∣ N)
          | none => false) = true)).card : ℝ) / ((2 : ℝ) ^ r) ≥ (2 : ℝ) / 3)

end Boundless.Curated.CS_C_CRYP_0003
