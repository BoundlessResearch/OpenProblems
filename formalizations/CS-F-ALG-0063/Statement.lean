import Mathlib.Data.Nat.Prime.Basic

/-!
Open Problem CS-F-ALG-0063:
Can a prime between N and 2N be found deterministically in time polynomial
in log N?

Primary sources:
- D. H. J. Polymath,
  "Deterministic methods to find primes",
  Mathematics of Computation 81 (2012), 1233-1246, arXiv:1009.3956.
- Lijie Chen, Zhenjian Lu, Igor C. Oliveira, Hanlin Ren, and Rahul Santhanam,
  "Polynomial-Time Pseudodeterministic Construction of Primes",
  arXiv:2305.15140 (2023).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_ALG_0063

/-- Single-step head movement on a Turing machine tape. -/
inductive TapeMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset for a single tape-head movement. -/
def moveDelta : TapeMove → ℤ
  | TapeMove.left => -1
  | TapeMove.stay => 0
  | TapeMove.right => 1

/-- Standard LSB-first binary encoding of a natural number `n` with length
`⌊log₂ n⌋ + 1` (and `[false]` for `0`). -/
def encodeNatBinAux : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n =>
    if n < 2 then [n == 1]
    else (n % 2 == 1) :: encodeNatBinAux fuel (n / 2)

/-- Binary bit-string encoding of `n : ℕ`. -/
def encodeNatBin (n : ℕ) : List Bool :=
  encodeNatBinAux (n + 1) n

/-- Decode an LSB-first binary bit-string back to `ℕ`. -/
def decodeNatBin : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBin bs

/-- A deterministic multitape Turing machine over a finite alphabet containing
blank (`0`), bit `0` (`1`), bit `1` (`2`), and optional auxiliary work symbols. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlphabet : 3 ≤ alphabetSize
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates →
    (Fin numTapes → Fin alphabetSize) →
    Fin numStates × (Fin numTapes → Fin alphabetSize × TapeMove)

/-- Instantaneous configuration of `M : DetTM`. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → Fin M.alphabetSize
  heads : Fin M.numTapes → ℤ

/-- Encode a Boolean bit into the tape alphabet (`false ↦ 1`, `true ↦ 2`). -/
def bitSymbol (M : DetTM) (b : Bool) : Fin M.alphabetSize :=
  if b then ⟨2, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
  else ⟨1, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩

/-- Initial configuration with `input` written on tape `0` starting at cell `0`,
all other cells blank (`0`), all heads at `0`, and control in state `0`. -/
def initConfig (M : DetTM) (input : List Bool) : Config M where
  state := ⟨0, M.hStates⟩
  tapes := fun i pos =>
    if i.val = 0 then
      match pos with
      | Int.ofNat k =>
        match input[k]? with
        | some b => bitSymbol M b
        | none => ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
      | Int.negSucc _ => ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
    else ⟨0, Nat.lt_of_lt_of_le (by decide) M.hAlphabet⟩
  heads := fun _ => 0

/-- Single deterministic transition step (halted configurations remain fixed). -/
def stepConfig (M : DetTM) (c : Config M) : Config M :=
  if M.isHalt c.state then c
  else
    let read : Fin M.numTapes → Fin M.alphabetSize := fun i => c.tapes i (c.heads i)
    let res := M.transition c.state read
    let nextState := res.1
    let actions := res.2
    let nextTapes : Fin M.numTapes → ℤ → Fin M.alphabetSize := fun i pos =>
      if pos = c.heads i then (actions i).1 else c.tapes i pos
    let nextHeads : Fin M.numTapes → ℤ := fun i =>
      c.heads i + moveDelta (actions i).2
    ⟨nextState, nextTapes, nextHeads⟩

/-- Configuration of `M` on `input` after `t` steps. -/
def runTM (M : DetTM) (input : List Bool) : ℕ → Config M
  | 0 => initConfig M input
  | t + 1 => stepConfig M (runTM M input t)

/-- Read contiguous bit symbols (`1` = `false`, `2` = `true`) from tape `0`
starting at cell `pos`, stopping at the first non-bit symbol (such as blank `0`),
up to at most `fuel` cells. -/
def readBitsAux (M : DetTM) (c : Config M) : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, pos =>
    let sym := (c.tapes ⟨0, M.hTapes⟩ (Int.ofNat pos)).val
    if sym = 1 then false :: readBitsAux M c fuel (pos + 1)
    else if sym = 2 then true :: readBitsAux M c fuel (pos + 1)
    else []

/-- Read the binary output written at the start of tape `0`. -/
def readOutputNat (M : DetTM) (c : Config M) (bound : ℕ) : ℕ :=
  decodeNatBin (readBitsAux M c bound 0)

/-- Open Problem CS-F-ALG-0063 (Polymath4):
Is there a deterministic multitape Turing machine `M` running in time polynomial
in the binary length of `N` (`(log N)^{O(1)}`) that, given any integer `N ≥ 2`
in binary, outputs a prime `p` satisfying `N < p ≤ 2 * N`? -/
def OpenProblem : Prop :=
  ∃ (M : DetTM) (C d : ℕ),
    ∀ N : ℕ, 2 ≤ N →
      let input := encodeNatBin N
      let T := C * (input.length + 1) ^ d
      let finalCfg := runTM M input T
      let p := readOutputNat M finalCfg (T + input.length + 1)
      M.isHalt finalCfg.state = true ∧
      Nat.Prime p ∧
      N < p ∧
      p ≤ 2 * N

end Boundless.Curated.CS_F_ALG_0063
