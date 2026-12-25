/-!
Open Problem CS-F-CPLX-0190:
Is NL = UL, i.e. can nondeterministic logspace computation be made unambiguous?

Primary sources:
- Reinhardt and Allender, "Making Nondeterminism Unambiguous"
  (ECCC TR97-014; SIAM J. Comput. 2000).
- Pavan, Tewari, and Vinodchandran (arXiv:1001.2034).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_CPLX_0190

/-- Tape head movement directions. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Binary bit-length of a natural number (`⌊log_2 n⌋ + 1` for `n ≥ 1`, and `1` for `n = 0`). -/
def bitLenFuel : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => 1 + bitLenFuel fuel (n / 2)

def bitLen (n : Nat) : Nat :=
  if n = 0 then 1 else bitLenFuel (n + 1) n

/-- A standard two-tape nondeterministic logspace Turing machine with:
    - a read-only input tape over `{0 = endmarker/blank, 1 = false, 2 = true}`,
    - a read-write work tape over `Fin workAlpha` (`2 ≤ workAlpha`, `0` = blank),
    - binary nondeterministic choice `Bool` at each transition step. -/
structure LogSpaceNTM where
  numStates : Nat
  workAlpha : Nat
  hWork : 2 ≤ workAlpha
  startState : Fin numStates
  acceptState : Fin numStates
  rejectState : Fin numStates
  hDistinct : acceptState ≠ rejectState
  delta : Fin numStates -> Fin 3 -> Fin workAlpha -> Bool ->
    Fin numStates × Move × Fin workAlpha × Move

/-- Configuration of a two-tape logspace NTM. -/
structure NTMConfig (M : LogSpaceNTM) where
  state : Fin M.numStates
  inHead : Int
  workHead : Int
  workTape : Int -> Fin M.workAlpha

/-- Read symbol on the read-only input tape at position `pos`
    (`1` = `false`, `2` = `true`, `0` = endmarker/blank outside `[0, x.length)`). -/
def readInput (x : List Bool) (pos : Int) : Fin 3 :=
  if h0 : 0 ≤ pos then
    let idx := pos.toNat
    if h1 : idx < x.length then
      if x[idx] then ⟨2, by omega⟩ else ⟨1, by omega⟩
    else
      ⟨0, by omega⟩
  else
    ⟨0, by omega⟩

/-- Move a tape head by one cell. -/
def moveHead (pos : Int) : Move -> Int
  | Move.left => pos - 1
  | Move.stay => pos
  | Move.right => pos + 1

/-- Initial configuration of `M` on binary input `x`. -/
def initConfig (M : LogSpaceNTM) : NTMConfig M :=
  have _ := M.hWork
  { state := M.startState
    inHead := 0
    workHead := 0
    workTape := fun _ => ⟨0, by omega⟩ }

/-- One nondeterministic transition step of `M` on input `x` following branch choice `b`. -/
def stepNTM (M : LogSpaceNTM) (x : List Bool) (cfg : NTMConfig M) (b : Bool) : NTMConfig M :=
  let inSym := readInput x cfg.inHead
  let workSym := cfg.workTape cfg.workHead
  let (nextState, inDir, writeSym, workDir) := M.delta cfg.state inSym workSym b
  let nextTape := fun p => if p = cfg.workHead then writeSym else cfg.workTape p
  { state := nextState
    inHead := moveHead cfg.inHead inDir
    workHead := moveHead cfg.workHead workDir
    workTape := nextTape }

/-- Configuration `cfg` respects the logarithmic work-space bound `c * bitLen (x.length + 1)`
    and keeps the input head within the input tape with its two endmarkers `[-1, x.length]`. -/
def inLogSpace {M : LogSpaceNTM} (c : Nat) (x : List Bool) (cfg : NTMConfig M) : Prop :=
  (-1 : Int) ≤ cfg.inHead ∧
  cfg.inHead ≤ (x.length : Int) ∧
  0 ≤ cfg.workHead ∧
  cfg.workHead.toNat < c * bitLen (x.length + 1)

/-- `isAcceptingFrom M c x cfg path` holds iff `path` is a minimal accepting computation
    starting from `cfg` that stays within the `c * bitLen (x.length + 1)` work-space bound
    at every step, never enters `acceptState` or `rejectState` before the final step, and
    ends in `acceptState`. Minimality prevents trivial extensions of an accepting path from
    being counted as distinct accepting paths. -/
def isAcceptingFrom (M : LogSpaceNTM) (c : Nat) (x : List Bool) :
    NTMConfig M -> List Bool -> Prop
  | cfg, [] => inLogSpace c x cfg ∧ cfg.state = M.acceptState
  | cfg, b :: bs =>
      inLogSpace c x cfg ∧
      cfg.state ≠ M.acceptState ∧
      cfg.state ≠ M.rejectState ∧
      isAcceptingFrom M c x (stepNTM M x cfg b) bs

/-- `path` is a valid `c`-logspace accepting computation path of `M` on input `x`. -/
def isAcceptingPath (M : LogSpaceNTM) (c : Nat) (x : List Bool) (path : List Bool) : Prop :=
  isAcceptingFrom M c x (initConfig M) path

/-- A language `L : List Bool -> Prop` belongs to `NL` iff some logspace NTM decides `L`. -/
def inNL (L : List Bool -> Prop) : Prop :=
  ∃ (M : LogSpaceNTM) (c : Nat), 1 ≤ c ∧
    ∀ x : List Bool, L x ↔ ∃ path : List Bool, isAcceptingPath M c x path

/-- A language `L : List Bool -> Prop` belongs to `UL` iff some unambiguous logspace NTM
    (having at most one accepting computation path on every input `x`) decides `L`. -/
def inUL (L : List Bool -> Prop) : Prop :=
  ∃ (M : LogSpaceNTM) (c : Nat), 1 ≤ c ∧
    (∀ x p1 p2, isAcceptingPath M c x p1 -> isAcceptingPath M c x p2 -> p1 = p2) ∧
    (∀ x : List Bool, L x ↔ ∃ path : List Bool, isAcceptingPath M c x path)

/-- Open Problem CS-F-CPLX-0190:
    Does `NL = UL`, i.e., is every language in `NL` also in `UL`? -/
def OpenProblem : Prop :=
  ∀ L : List Bool -> Prop, inNL L -> inUL L

end Boundless.Curated.CS_F_CPLX_0190
