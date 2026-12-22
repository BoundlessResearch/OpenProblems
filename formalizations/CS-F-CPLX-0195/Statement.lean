import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log

/-!
# CS-F-CPLX-0195 — $\mathsf{NC}^1$ versus $\mathsf{L}$: can every logspace language be decided by polynomial-size formulas of logarithmic depth?

Let $\mathsf{L}$ be the class of binary languages decided by deterministic Turing machines
with a read-only input tape and $O(\log n)$ work space, and let $\mathsf{NC}^1$ be the
class of binary languages decided by logspace-uniform families of fan-in-2 Boolean
formulas (equivalently, fan-in-2 circuits) of polynomial size and $O(\log n)$ depth.
By Borodin's theorem, $\mathsf{NC}^1 \subseteq \mathsf{L}$. Is $\mathsf{L} \subseteq \mathsf{NC}^1$,
i.e., is $\mathsf{NC}^1 = \mathsf{L}$?

## References
- Allan Borodin,
  *On relating time and space to size and depth*,
  SIAM Journal on Computing 6(4), pp. 733–744 (1977).
- Sanjeev Arora and Boaz Barak,
  *Computational Complexity: A Modern Approach*,
  Cambridge University Press (2009), Sections 6.2.1, 6.7.1–6.7.2.
-/

namespace Boundless.Curated.CS_F_CPLX_0195

/-- A fan-in-2 Boolean formula over `n` variables (`Fin n`) with constants, unary `neg`,
and binary `and`/`or`. Every fan-in-2 Boolean circuit of depth $d$ unwinds into a
`BoolFormula n` of depth $d$ and leaf size at most $2^d$. -/
inductive BoolFormula (n : ℕ) where
  | const : Bool → BoolFormula n
  | var : Fin n → BoolFormula n
  | neg : BoolFormula n → BoolFormula n
  | and : BoolFormula n → BoolFormula n → BoolFormula n
  | or : BoolFormula n → BoolFormula n → BoolFormula n

/-- Exact evaluation of a Boolean formula on `x : Fin n → Bool`. -/
def BoolFormula.eval {n : ℕ} : BoolFormula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .neg φ, x => !(φ.eval x)
  | .and φ ψ, x => φ.eval x && ψ.eval x
  | .or φ ψ, x => φ.eval x || ψ.eval x

/-- Leaf size of a Boolean formula. -/
def BoolFormula.leafSize {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg φ => φ.leafSize
  | .and φ ψ => φ.leafSize + ψ.leafSize
  | .or φ ψ => φ.leafSize + ψ.leafSize

/-- Depth of a Boolean formula. -/
def BoolFormula.depth {n : ℕ} : BoolFormula n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .neg φ => φ.depth + 1
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1). -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Prefix-free canonical encoding of a `BoolFormula n` using tape symbols `1..8`
(`0` is reserved for blank). -/
def encodeFormula {n : ℕ} : BoolFormula n → List ℕ
  | .const false => [3]
  | .const true => [4]
  | .var i => 5 :: encodeNatBin i.val ++ [8]
  | .neg φ => 6 :: encodeFormula φ
  | .and φ ψ => 7 :: encodeFormula φ ++ encodeFormula ψ
  | .or φ ψ => 8 :: encodeFormula φ ++ encodeFormula ψ

/-- Encode a Boolean input string `x : Fin n → Bool` using `1` (`false`) and `2` (`true`). -/
def encodeBits (n : ℕ) (x : Fin n → Bool) : List ℕ :=
  (List.finRange n).map fun i => if x i then 2 else 1

/-- Head movement direction on a Turing machine tape. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic two-tape logspace decider (`LogSpaceDecider`) with a strictly
read-only input tape (head clamped to `[0, input.length]`) and a single read/write work
tape. -/
structure LogSpaceDecider where
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 3 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  isAccept : Fin numStates → Bool
  transition :
    Fin numStates → Fin alphabetSize → Fin alphabetSize →
      Fin numStates × Move × Fin alphabetSize × Move

/-- Runtime configuration of a `LogSpaceDecider`. -/
structure DeciderConfig (M : LogSpaceDecider) where
  state : Fin M.numStates
  inputHead : ℤ
  workTape : ℤ → ℕ
  workHead : ℤ

/-- Read the symbol at `pos` on a read-only input tape (`0` outside `[0, input.length)`). -/
def readInput (input : List ℕ) (pos : ℤ) : ℕ :=
  if 0 ≤ pos then
    match input[pos.toNat]? with
    | some sym => sym
    | none => 0
  else 0

/-- Initial configuration of a `LogSpaceDecider`. -/
def LogSpaceDecider.initConfig (M : LogSpaceDecider) : DeciderConfig M where
  state := M.initState
  inputHead := 0
  workTape := fun _ => 0
  workHead := 0

/-- Single deterministic step of a `LogSpaceDecider` (idempotent once halted; `inputHead`
clamped to `[0, input.length]`). -/
def LogSpaceDecider.step (M : LogSpaceDecider) (input : List ℕ) (cfg : DeciderConfig M) :
    DeciderConfig M :=
  if M.isHalt cfg.state then
    cfg
  else
    let inRaw := readInput input cfg.inputHead
    let inSym : Fin M.alphabetSize :=
      if h : inRaw < M.alphabetSize then ⟨inRaw, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let wkRaw := cfg.workTape cfg.workHead
    let wkSym : Fin M.alphabetSize :=
      if h : wkRaw < M.alphabetSize then ⟨wkRaw, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, inMove, writeSym, wkMove) := M.transition cfg.state inSym wkSym
    let nextInHead := max 0 (min (input.length : ℤ) (cfg.inputHead + inMove.delta))
    { state := nextState
      inputHead := nextInHead
      workTape := fun pos => if pos = cfg.workHead then writeSym.val else cfg.workTape pos
      workHead := cfg.workHead + wkMove.delta }

/-- Run `M` on `input` for `t` steps. -/
def LogSpaceDecider.run (M : LogSpaceDecider) (input : List ℕ) : ℕ → DeciderConfig M
  | 0 => M.initConfig
  | t + 1 => M.step input (M.run input t)

/-- A deterministic logspace transducer (`LogSpaceTransducer`) with a strictly read-only
input tape (head clamped to `[0, input.length]`), a single read/write work tape, and a
write-only append-only output stream (`out : List ℕ`). -/
structure LogSpaceTransducer where
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 9 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → Fin alphabetSize → Fin alphabetSize →
      Fin numStates × Move × Fin alphabetSize × Move × Option (Fin alphabetSize)

/-- Runtime configuration of a `LogSpaceTransducer`. -/
structure TransducerConfig (U : LogSpaceTransducer) where
  state : Fin U.numStates
  inputHead : ℤ
  workTape : ℤ → ℕ
  workHead : ℤ
  out : List ℕ

/-- Initial configuration of a `LogSpaceTransducer`. -/
def LogSpaceTransducer.initConfig (U : LogSpaceTransducer) : TransducerConfig U where
  state := U.initState
  inputHead := 0
  workTape := fun _ => 0
  workHead := 0
  out := []

/-- Single deterministic step of a `LogSpaceTransducer` (idempotent once halted). -/
def LogSpaceTransducer.step (U : LogSpaceTransducer) (input : List ℕ)
    (cfg : TransducerConfig U) : TransducerConfig U :=
  if U.isHalt cfg.state then
    cfg
  else
    let inRaw := readInput input cfg.inputHead
    let inSym : Fin U.alphabetSize :=
      if h : inRaw < U.alphabetSize then ⟨inRaw, h⟩ else ⟨0, by have := U.hAlpha; omega⟩
    let wkRaw := cfg.workTape cfg.workHead
    let wkSym : Fin U.alphabetSize :=
      if h : wkRaw < U.alphabetSize then ⟨wkRaw, h⟩ else ⟨0, by have := U.hAlpha; omega⟩
    let (nextState, inMove, writeSym, wkMove, emit) := U.transition cfg.state inSym wkSym
    let nextInHead := max 0 (min (input.length : ℤ) (cfg.inputHead + inMove.delta))
    let nextOut := match emit with | none => cfg.out | some sym => cfg.out ++ [sym.val]
    { state := nextState
      inputHead := nextInHead
      workTape := fun pos => if pos = cfg.workHead then writeSym.val else cfg.workTape pos
      workHead := cfg.workHead + wkMove.delta
      out := nextOut }

/-- Run `U` on `input` for `t` steps. -/
def LogSpaceTransducer.run (U : LogSpaceTransducer) (input : List ℕ) : ℕ → TransducerConfig U
  | 0 => U.initConfig
  | t + 1 => U.step input (U.run input t)

/--
$\mathsf{NC}^1 = \mathsf{L}$ (equivalently $\mathsf{L} \subseteq \mathsf{NC}^1$):
For every deterministic logspace decider `M` that halts on all binary inputs of every
length $n \ge 1$ using at most $C_L \cdot (\lfloor \log_2(n + 1) \rfloor + 1)$ work-tape
cells, there exist a logspace transducer `U` and constants $C_u, C_d, C_s > 0, \mathrm{deg} \in \mathbb{N}$
such that, for every $n \ge 1$, `U` on unary input `1^n` (`List.replicate n 2`) halts
within $C_u \cdot (\lfloor \log_2(n + 1) \rfloor + 1)$ work-tape cells and outputs the
encoding `encodeFormula φ` of a fan-in-2 Boolean formula `φ : BoolFormula n` of depth at
most $C_d \cdot (\lfloor \log_2 n \rfloor + 1)$ and leaf size at most
$C_s \cdot (n + 1)^{\mathrm{deg}}$ that decides the exact same language as `M` on
$\{0, 1\}^n$.
-/
def OpenProblem : Prop :=
  ∀ (M : LogSpaceDecider) (C_L : ℕ), 0 < C_L →
    (∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → Bool,
      let inp := encodeBits n x
      let S_L : ℕ := C_L * (Nat.log 2 (n + 1) + 1)
      ∃ t : ℕ,
        (∀ t' ≤ t, 0 ≤ (M.run inp t').workHead ∧ (M.run inp t').workHead < (S_L : ℤ)) ∧
        M.isHalt (M.run inp t).state = true) →
    ∃ (U : LogSpaceTransducer) (C_u C_d C_s deg : ℕ),
      0 < C_u ∧ 0 < C_d ∧ 0 < C_s ∧
      ∀ (n : ℕ), 1 ≤ n →
        let unary := List.replicate n 2
        let S_u : ℕ := C_u * (Nat.log 2 (n + 1) + 1)
        ∃ (t_u : ℕ) (φ : BoolFormula n),
          (∀ t' ≤ t_u,
            0 ≤ (U.run unary t').workHead ∧ (U.run unary t').workHead < (S_u : ℤ)) ∧
          U.isHalt (U.run unary t_u).state = true ∧
          (U.run unary t_u).out = encodeFormula φ ∧
          φ.depth ≤ C_d * (Nat.log 2 n + 1) ∧
          φ.leafSize ≤ C_s * (n + 1) ^ deg ∧
          ∀ (x : Fin n → Bool) (t_m : ℕ),
            M.isHalt (M.run (encodeBits n x) t_m).state = true →
            (φ.eval x = true ↔ M.isAccept (M.run (encodeBits n x) t_m).state = true)

end Boundless.Curated.CS_F_CPLX_0195
