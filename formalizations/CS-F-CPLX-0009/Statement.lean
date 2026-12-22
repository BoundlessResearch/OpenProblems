import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log

/-!
# CS-F-CPLX-0009 — Is the Tree Evaluation Problem in logspace?

In the Tree Evaluation Problem $\mathsf{TreeEval}$, one is given a complete binary tree
of height $h \ge 1$ whose leaves carry values in $[k]$ ($k \ge 2$) and whose internal
nodes carry functions $[k] \times [k] \to [k]$ specified explicitly as $k \times k$ tables;
the task is to output the value of the root. Is $\mathsf{TreeEval} \in \mathsf{L}$, i.e.,
solvable by a deterministic Turing machine using $O(\log n)$ work-tape cells on inputs of
length $n$?

## References
- Stephen Cook, Pierre McKenzie, Dustin Wehr, Mark Braverman, and Rahul Santhanam,
  *Pebbles and Branching Programs for Tree Evaluation*,
  ACM Transactions on Computation Theory 3(2), Article 4 (2012).
- James Cook and Ian Mertz,
  *Tree Evaluation is in Space $O(\log n \cdot \log \log n)$*,
  STOC 2024, pp. 1268–1278.
- Alexandra Henzinger, Edward Pyne, and Seyoon Ragavan,
  *Catalytic Tree Evaluation From Matching Vectors*,
  arXiv:2602.14320 (2026).
-/

namespace Boundless.Curated.CS_F_CPLX_0009

/-- Complete binary tree of height `h` over alphabet `Fin k`: leaves carry values in
`Fin k` and internal nodes carry binary operations `Fin k → Fin k → Fin k`. -/
inductive EvalTree (k : ℕ) : ℕ → Type where
  | leaf : Fin k → EvalTree k 0
  | node {h : ℕ} :
      (Fin k → Fin k → Fin k) → EvalTree k h → EvalTree k h → EvalTree k (h + 1)

/-- Bottom-up evaluation of an `EvalTree`, returning the value at the root. -/
def EvalTree.eval {k : ℕ} : {h : ℕ} → EvalTree k h → Fin k
  | 0, .leaf v => v
  | _ + 1, .node f l r => f l.eval r.eval

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Preorder binary encoding of the nodes and explicit $k \times k$ function tables of
`T : EvalTree k h` using `3` between table entries and `4` as node/leaf delimiter
(`0` is reserved for blank). -/
def encodeTreeBody {k : ℕ} : {h : ℕ} → EvalTree k h → List ℕ
  | 0, .leaf v => 4 :: encodeNatBin v.val ++ [3]
  | _ + 1, .node f l r =>
    let table := (List.finRange k).flatMap fun a =>
      (List.finRange k).flatMap fun b =>
        encodeNatBin (f a b).val ++ [3]
    4 :: table ++ encodeTreeBody l ++ encodeTreeBody r

/-- Canonical binary encoding of a `TreeEval` instance `(k, h, T)` using `5` as header
separator (`0` is reserved for blank). -/
def encodeTree (k h : ℕ) (T : EvalTree k h) : List ℕ :=
  encodeNatBin k ++ [5] ++ encodeNatBin h ++ [5] ++ encodeTreeBody T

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

/-- A deterministic two-tape logspace Turing machine with:
- a read-only input tape (head clamped to `[0, input.length]` so the input head position
  carries at most $O(\log n)$ bits of information), and
- a single read/write work tape (which also holds the $O(\log k) \le O(\log n)$-bit
  output upon halting).
Symbol `0` is blank and symbols `1..5` encode inputs and outputs. -/
structure LogSpaceTM where
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → Fin alphabetSize → Fin alphabetSize →
      Fin numStates × Move × Fin alphabetSize × Move

/-- Runtime configuration of a `LogSpaceTM`. -/
structure LogSpaceConfig (M : LogSpaceTM) where
  state : Fin M.numStates
  inputHead : ℤ
  workTape : ℤ → ℕ
  workHead : ℤ

/-- Initial configuration with empty work tape and both heads at position `0`. -/
def LogSpaceTM.initConfig (M : LogSpaceTM) : LogSpaceConfig M where
  state := M.initState
  inputHead := 0
  workTape := fun _ => 0
  workHead := 0

/-- Read the symbol at `pos` on the read-only input tape (`0` outside `[0, input.length)`). -/
def readInput (input : List ℕ) (pos : ℤ) : ℕ :=
  if 0 ≤ pos then
    match input[pos.toNat]? with
    | some sym => sym
    | none => 0
  else 0

/-- Single deterministic step of `M` on read-only `input` (idempotent once halted;
`inputHead` is clamped to `[0, input.length]`). -/
def LogSpaceTM.step (M : LogSpaceTM) (input : List ℕ) (cfg : LogSpaceConfig M) :
    LogSpaceConfig M :=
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
def LogSpaceTM.run (M : LogSpaceTM) (input : List ℕ) : ℕ → LogSpaceConfig M
  | 0 => M.initConfig
  | t + 1 => M.step input (M.run input t)

/-- Check that the work tape holds `target` at cells `0, ..., target.length - 1` followed
by blank `0` at cell `target.length`. -/
def workTapeMatches (M : LogSpaceTM) (cfg : LogSpaceConfig M) (target : List ℕ) : Bool :=
  (List.finRange target.length).all (fun i => cfg.workTape (i.val : ℤ) == target[i.val]) &&
  (cfg.workTape (target.length : ℤ) == 0)

/--
Is the Tree Evaluation Problem in deterministic logspace ($\mathsf{TreeEval} \in \mathsf{L}$)?
There exist a deterministic two-tape logspace Turing machine `M` and a constant $C > 0$
such that, for every alphabet size $k \ge 2$, every height $h \ge 1$, and every complete
binary tree `T : EvalTree k h`, `M` halts on `inp = encodeTree k h T` while keeping its
work-tape head strictly within `[0, C * (Nat.log 2 (inp.length + 1) + 1))` at every step,
and outputs `encodeNatBin T.eval.val` followed by blank `0` on the work tape.
-/
def OpenProblem : Prop :=
  ∃ (M : LogSpaceTM) (C : ℕ), 0 < C ∧
    ∀ (k h : ℕ), 2 ≤ k → 1 ≤ h →
      ∀ T : EvalTree k h,
        let inp := encodeTree k h T
        let S : ℕ := C * (Nat.log 2 (inp.length + 1) + 1)
        ∃ t : ℕ,
          (∀ t' ≤ t,
            0 ≤ (M.run inp t').workHead ∧ (M.run inp t').workHead < (S : ℤ)) ∧
          M.isHalt (M.run inp t).state = true ∧
          workTapeMatches M (M.run inp t) (encodeNatBin T.eval.val) = true

end Boundless.Curated.CS_F_CPLX_0009
