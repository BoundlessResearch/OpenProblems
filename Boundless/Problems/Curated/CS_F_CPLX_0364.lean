import Mathlib.Data.Nat.Log

/-!
# Open Problem CS-F-CPLX-0364: Does LOGDCFL Equal LOGCFL?

## Problem Statement
`LOGCFL` (respectively, `LOGDCFL`) is the class of languages logspace many-one reducible to
a context-free (respectively, deterministic context-free) language. By Sudborough's theorem
(1978), `LOGCFL` and `LOGDCFL` are precisely the classes of languages accepted by
nondeterministic and deterministic auxiliary pushdown automata (`NAuxPDA` and `DAuxPDA`),
respectively, running in `O(log n)` work-tape space and polynomial time `n^k + k`.

Since `LOGDCFL ⊆ LOGCFL` holds trivially, the open problem asks whether
`LOGCFL ⊆ LOGDCFL` (equivalently `LOGDCFL = LOGCFL`).

## References
- I. H. Sudborough,
  *On the Tape Complexity of Deterministic Context-Free Languages*,
  Journal of the ACM 25(3) (1978), 405-414.
- Stephen A. Cook,
  *Deterministic CFL's are accepted simultaneously in polynomial time and log squared space*,
  STOC 1979, pp. 338-345.
- Shiva Kintali,
  *Realizable Paths and the NL vs L Problem*,
  arXiv:1011.3840 (2010), Section 8.
-/

namespace Boundless.Curated.CS_F_CPLX_0364

/-! ### Auxiliary Pushdown Automata (Nondeterministic and Deterministic) -/

/-- Head movement direction on a two-way tape. -/
inductive TapeMove : Type where
  | left : TapeMove
  | stay : TapeMove
  | right : TapeMove
  deriving DecidableEq

/-- Pushdown stack operation over stack alphabet `Fin stackAlpha`. -/
inductive StackOp (stackAlpha : ℕ) : Type where
  | pop : StackOp stackAlpha
  | stay : StackOp stackAlpha
  | push : Fin stackAlpha → StackOp stackAlpha
  deriving DecidableEq

/-- Move a head position within `{0, ..., bound - 1}` (clamped at tape boundaries). -/
def moveHead (bound pos : ℕ) : TapeMove → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => if pos + 1 < bound then pos + 1 else pos

/-- Apply a stack operation to a pushdown stack `List (Fin stackAlpha)`. -/
def applyStackOp {stackAlpha : ℕ} :
    StackOp stackAlpha → List (Fin stackAlpha) → List (Fin stackAlpha)
  | .pop, [] => []
  | .pop, _ :: rest => rest
  | .stay, stk => stk
  | .push sym, stk => sym :: stk

/-- Read symbol from the two-way read-only input tape with left endmarker (`0`) at cell `0`,
input bits (`1` = `false`, `2` = `true`) at cells `1, ..., x.length`, and right endmarker
(`3`) at cell `x.length + 1`. -/
def readInputTape (x : List Bool) (pos : ℕ) : Fin 4 :=
  if pos = 0 then 0
  else if h : pos - 1 < x.length then
    if x[pos - 1]'h then 2 else 1
  else 3

/-- A single transition outcome of an auxiliary pushdown automaton. -/
structure AuxTransition (numStates workAlpha stackAlpha : ℕ) : Type where
  nextState : Fin numStates
  inMove : TapeMove
  writeWork : Fin workAlpha
  workMove : TapeMove
  stackOp : StackOp stackAlpha

/-- Instantaneous configuration of an auxiliary pushdown automaton with `workBound`
read-write work-tape cells. -/
structure AuxConfig (numStates workAlpha stackAlpha : ℕ) : Type where
  state : Fin numStates
  inHead : ℕ
  workHead : ℕ
  workTape : ℕ → Fin workAlpha
  stack : List (Fin stackAlpha)

/-- Initial configuration: start state `0`, heads at `0`, blank (`0`) work tape, empty stack. -/
def initAuxConfig {numStates workAlpha stackAlpha : ℕ}
    (hS : 2 ≤ numStates) (hW : 1 ≤ workAlpha) :
    AuxConfig numStates workAlpha stackAlpha where
  state := ⟨0, by omega⟩
  inHead := 0
  workHead := 0
  workTape := fun _ => ⟨0, by omega⟩
  stack := []

/-- Apply a transition `tr` to configuration `cfg` on input `x` with work-tape size `S`. -/
def applyAuxTransition {numStates workAlpha stackAlpha : ℕ}
    (x : List Bool) (S : ℕ) (cfg : AuxConfig numStates workAlpha stackAlpha)
    (tr : AuxTransition numStates workAlpha stackAlpha) :
    AuxConfig numStates workAlpha stackAlpha where
  state := tr.nextState
  inHead := moveHead (x.length + 2) cfg.inHead tr.inMove
  workHead := moveHead S cfg.workHead tr.workMove
  workTape := fun i => if i = cfg.workHead then tr.writeWork else cfg.workTape i
  stack := applyStackOp tr.stackOp cfg.stack

/-- A nondeterministic two-way auxiliary pushdown automaton (`NAuxPDA`).
State `0` is the start state and state `1` is the accepting state. -/
structure NAuxPDA : Type where
  numStates : ℕ
  hStates : 2 ≤ numStates
  workAlpha : ℕ
  hWorkAlpha : 1 ≤ workAlpha
  stackAlpha : ℕ
  trans : Fin numStates → Fin 4 → Fin workAlpha → Option (Fin stackAlpha) →
    List (AuxTransition numStates workAlpha stackAlpha)

/-- Reachability of an accepting configuration of `M` within `T` steps using work-tape
space `S` on input `x`. -/
def NAuxPDA.reachesAcceptIn (M : NAuxPDA) (x : List Bool) (S : ℕ) :
    ℕ → AuxConfig M.numStates M.workAlpha M.stackAlpha → Prop
  | 0, cfg => cfg.state = ⟨1, by have := M.hStates; omega⟩
  | t + 1, cfg =>
    cfg.state = ⟨1, by have := M.hStates; omega⟩ ∨
    ∃ tr ∈ M.trans cfg.state (readInputTape x cfg.inHead) (cfg.workTape cfg.workHead) cfg.stack.head?,
      M.reachesAcceptIn x S t (applyAuxTransition x S cfg tr)

/-- `M` accepts `x` within work-tape space `S` and time `T`. -/
def NAuxPDA.acceptsIn (M : NAuxPDA) (S T : ℕ) (x : List Bool) : Prop :=
  M.reachesAcceptIn x S T (initAuxConfig M.hStates M.hWorkAlpha)

/-- A deterministic two-way auxiliary pushdown automaton (`DAuxPDA`).
State `0` is the start state and state `1` is the accepting state. -/
structure DAuxPDA : Type where
  numStates : ℕ
  hStates : 2 ≤ numStates
  workAlpha : ℕ
  hWorkAlpha : 1 ≤ workAlpha
  stackAlpha : ℕ
  trans : Fin numStates → Fin 4 → Fin workAlpha → Option (Fin stackAlpha) →
    Option (AuxTransition numStates workAlpha stackAlpha)

/-- Deterministic reachability of an accepting configuration of `M` within `T` steps using
work-tape space `S` on input `x`. -/
def DAuxPDA.reachesAcceptIn (M : DAuxPDA) (x : List Bool) (S : ℕ) :
    ℕ → AuxConfig M.numStates M.workAlpha M.stackAlpha → Prop
  | 0, cfg => cfg.state = ⟨1, by have := M.hStates; omega⟩
  | t + 1, cfg =>
    cfg.state = ⟨1, by have := M.hStates; omega⟩ ∨
    match M.trans cfg.state (readInputTape x cfg.inHead) (cfg.workTape cfg.workHead) cfg.stack.head? with
    | none => False
    | some tr => M.reachesAcceptIn x S t (applyAuxTransition x S cfg tr)

/-- `M` deterministically accepts `x` within work-tape space `S` and time `T`. -/
def DAuxPDA.acceptsIn (M : DAuxPDA) (S T : ℕ) (x : List Bool) : Prop :=
  M.reachesAcceptIn x S T (initAuxConfig M.hStates M.hWorkAlpha)

/-! ### LOGCFL and LOGDCFL via Sudborough's Theorem -/

/-- A binary language `L` belongs to `LOGCFL` iff it is accepted by some `NAuxPDA` in
`O(log n)` work-tape space and polynomial time `n^k + k`. -/
def InLogCFL (L : List Bool → Prop) : Prop :=
  ∃ (M : NAuxPDA) (c k : ℕ),
    1 ≤ c ∧ 1 ≤ k ∧
    ∀ x : List Bool,
      L x ↔ M.acceptsIn (c * (Nat.log 2 (x.length + 2) + 1)) (x.length ^ k + k) x

/-- A binary language `L` belongs to `LOGDCFL` iff it is accepted by some `DAuxPDA` in
`O(log n)` work-tape space and polynomial time `n^k + k`. -/
def InLogDCFL (L : List Bool → Prop) : Prop :=
  ∃ (M : DAuxPDA) (c k : ℕ),
    1 ≤ c ∧ 1 ≤ k ∧
    ∀ x : List Bool,
      L x ↔ M.acceptsIn (c * (Nat.log 2 (x.length + 2) + 1)) (x.length ^ k + k) x

/-! ### Open Problem Statement -/

/-- **Does `LOGDCFL = LOGCFL`?**:
Every language in `LOGCFL` (accepted by a nondeterministic logspace polynomial-time
auxiliary pushdown automaton) is also in `LOGDCFL` (accepted by a deterministic logspace
polynomial-time auxiliary pushdown automaton). -/
def OpenProblem : Prop :=
  ∀ L : List Bool → Prop, InLogCFL L → InLogDCFL L

end Boundless.Curated.CS_F_CPLX_0364
