/-!
Open Problem CS-D-VER-0006:
Is strong bisimilarity decidable for PA processes?

Primary sources:
- Kučera and Jančar (arXiv:cs/0505025).
- Hirshfeld and Jerrum (1999).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_D_VER_0006

/-- Process terms of Process Algebra (PA) over `numVars` process variables:
    `nil` (the terminated/empty process), `var x` (process variable),
    `seq α β` (sequential composition `α · β`), and `par α β` (parallel composition `α ‖ β`). -/
inductive PATerm (numVars : Nat) where
  | nil
  | var (x : Fin numVars)
  | seq (α β : PATerm numVars)
  | par (α β : PATerm numVars)
  deriving DecidableEq

/-- A finite PA rewrite system with `numVars` process variables, `numActs` action labels,
    and a finite list of transition rules `(X, a, α)` representing `X -a-> α`. -/
structure PASystem where
  numVars : Nat
  numActs : Nat
  rules : List (Fin numVars × Fin numActs × PATerm numVars)

/-- A PA process term is terminated (equivalent to `ε`) iff it contains no process variables. -/
def isTerminated {numVars : Nat} : PATerm numVars -> Bool
  | PATerm.nil => true
  | PATerm.var _ => false
  | PATerm.seq α β => isTerminated α && isTerminated β
  | PATerm.par α β => isTerminated α && isTerminated β

/-- Standard Structural Operational Semantics (SOS) transition relation `p -a-> q` for a
    PA system `S`:
    - `rule`: `(X, a, α) ∈ S.rules` gives `var X -a-> α`.
    - `seqLeft`: `α -a-> α'` gives `seq α β -a-> seq α' β`.
    - `seqRight`: terminated `α` and `β -a-> β'` gives `seq α β -a-> β'`.
    - `parLeft`: `α -a-> α'` gives `par α β -a-> par α' β`.
    - `parRight`: `β -a-> β'` gives `par α β -a-> par α β'`. -/
inductive PAStep (S : PASystem) : PATerm S.numVars -> Fin S.numActs -> PATerm S.numVars -> Prop where
  | rule {x : Fin S.numVars} {a : Fin S.numActs} {α : PATerm S.numVars} :
      (x, a, α) ∈ S.rules -> PAStep S (PATerm.var x) a α
  | seqLeft {α α' β : PATerm S.numVars} {a : Fin S.numActs} :
      PAStep S α a α' -> PAStep S (PATerm.seq α β) a (PATerm.seq α' β)
  | seqRight {α β β' : PATerm S.numVars} {a : Fin S.numActs} :
      isTerminated α = true -> PAStep S β a β' -> PAStep S (PATerm.seq α β) a β'
  | parLeft {α α' β : PATerm S.numVars} {a : Fin S.numActs} :
      PAStep S α a α' -> PAStep S (PATerm.par α β) a (PATerm.par α' β)
  | parRight {α β β' : PATerm S.numVars} {a : Fin S.numActs} :
      PAStep S β a β' -> PAStep S (PATerm.par α β) a (PATerm.par α β')

/-- A binary relation `R` on PA terms of system `S` is a strong bisimulation iff every
    transition of either related term can be matched by the same action on the other term
    reaching related derivatives. -/
def isBisimulation (S : PASystem) (R : PATerm S.numVars -> PATerm S.numVars -> Prop) : Prop :=
  ∀ p q, R p q ->
    (∀ a p', PAStep S p a p' -> ∃ q', PAStep S q a q' ∧ R p' q') ∧
    (∀ a q', PAStep S q a q' -> ∃ p', PAStep S p a p' ∧ R p' q')

/-- Two PA process terms `p, q` are strongly bisimilar (`p ~ q`) in `S` iff they are related
    by some strong bisimulation. -/
def strongBisimilar (S : PASystem) (p q : PATerm S.numVars) : Prop :=
  ∃ R, isBisimulation S R ∧ R p q

/-- Little-endian binary encoding of a natural number (at least 1 bit). -/
def natToBitsFuel : Nat -> Nat -> List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: natToBitsFuel fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  if n = 0 then [false] else natToBitsFuel (n + 1) n

/-- Self-delimiting binary encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  xs.flatMap (fun n =>
    (natToBits n).flatMap (fun b => [false, b]) ++ [true, false])

/-- Prefix-order natural-number serialization of a PA term (uniquely decodable). -/
def serializeTerm {numVars : Nat} : PATerm numVars -> List Nat
  | PATerm.nil => [0]
  | PATerm.var x => [1, x.val]
  | PATerm.seq α β => 2 :: (serializeTerm α ++ serializeTerm β)
  | PATerm.par α β => 3 :: (serializeTerm α ++ serializeTerm β)

/-- Canonical binary encoding of a PA strong-bisimilarity instance `(S, p, q)`. -/
def encodePAInstance (S : PASystem) (p q : PATerm S.numVars) : List Bool :=
  let ruleData := S.rules.flatMap (fun r => r.1.val :: r.2.1.val :: serializeTerm r.2.2)
  encodeNatList
    ([S.numVars, S.numActs, S.rules.length] ++ ruleData ++ serializeTerm p ++ serializeTerm q)

/-- Tape head movement directions for a deterministic Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A standard single-tape deterministic Turing machine over a finite alphabet
    with symbol `0` = blank, `1` = `false`, `2` = `true`. -/
structure DetTM where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  acceptState : Fin numStates
  rejectState : Fin numStates
  hDistinct : acceptState ≠ rejectState
  delta : Fin numStates -> Fin tapeAlpha -> Fin numStates × Fin tapeAlpha × Move

/-- Configuration of a single-tape deterministic Turing machine. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int -> Fin M.tapeAlpha

/-- Initial configuration of `M` on binary input `x`. -/
def initConfig (M : DetTM) (x : List Bool) : TMConfig M :=
  have _ := M.hAlpha
  { state := M.startState
    head := 0
    tape := fun pos =>
      if h0 : 0 ≤ pos then
        let idx := pos.toNat
        if h1 : idx < x.length then
          if x[idx] then ⟨2, by omega⟩ else ⟨1, by omega⟩
        else
          ⟨0, by omega⟩
      else
        ⟨0, by omega⟩ }

/-- One execution step of deterministic Turing machine `M`. Halting states are absorbing. -/
def stepTM (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.acceptState ∨ cfg.state = M.rejectState then
    cfg
  else
    let sym := cfg.tape cfg.head
    let (nextState, writeSym, dir) := M.delta cfg.state sym
    let nextHead := match dir with
      | Move.left => cfg.head - 1
      | Move.stay => cfg.head
      | Move.right => cfg.head + 1
    let nextTape := fun p => if p = cfg.head then writeSym else cfg.tape p
    { state := nextState, head := nextHead, tape := nextTape }

/-- Run `M` for `t` steps starting from `cfg`. -/
def runTM (M : DetTM) : Nat -> TMConfig M -> TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => runTM M t (stepTM M cfg)

/-- `M` halts on input `x` within `t` steps. -/
def DetTM.haltsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  let finalCfg := runTM M t (initConfig M x)
  finalCfg.state = M.acceptState ∨ finalCfg.state = M.rejectState

/-- `M` accepts input `x` within `t` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (t : Nat) : Prop :=
  (runTM M t (initConfig M x)).state = M.acceptState

/-- Open Problem CS-D-VER-0006:
    Strong bisimilarity is decidable for general PA processes: there exists a deterministic
    Turing machine that halts on every encoded PA instance `(S, p, q)` and accepts iff
    `p` and `q` are strongly bisimilar in `S`. -/
def OpenProblem : Prop :=
  ∃ (M : DetTM),
    ∀ (S : PASystem) (p q : PATerm S.numVars),
      let x := encodePAInstance S p q
      (∃ t : Nat, M.haltsIn x t) ∧
      ((∃ t : Nat, M.acceptsIn x t) ↔ strongBisimilar S p q)

end Boundless.Curated.CS_D_VER_0006
