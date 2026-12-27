/-!
Open Problem CS-F-CPLX-0367:
Is UEOPL = EOPL?

Primary source:
- Fearnley, Gordon, Mehta, and Savani, "Unique End of Potential Line"
  (arXiv:1811.03841; JCSS 2020, Definitions 9 and 12).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_CPLX_0367

/-- A gate in a fan-in-2 Boolean circuit with `nIn` inputs and `g` internal gates;
    wire indices `< nIn` refer to circuit inputs and indices `≥ nIn` refer to earlier gates. -/
inductive Gate where
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  deriving DecidableEq

/-- A Boolean circuit with `nIn` input bits, `gates.length` internal gates in topological
    order, and `nOut` output wire indices. -/
structure BoolCircuit (nIn nOut : Nat) where
  gates : List Gate
  outputs : List Nat
  hOutLen : outputs.length = nOut

/-- Evaluate wire `idx` given input bits `x` and already-evaluated gate values `vals`. -/
def evalWire (x vals : List Bool) (idx : Nat) : Bool :=
  if idx < x.length then x.getD idx false
  else vals.getD (idx - x.length) false

/-- Evaluate all gates of a circuit in topological order. -/
def evalGates (x : List Bool) : List Gate -> List Bool -> List Bool
  | [], vals => vals
  | g :: gs, vals =>
      let v := match g with
        | Gate.const b => b
        | Gate.not a => !(evalWire x vals a)
        | Gate.and a b => (evalWire x vals a) && (evalWire x vals b)
        | Gate.or a b => (evalWire x vals a) || (evalWire x vals b)
      evalGates x gs (vals ++ [v])

/-- Evaluate a Boolean circuit `C` on bitstring `x` of length `nIn`, returning a bitstring
    of length `nOut`. -/
def evalCircuit {nIn nOut : Nat} (C : BoolCircuit nIn nOut) (x : List Bool) : List Bool :=
  let vals := evalGates x C.gates []
  C.outputs.map (evalWire x vals)

/-- Interpret a little-endian bitstring as a natural number in `{0, ..., 2^m - 1}`. -/
def bitsToNat : List Bool -> Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- The all-zero bitstring `0^n`. -/
def zeroVec (n : Nat) : List Bool := List.replicate n false

/-- A valid instance of EndOfPotentialLine / UniqueEOPL (Fearnley, Gordon, Mehta, Savani,
    Defs. 9 and 12): Boolean circuits `S, P : {0,1}^n -> {0,1}^n` and `V : {0,1}^n -> {0,1}^m`
    with `P(0^n) = 0^n ≠ S(0^n)` and `V(0^n) = 0`. -/
structure EOPLInstance (n m : Nat) where
  hN : 1 ≤ n
  hM : 1 ≤ m
  S : BoolCircuit n n
  P : BoolCircuit n n
  V : BoolCircuit n m
  hP0 : evalCircuit P (zeroVec n) = zeroVec n
  hS0 : evalCircuit S (zeroVec n) ≠ zeroVec n
  hV0 : bitsToNat (evalCircuit V (zeroVec n)) = 0

/-- Valid EndOfPotentialLine (EOPL) solution `x ∈ {0,1}^n` (conditions R1 or R2):
    - (R1) `S(P(x)) ≠ x ≠ 0^n` or `P(S(x)) ≠ x`,
    - (R2) `x ≠ S(x)`, `P(S(x)) = x`, and `V(S(x)) ≤ V(x)`. -/
def isEOPLSolution {n m : Nat} (inst : EOPLInstance n m) (x : List Bool) : Prop :=
  x.length = n ∧
  let sx := evalCircuit inst.S x
  let px := evalCircuit inst.P x
  let spx := evalCircuit inst.S px
  let psx := evalCircuit inst.P sx
  let vx := bitsToNat (evalCircuit inst.V x)
  let vsx := bitsToNat (evalCircuit inst.V sx)
  ((spx ≠ x ∧ x ≠ zeroVec n) ∨ psx ≠ x) ∨
  (x ≠ sx ∧ psx = x ∧ vsx ≤ vx)

/-- A UniqueEOPL solution is either a single vertex `single x` (U1, UV1, UV2) or a pair of
    vertices `pair x y` witnessing a potential-uniqueness violation (UV3). -/
inductive UEOPLWitness where
  | single (x : List Bool)
  | pair (x y : List Bool)
  deriving DecidableEq

/-- Valid UniqueEOPL solution (conditions U1, UV1, UV2, UV3):
    - (U1)  `P(S(x)) ≠ x`,
    - (UV1) `x ≠ S(x)`, `P(S(x)) = x`, and `V(S(x)) ≤ V(x)`,
    - (UV2) `S(P(x)) ≠ x` and `x ≠ 0^n`,
    - (UV3) `x ≠ y`, `x ≠ S(x)`, `y ≠ S(y)`, and either `V(x) = V(y)` or `V(x) < V(y) < V(S(x))`. -/
def isUEOPLSolution {n m : Nat} (inst : EOPLInstance n m) : UEOPLWitness -> Prop
  | UEOPLWitness.single x =>
      x.length = n ∧
      let sx := evalCircuit inst.S x
      let px := evalCircuit inst.P x
      let spx := evalCircuit inst.S px
      let psx := evalCircuit inst.P sx
      let vx := bitsToNat (evalCircuit inst.V x)
      let vsx := bitsToNat (evalCircuit inst.V sx)
      (psx ≠ x) ∨
      (x ≠ sx ∧ psx = x ∧ vsx ≤ vx) ∨
      (spx ≠ x ∧ x ≠ zeroVec n)
  | UEOPLWitness.pair x y =>
      x.length = n ∧ y.length = n ∧ x ≠ y ∧
      let sx := evalCircuit inst.S x
      let sy := evalCircuit inst.S y
      let vx := bitsToNat (evalCircuit inst.V x)
      let vy := bitsToNat (evalCircuit inst.V y)
      let vsx := bitsToNat (evalCircuit inst.V sx)
      x ≠ sx ∧ y ≠ sy ∧ (vx = vy ∨ (vx < vy ∧ vy < vsx))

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

/-- Encode a single gate as a list of natural numbers. -/
def gateToNats : Gate -> List Nat
  | Gate.const b => [0, if b then 1 else 0]
  | Gate.not a => [1, a]
  | Gate.and a b => [2, a, b]
  | Gate.or a b => [3, a, b]

/-- Encode a Boolean circuit as a list of natural numbers. -/
def circuitToNats {nIn nOut : Nat} (C : BoolCircuit nIn nOut) : List Nat :=
  [nIn, nOut, C.gates.length] ++ C.gates.flatMap gateToNats ++ C.outputs

/-- Canonical binary encoding of an EOPL / UEOPL instance. -/
def encodeInstance {n m : Nat} (inst : EOPLInstance n m) : List Bool :=
  encodeNatList ([n, m] ++ circuitToNats inst.S ++ circuitToNats inst.P ++ circuitToNats inst.V)

/-- Canonical binary encoding of a bitstring. -/
def encodeBits (x : List Bool) : List Bool :=
  encodeNatList (x.length :: x.map (fun b => if b then 1 else 0))

/-- Canonical binary encoding of a UEOPL witness. -/
def encodeUEOPLWitness : UEOPLWitness -> List Bool
  | UEOPLWitness.single x => encodeNatList (0 :: x.length :: x.map (fun b => if b then 1 else 0))
  | UEOPLWitness.pair x y =>
      encodeNatList (1 :: x.length :: x.map (fun b => if b then 1 else 0) ++
        y.length :: y.map (fun b => if b then 1 else 0))

/-- Tape head movement directions for a deterministic Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A standard single-tape deterministic Turing machine transducer over a finite alphabet
    with symbol `0` = blank, `1` = `false`, `2` = `true`. -/
structure DetTM where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  haltState : Fin numStates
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

/-- One deterministic execution step of `M`. The halt state is absorbing. -/
def stepTM (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state = M.haltState then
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

/-- `M` halts on input `x` within `t` steps and writes the exact binary output `y` on tape
    cells `[0, y.length)` followed by blank `0` at cell `y.length`. -/
def DetTM.outputsIn (M : DetTM) (x y : List Bool) (t : Nat) : Prop :=
  let cfg := runTM M t (initConfig M x)
  cfg.state = M.haltState ∧
  (∀ i (hi : i < y.length),
    (cfg.tape (i : Int)).val = if y[i] then 2 else 1) ∧
  (cfg.tape (y.length : Int)).val = 0

/-- Open Problem CS-F-CPLX-0367:
    `UEOPL = EOPL`, i.e., EndOfPotentialLine reduces to UniqueEOPL via a polynomial-time
    TFNP search reduction `(M_f, M_g)`:
    - `M_f` maps every EOPL instance `inst` in polynomial time to a UniqueEOPL instance `inst'`,
    - `M_g` maps `(inst, w)` for every valid UniqueEOPL witness `w` of `inst'` in polynomial
      time to a valid EOPL solution `x` of `inst`. -/
def OpenProblem : Prop :=
  ∃ (Mf Mg : DetTM) (c k : Nat),
    ∀ (n m : Nat) (inst : EOPLInstance n m),
      let encI := encodeInstance inst
      let budgetF := c * (encI.length + 1) ^ k
      ∃ (n' m' : Nat) (inst' : EOPLInstance n' m'),
        Mf.outputsIn encI (encodeInstance inst') budgetF ∧
        ∀ (w : UEOPLWitness),
          isUEOPLSolution inst' w ->
          let encInG := encI ++ [true, true] ++ encodeUEOPLWitness w
          let budgetG := c * (encInG.length + 1) ^ k
          ∃ (x : List Bool),
            isEOPLSolution inst x ∧
            Mg.outputsIn encInG (encodeBits x) budgetG

end Boundless.Curated.CS_F_CPLX_0367
