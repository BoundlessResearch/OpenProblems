/-
Boundless Reserve: shared machine model for the complexity-class statements.

Every reserve module that states a class separation or a class membership imports this file, so
that P, NP, coNP, BPP, EXP, NEXP, L, NL, PSPACE, P/poly, NC and polynomial-time functions are all
defined once and consistently. There are no theorems here, only definitions.

Languages. A language is a predicate on finite Boolean strings, `List Bool → Prop`. Structured
inputs (pairs, numbers, graphs) are written as Boolean strings with the explicit, prefix-free
encodings at the end of this file. Polynomial bounds are always written `c * (n + 1) ^ k`.

Time (one-tape machines). The time model is literally the one of the featured P versus NP
statement (`Boundless/Featured/PVersusNp.lean`), repeated here so that the reserve classes agree
with it: a two-way infinite tape of cells `Option Bool` (`none` is blank), a finite table taking
the state, the scanned cell and one choice bit, and `run`, which executes for a given fuel and
answers `false` when the fuel runs out. A language is recognised within time `T` when x belongs
to it exactly if some sequence of choice bits makes the machine accept within `T |x|` steps.
* deterministic: the choice bits are forced to `false` (`branching = false`);
* nondeterministic: the choice bits are free (`branching = true`);
* P / NP: `T n = c (n+1)^k`; EXP / NEXP: `T n = 2 ^ (c (n+1)^k)`; coNP: complement in NP.
One tape with alphabet {blank, 0, 1} gives the same polynomial and exponential classes as
multi-tape machines with larger alphabets (standard simulations with polynomial overhead).

Randomness (BPP). The same one-tape machine reads the choice bit as a fair coin. `acceptCount m F`
counts the coin sequences of length F (one coin per step; a run that halts early accepts for all
completions of its prefix) that lead to acceptance within F steps; the acceptance probability is
`acceptCount / 2^F`. BPP: with `F = c (n+1)^k`, members are accepted with probability at least
2/3 and non-members with probability at most 1/3 (written without division).

Space (two-tape machines). Space classes use a read-only input tape plus a work tape. The input
head moves on positions 0 .. n+1, where 0 and n+1 are blank end markers and the head is clamped
there (so the head position cannot be used as unbounded storage); position p in 1..n shows bit
p − 1 of the input. The work tape is a `Tape` that starts empty; its span (cells visited so far,
`left.length + max 1 right.length`) must stay at most the space bound, and a configuration
exceeding it rejects. A language is recognised in space `S` when x belongs to it exactly if some
choice sequence and some number of steps lead to acceptance (non-halting runs reject).
* L: deterministic, `S n = c (log₂ (n+1) + 1)`; NL: the nondeterministic version;
* PSPACE: deterministic, `S n = c (n+1)^k`.
Rejecting on overflow and treating divergence as rejection give the standard classes: a standard
space-bounded machine can track its own span and count its configurations within the same bound.

Circuits. A circuit is a list of fan-in-at-most-two gates (input i, constant, NOT, AND, OR); a
gate may read the values of earlier gates by index, and the output is the last gate. A reference
to a gate that is not earlier (or an input index out of range) reads `false`. Size is the number
of gates (inputs included), depth is computed gate by gate. Multi-output circuits additionally
list output indices.
* P/poly (`PolyCircuits`): a non-uniform family with polynomial size deciding the language at
  every input length (the circuit for length n reads input bits 0 .. n − 1);
* NC: a logspace-uniform family with polynomial size and depth `c (log₂ (n+1) + 1)^k`; uniformity
  means that the bit-encoding `encodeCircuit (C n)` is implicitly logspace computable from 1^n.

Functions. A function `f` on strings is computable in polynomial time (FP) when `|f x|` is
polynomially bounded and the two bit languages {⟨x, i⟩ : i < |f x|} and {⟨x, i⟩ : bit i of f x is
1} are in P, with i written in binary (`binary`, least significant bit first). This is the
standard bit-graph characterisation of FP. Implicit logspace computability is the same with L in
place of P. Karp reductions are FP functions f with x ∈ A ↔ f x ∈ B.

Encodings. `pair x y = 1^|x| 0 x y` (injective); `encodeNat k = 1^k 0` (unary, prefix-free);
`binary` is little-endian binary; a graph on n vertices is `encodeNat n` followed by its n × n
adjacency matrix row by row; a vertex v is `encodeNat v`. Unary vertex names keep input lengths
polynomial in n, so they do not change any of the classes above.
-/

namespace Boundless.Problems.Reserve.MachineModel

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-! ### One-tape machines (same as the featured P versus NP statement) -/

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within the time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c (n+1)^k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Logarithmic bound `c (log₂ (n+1) + 1)`. -/
def logBound (c n : Nat) : Nat := c * (Nat.log2 (n + 1) + 1)

def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L
def coNP (L : Language) : Prop := NP (fun x => ¬ L x)
def EXP (L : Language) : Prop := ∃ c k, TimeRecognized false (fun n => 2 ^ polyBound c k n) L
def NEXP (L : Language) : Prop := ∃ c k, TimeRecognized true (fun n => 2 ^ polyBound c k n) L

/-! ### Randomised time -/

/-- Number of coin sequences of length `F` leading to acceptance within `F` steps. -/
def acceptCount {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Nat
  | 0, _, _ => 0
  | f + 1, s, t =>
    let count := fun b => match m s t.right.head?.join b with
      | .accept => 2 ^ f
      | .reject => 0
      | .step next w d => acceptCount m f next (move t w d)
    count false + count true

/-- Bounded-error probabilistic polynomial time, error at most 1/3 on every input. -/
def BPP (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q) (c k : Nat), ∀ x,
    (L x → 2 * 2 ^ polyBound c k x.length ≤
        3 * acceptCount m (polyBound c k x.length) 0 (initTape x)) ∧
    (¬ L x → 3 * acceptCount m (polyBound c k x.length) 0 (initTape x) ≤
        2 ^ polyBound c k x.length)

/-! ### Space: read-only input tape plus a work tape -/

/-- Input head moves. -/
inductive Shift where
  | left | stay | right

/-- Halt, or write on the work tape, move both heads and change state. -/
inductive SInstruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (workRight : Bool) (input : Shift)

/-- Table: state, input cell, work cell, choice bit. -/
abbrev STable (q : Nat) :=
  Fin (q + 1) → Cell → Cell → Bool → SInstruction q

/-- Input cell at head position `pos`: 0 and n+1 are blank end markers. -/
def inputCell (x : List Bool) (pos : Nat) : Cell :=
  if pos = 0 then none else x[pos - 1]?

/-- Input head move, clamped to 0 .. n+1. -/
def shiftPos (n pos : Nat) : Shift → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (n + 1)

/-- Visited span of the work tape. -/
def span (t : Tape) : Nat := t.left.length + max 1 t.right.length

/-- Space-bounded run: rejects as soon as the work span exceeds `width`. -/
def srun {q : Nat} (m : STable q) (x : List Bool) (width : Nat) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Nat → Tape → Bool
  | 0, _, _, _ => false
  | f + 1, s, pos, t =>
    if width < span t then false else
    match m s (inputCell x pos) t.right.head?.join (choose f) with
    | .accept => true
    | .reject => false
    | .step next w d sh => srun m x width choose f next (shiftPos x.length pos sh) (move t w d)

/-- Recognition in work space `S` (deterministic when `branching = false`). -/
def SpaceRecognized (branching : Bool) (S : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : STable q), ∀ x,
    L x ↔ ∃ (choices : Nat → Bool) (fuel : Nat),
      srun m x (S x.length) (fun i => branching && choices i) fuel 0 0 ⟨[], []⟩ = true

def LOGSPACE (L : Language) : Prop := ∃ c, SpaceRecognized false (logBound c) L
def NL (L : Language) : Prop := ∃ c, SpaceRecognized true (logBound c) L
def PSPACE (L : Language) : Prop := ∃ c k, SpaceRecognized false (polyBound c k) L

/-! ### Encodings -/

/-- `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free: `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary, no trailing zero (so `binary 0 = []`). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-! ### Functions computable in polynomial time / implicitly in logspace -/

/-- {⟨x, i⟩ : i < |f x|}. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- {⟨x, i⟩ : bit i of f x is 1}. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- FP: polynomial-time computable functions. -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-- Implicitly logspace-computable functions. -/
def LogspaceFunction (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ LOGSPACE (lengthLang f) ∧ LOGSPACE (bitLang f)

/-- Polynomial-time many-one (Karp) reducibility of `A` to `B`. -/
def KarpReduces (A B : Language) : Prop :=
  ∃ f, FP f ∧ ∀ x, A x ↔ B (f x)

/-! ### Boolean circuits -/

/-- Fan-in at most two gates; arguments are indices of earlier gates. -/
inductive Gate where
  | input (i : Nat)
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)

/-- Gate indices a gate reads. -/
def Gate.refs : Gate → List Nat
  | .input _ | .const _ => []
  | .not a => [a]
  | .and a b | .or a b => [a, b]

def Gate.isInput : Gate → Bool
  | .input _ => true
  | _ => false

/-- Value of a gate given the input and the values of the earlier gates. -/
def Gate.value (x : List Bool) (vals : List Bool) : Gate → Bool
  | .input i => x.getD i false
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

/-- Depth of a gate given the depths of the earlier gates. -/
def Gate.depthWith (ds : List Nat) : Gate → Nat
  | .input _ | .const _ => 0
  | .not a => ds.getD a 0 + 1
  | .and a b | .or a b => max (ds.getD a 0) (ds.getD b 0) + 1

abbrev Circuit := List Gate

/-- Values of all gates, in order. -/
def evalAll (C : Circuit) (x : List Bool) : List Bool :=
  C.foldl (fun vals g => vals ++ [g.value x vals]) []

/-- Output = last gate (an empty circuit outputs `false`). -/
def eval (C : Circuit) (x : List Bool) : Bool := ((evalAll C x).getLast?).getD false

/-- Values of the listed output gates. -/
def evalOutputs (C : Circuit) (outs : List Nat) (x : List Bool) : List Bool :=
  outs.map fun o => (evalAll C x).getD o false

/-- Depth of the whole circuit (maximum over all gates). -/
def depth (C : Circuit) : Nat :=
  (C.foldl (fun ds g => ds ++ [g.depthWith ds]) []).foldl max 0

/-- Every gate reads only strictly earlier gates. -/
def WellFormed (C : Circuit) : Prop :=
  ∀ (p : Nat) (g : Gate), C[p]? = some g → ∀ a ∈ g.refs, a < p

/-- Bit encoding of a gate (unary tag, unary arguments). -/
def encodeGate : Gate → List Bool
  | .input i => encodeNat 0 ++ encodeNat i
  | .const b => encodeNat 1 ++ [b]
  | .not a => encodeNat 2 ++ encodeNat a
  | .and a b => encodeNat 3 ++ encodeNat a ++ encodeNat b
  | .or a b => encodeNat 4 ++ encodeNat a ++ encodeNat b

def encodeCircuit (C : Circuit) : List Bool := C.flatMap encodeGate

/-- The family decides `L`: the circuit for length n decides inputs of length n. -/
def Decides (C : Nat → Circuit) (L : Language) : Prop :=
  ∀ x, L x ↔ eval (C x.length) x = true

/-- P/poly: a non-uniform polynomial-size circuit family. -/
def PolyCircuits (L : Language) : Prop :=
  ∃ (C : Nat → Circuit) (c k : Nat), (∀ n, (C n).length ≤ polyBound c k n) ∧ Decides C L

/-- Logspace uniformity: 1^n ↦ encodeCircuit (C n) is implicitly logspace computable. -/
def LogspaceUniform (C : Nat → Circuit) : Prop :=
  LogspaceFunction (fun z => encodeCircuit (C z.length))

/-- NC: logspace-uniform, polynomial size, polylogarithmic depth. -/
def NC (L : Language) : Prop :=
  ∃ (C : Nat → Circuit) (c k : Nat), LogspaceUniform C ∧
    (∀ n, (C n).length ≤ polyBound c k n ∧ depth (C n) ≤ c * (Nat.log2 (n + 1) + 1) ^ k) ∧
    Decides C L

/-! ### Graphs -/

/-- Adjacency matrix on `n` vertices. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Simple undirected: loopless and symmetric. -/
def Simple {n : Nat} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- `encodeNat n` followed by the adjacency matrix row by row. -/
def encodeGraph {n : Nat} (g : Graph n) : List Bool :=
  encodeNat n ++ (List.finRange n).flatMap fun i => (List.finRange n).map fun j => g i j

def encodeVertex {n : Nat} (v : Fin n) : List Bool := encodeNat v.val

def encodeVertices {n : Nat} (vs : List (Fin n)) : List Bool := vs.flatMap encodeVertex

end Boundless.Problems.Reserve.MachineModel
