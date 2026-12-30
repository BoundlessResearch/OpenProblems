import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# DB991: NL vs. NP-Complete Complexity Dichotomy for Constrained Topological Sorting and Shuffle

Primary source:
  Antoine Amarilli and Charles Paperman,
  "Topological Sorting under Regular Constraints",
  45th International Colloquium on Automata, Languages, and Programming (ICALP 2018),
  LIPIcs Vol. 107, pp. 115:1–115:14; arXiv:1707.04310v3 [cs.DS] (July 13, 2017 / 2018),
  Abstract, Section 2 (`mainres`, Conjecture 1), and Section 7 (`conclusion`).
  URL: https://arxiv.org/abs/1707.04310

Verbatim open quote (arXiv:1707.04310v3, Section 2, Conjecture 1):
  "For every regular language K, the problem CTS[K] is either in NL or NP-complete.
   Likewise, the problem CSh[K] is either in NL or NP-complete."

Formalization notes:
  - Re-formalized cleanly against arXiv:1707.04310v3, fixing two defects in Batch 233
    `Domain5_DatabasesDMIR.lean`:
    1. Models arbitrary finite alphabets `Fin a` (`a ≥ 1`) via general `DFA a`, rather than
       restricting to the binary alphabet `{false, true}`.
    2. Defines genuine nondeterministic log-space (`InNL` via a read-only input-head Turing
       machine `NLTM` with an `O(log n)`-cell ternary worktape and polynomial step bound),
       rather than collapsing `NL` to `P`.
  - `IsNPComplete` is defined via `InNP` (polynomial-time `TM` verifier) and polynomial-time
    many-one reductions `PolyManyOneRed` over canonical prefix-free binary encodings
    `encodeDAG` and `encodeWordTuple`.
-/

namespace DriveCurated.Batch233.DB991

/-! ### Deterministic Turing Machines (`InNP`, `PolyManyOneRed`) & Nondeterministic Log-Space (`InNL`) -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Tape cell alphabet for deterministic Turing machines. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one cell after writing the scanned cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : Nat) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Deterministic one-tape Turing machine with distinct accept and reject states. -/
structure TM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Fin numStates → Cell → Instruction numStates

/-- Execute `M` for at most `fuel` steps returning acceptance boolean on halting. -/
def runTM (M : TM) : Nat → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        runTM M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Read consecutive binary output bits starting from the tape head until `.blank`. -/
def readCellBits : List Cell → List Bool
  | .bit b :: rest => b :: readCellBits rest
  | _ => []

/-- Execute `M` as a transducer for at most `fuel` steps, returning output bits upon reaching `accept`. -/
def runTMOut (M : TM) : Nat → Fin M.numStates → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some (readCellBits (t.head :: t.right))
      else if s = M.reject then none
      else
        let ins := M.step s t.head
        runTMOut M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- Prefix-free pairing of two bitstrings. -/
def pairBits (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Polynomial time bound `c * (n + 1) ^ d + c`. -/
def polyBound (c d n : Nat) : Nat :=
  c * (n + 1) ^ d + c

/-- Nondeterministic polynomial time (`NP`) via polynomial-time certificate verification. -/
def InNP (L : Language) : Prop :=
  ∃ (c d : Nat) (M : TM), ∀ x : List Bool,
    L x ↔ ∃ w : List Bool,
      w.length ≤ polyBound c d x.length ∧
      runTM M (polyBound c d x.length) M.start (initTape (pairBits x w)) = some true

/-- Polynomial-time many-one reduction `L₁ ≤_p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Language) : Prop :=
  ∃ (c d : Nat) (M : TM), ∀ x : List Bool,
    ∃ y : List Bool,
      runTMOut M (polyBound c d x.length) M.start (initTape x) = some y ∧
      (L₁ x ↔ L₂ y)

/-- `L` is `NP`-complete if `L ∈ NP` and every language in `NP` reduces to `L` in polynomial time. -/
def IsNPComplete (L : Language) : Prop :=
  InNP L ∧ ∀ L' : Language, InNP L' → PolyManyOneRed L' L

/-- Read-only input tape access with endmarkers (`0` and `x.length + 1` return `none`). -/
def readInput (x : List Bool) (pos : Nat) : Option Bool :=
  if _ : 1 ≤ pos then
    if h2 : pos - 1 < x.length then some (x[pos - 1]'h2) else none
  else none

/-- Clamp head position within `[0, maxPos]`. -/
def clampMove (pos maxPos : Nat) (d : Dir) : Nat :=
  match d with
  | .stay => pos
  | .left => pos - 1
  | .right => if pos < maxPos then pos + 1 else maxPos

/-- Transition instruction for a two-tape nondeterministic log-space Turing machine (`NLTM`). -/
structure NLInstruction (k : Nat) where
  nextState : Fin k
  writeWork : Fin 3
  inDir : Dir
  workDir : Dir

/-- Two-tape nondeterministic log-space Turing machine (read-only input tape, `O(log n)` worktape). -/
structure NLTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Fin 3 → Bool → NLInstruction numStates

/-- Execute `M` along nondeterministic bit stream `choices` on worktape of size `W > 0`. -/
def runNL (M : NLTM) (x : List Bool) (W : Nat) (hW : 0 < W) (choices : Nat → Bool) :
    Nat → Fin M.numStates → Nat → Nat → (Fin W → Fin 3) → Bool
  | 0, s, _, _, _ => s == M.accept
  | fuel + 1, s, inPos, wPos, wTape =>
      if s = M.accept then true
      else
        let inSym := readInput x inPos
        let wSym := if h : wPos < W then wTape ⟨wPos, h⟩ else 0
        let ins := M.step s inSym wSym (choices fuel)
        let inPos' := clampMove inPos (x.length + 1) ins.inDir
        let wPos' := clampMove wPos (W - 1) ins.workDir
        let wTape' : Fin W → Fin 3 := fun j => if j.val = wPos then ins.writeWork else wTape j
        runNL M x W hW choices fuel ins.nextState inPos' wPos' wTape'

/-- Nondeterministic logarithmic space (`NL`): `O(log n)` ternary worktape cells and
    polynomial step bound. -/
def InNL (L : Language) : Prop :=
  ∃ (cSpace cTime dTime : Nat) (M : NLTM), ∀ x : List Bool,
    L x ↔ ∃ choices : Nat → Bool,
      runNL M x (cSpace * (Nat.log2 (x.length + 2) + 1) + 1) (Nat.succ_pos _)
        choices (polyBound cTime dTime x.length) M.start 1 0 (fun _ => 0) = true

/-! ### General Finite-Alphabet DFAs, Labeled DAGs, `CTS[K]`, and `CSh[K]` -/

/-- A deterministic finite automaton over alphabet `Fin a` (`q ≥ 1` states, start state `0`). -/
structure DFA (a : Nat) where
  q : Nat
  qPos : 0 < q
  delta : Fin q → Fin a → Fin q
  accept : Fin q → Bool

/-- Acceptance of a word `w : List (Fin a)` by `D : DFA a`. -/
def DFA.accepts {a : Nat} (D : DFA a) (w : List (Fin a)) : Bool :=
  D.accept (w.foldl D.delta ⟨0, D.qPos⟩)

/-- Directed reachability (one or more edges) in a Boolean adjacency matrix on `Fin n`. -/
inductive DirReach {n : Nat} (adj : Fin n → Fin n → Bool) : Fin n → Fin n → Prop
  | step {u v : Fin n} : adj u v = true → DirReach adj u v
  | trans {u v w : Fin n} : DirReach adj u v → DirReach adj v w → DirReach adj u w

/-- A finite `A`-labeled directed acyclic graph (`A = Fin a`). -/
structure LabeledDAG (a : Nat) where
  n : Nat
  adj : Fin n → Fin n → Bool
  label : Fin n → Fin a
  acyclic : ∀ u : Fin n, ¬ DirReach adj u u

/-- Bijective ordering `σ : Equiv.Perm (Fin G.n)` (`i ↦ σ i` is the `i`-th vertex) is a
    topological sort of `G` iff every directed edge `(u, v)` has `σ⁻¹(u) < σ⁻¹(v)`. -/
def IsTopologicalSort {a : Nat} (G : LabeledDAG a) (σ : Equiv.Perm (Fin G.n)) : Prop :=
  ∀ u v : Fin G.n, G.adj u v = true → (σ.symm u).val < (σ.symm v).val

/-- The word over `Fin a` achieved by topological ordering `σ`. -/
def achievedWord {a : Nat} (G : LabeledDAG a) (σ : Equiv.Perm (Fin G.n)) : List (Fin a) :=
  (List.finRange G.n).map (fun i => G.label (σ i))

/-- Constrained Topological Sorting (`CTS[K]`): `G` has a topological sort achieving a word in `L(K)`. -/
def CTS {a : Nat} (K : DFA a) (G : LabeledDAG a) : Prop :=
  ∃ σ : Equiv.Perm (Fin G.n), IsTopologicalSort G σ ∧ K.accepts (achievedWord G σ) = true

/-- Binary shuffle `w ∈ u ⊔ v`: `w` is an interleaving of `u` and `v`. -/
inductive IsBinaryShuffle {α : Type} : List α → List α → List α → Prop
  | nil : IsBinaryShuffle [] [] []
  | left {x u v w} : IsBinaryShuffle u v w → IsBinaryShuffle (x :: u) v (x :: w)
  | right {y u v w} : IsBinaryShuffle u v w → IsBinaryShuffle u (y :: v) (y :: w)

/-- Shuffle `w ∈ ⊔(U)` of a tuple of words `U`. -/
inductive InTupleShuffle {α : Type} : List (List α) → List α → Prop
  | nil : InTupleShuffle [] []
  | cons {u U v w} : InTupleShuffle U v → IsBinaryShuffle u v w → InTupleShuffle (u :: U) w

/-- Constrained Shuffle (`CSh[K]`): `U` admits an interleaving `w ∈ ⊔(U)` accepted by `K`. -/
def CSh {a : Nat} (K : DFA a) (U : List (List (Fin a))) : Prop :=
  ∃ w : List (Fin a), InTupleShuffle U w ∧ K.accepts w = true

/-- Self-delimiting binary encoding of a natural number (`0 ↦ [true]`, `n + 1 ↦ [false, bit] ++ enc((n+1)/2)`). -/
def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Canonical prefix-free binary encoding of a labeled DAG `G`. -/
def encodeDAG {a : Nat} (G : LabeledDAG a) : List Bool :=
  encodeNatPF G.n ++
  ((List.finRange G.n).flatMap fun u => (List.finRange G.n).map fun v => G.adj u v) ++
  ((List.finRange G.n).flatMap fun u => encodeNatPF (G.label u).val)

/-- Canonical prefix-free binary encoding of a tuple of words `U`. -/
def encodeWordTuple {a : Nat} (U : List (List (Fin a))) : List Bool :=
  encodeNatPF U.length ++
  (U.flatMap fun w => encodeNatPF w.length ++ w.flatMap fun c => encodeNatPF c.val)

/-- Decision language `CTS[K]` over canonical binary encodings of labeled DAGs. -/
def CTSLang {a : Nat} (K : DFA a) : Language :=
  fun bs => ∃ G : LabeledDAG a, encodeDAG G = bs ∧ CTS K G

/-- Decision language `CSh[K]` over canonical binary encodings of word tuples. -/
def CShLang {a : Nat} (K : DFA a) : Language :=
  fun bs => ∃ U : List (List (Fin a)), encodeWordTuple U = bs ∧ CSh K U

/-- **Open Problem DB991** (Amarilli and Paperman `arXiv:1707.04310v3`, Conjecture 1):
    For every finite alphabet `Fin a` (`a ≥ 1`) and every regular language `K` represented by a
    DFA over `Fin a`, `CTS[K]` is either in `NL` or `NP`-complete, and `CSh[K]` is either in `NL`
    or `NP`-complete. -/
def CTSAndCShDichotomyConjecture : Prop :=
  ∀ (a : Nat), 0 < a → ∀ (K : DFA a),
    (InNL (CTSLang K) ∨ IsNPComplete (CTSLang K)) ∧
    (InNL (CShLang K) ∨ IsNPComplete (CShLang K))

/-! ### Sanity Witness -/

/-- Universal 1-state DFA accepting `(0)*` over `Fin 1`. -/
def trivialDFA1 : DFA 1 where
  q := 1
  qPos := Nat.zero_lt_one
  delta := fun _ _ => 0
  accept := fun _ => true

private theorem chain2_reach_lt {x y : Fin 2}
    (h : DirReach (fun u v : Fin 2 => decide (u.val = 0 ∧ v.val = 1)) x y) :
    x.val < y.val := by
  induction h with
  | @step u v hadj =>
      fin_cases u <;> fin_cases v <;> simp_all
  | @trans u v w _ _ ih₁ ih₂ =>
      exact Nat.lt_trans ih₁ ih₂

/-- A 2-vertex directed path DAG `0 → 1` labeled with `0 : Fin 1`. -/
def chainDAG2 : LabeledDAG 1 where
  n := 2
  adj := fun u v => decide (u.val = 0 ∧ v.val = 1)
  label := fun _ => 0
  acyclic := fun u h => Nat.lt_irrefl u.val (chain2_reach_lt h)

/-- Sanity check: `trivialDFA1` accepts the topological sort of `chainDAG2` and accepts the
    interleaving `[0, 0]` of `([0], [0])`. -/
theorem db991_sanity_witness :
    CTS trivialDFA1 chainDAG2 ∧ CSh trivialDFA1 [[0], [0]] := by
  constructor
  · refine ⟨Equiv.refl (Fin 2), ?_, rfl⟩
    intro u v hadj
    (fin_cases u <;> fin_cases v <;> simp_all [chainDAG2])
    decide
  · refine ⟨[0, 0], ?_, rfl⟩
    exact InTupleShuffle.cons (InTupleShuffle.cons InTupleShuffle.nil (IsBinaryShuffle.left IsBinaryShuffle.nil))
      (IsBinaryShuffle.left (IsBinaryShuffle.right IsBinaryShuffle.nil))

end DriveCurated.Batch233.DB991
