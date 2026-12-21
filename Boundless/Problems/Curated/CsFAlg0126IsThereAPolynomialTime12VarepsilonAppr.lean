/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B127db-TC767): is there a
polynomial-time `(1/2 + ε)`-approximation algorithm for the Maximum Acyclic Subgraph (MAS) problem,
for some constant `ε > 0`?

Source: Aleksandar Cvetković and Vladimir Yu. Protasov, "Maximal acyclic subgraphs and closest
stable matrices" (arXiv:1912.03783, 2020), p. 2: "It is not known if efficient algorithms exist to
obtain an approximate solution with a factor δ > 1/2, and most likely the answer is negative [18]."
Taking the better of a vertex ordering and its reverse gives a trivial `1/2`-approximation; beating
`1/2` is Unique-Games-hard (Guruswami–Manokaran–Raghavendra, FOCS 2008; Guruswami–Håstad–Manokaran–
Raghavendra–Charikar, SICOMP 2011). No polynomial-time `(1/2 + ε)`-approximation is known, and
unconditional inapproximability remains open. Complement problem (minimum
feedback arc set, constant-factor approximation) is Boundless CS-F-ALG-0111.

What `Goal` states: there is a constant `δ = 1/2 + a/b ∈ (1/2, 1)` and a uniform polynomial-time
Word-RAM program that, on every simple directed graph `g` on `n ≥ 1` vertices, halts within a
polynomial number of steps and writes the adjacency matrix of an acyclic subgraph `h ⊆ g` whose
edge count is at least `δ · OPT`, written division-free as
`(b + 2a) · |E(hOpt)| ≤ 2b · |E(h)|` for every acyclic subgraph `hOpt` of `g`.

Modelling choices:
* Word-RAM with `w`-bit registers (`w = max 64 (2(log₂(|inp|+1)+1))`, so `2^w ≥ n^4` addresses the
  input and output), indirect addressing, and all arithmetic masked mod `2^w` — no unit-cost cheat.
* Acyclicity is "admits an injective topological ordering with every edge going forward".
* Self-loops are forbidden (`SimpleDigraph`); antiparallel edges are permitted. The Word-RAM model
  and `polyBound` are copied from the Boundless reserve machine model.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.MaximumAcyclicSubgraphBeatingHalf

/-! ### Word-RAM machine model (copied from the Boundless reserve machine model) -/

/-- Polynomial bound `c (n+1)^k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Word-RAM instructions operating on `w`-bit unsigned words (`mod 2^w`). -/
inductive WordRAMInstr where
  | loadConst (dst : Nat) (val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)
  deriving Repr, DecidableEq

/-- A uniform Word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit Word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit Word-RAM with binary input words stored in `mem[0..n-1]` and length `n` in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit Word-RAM. -/
def stepWordRAM (w : Nat) (prog : WordRAMProg) (st : WordRAMState) : WordRAMState :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some instr =>
    match instr with
    | .loadConst d v =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w v else st.regs r }
    | .mov d s =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.regs s else st.regs r }
    | .loadInd d a =>
        let addr := st.regs a
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem addr else st.regs r }
    | .storeInd a s =>
        let addr := st.regs a
        { st with pc := st.pc + 1, mem := fun m => if m = addr then st.regs s else st.mem m }
    | .add d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a + st.regs b) else st.regs r }
    | .sub d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a - st.regs b) else st.regs r }
    | .mul d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a * st.regs b) else st.regs r }
    | .div d a b =>
        let bv := st.regs b
        let q := if bv = 0 then 0 else st.regs a / bv
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w q else st.regs r }
    | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a &&& st.regs b) else st.regs r }
    | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ||| st.regs b) else st.regs r }
    | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a ^^^ st.regs b) else st.regs r }
    | .shl d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a <<< shift) else st.regs r }
    | .shr d a b =>
        let shift := min w (st.regs b)
        { st with pc := st.pc + 1, regs := fun r => if r = d then maskWord w (st.regs a >>> shift) else st.regs r }
    | .jz reg tgt =>
        { st with pc := if st.regs reg = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt outReg =>
        { st with halted := true, output := st.regs outReg }

/-- Iterate `stepWordRAM` for `steps` deterministic steps. -/
def runWordRAMSteps (w : Nat) (prog : WordRAMProg) : Nat → WordRAMState → WordRAMState
  | 0, st => st
  | n + 1, st => runWordRAMSteps w prog n (stepWordRAM w prog st)

/-- Execute a `w`-bit Word-RAM for `steps` steps from initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-! ### Maximum Acyclic Subgraph -/

/-- A directed graph on `n` vertices represented by its Boolean adjacency matrix. -/
abbrev Digraph (n : Nat) := Fin n → Fin n → Bool

/-- A simple directed graph has no self-loops (antiparallel edges `(u, v)` and `(v, u)` are permitted). -/
def SimpleDigraph {n : Nat} (g : Digraph n) : Prop :=
  ∀ v : Fin n, g v v = false

/-- `h` is a spanning subgraph of `g` if every directed edge of `h` is present in `g`. -/
def IsSubgraph {n : Nat} (h g : Digraph n) : Prop :=
  ∀ u v : Fin n, h u v = true → g u v = true

/-- A finite directed graph is acyclic iff it admits a topological vertex ordering
    under which every directed edge goes strictly forward. -/
def IsAcyclic {n : Nat} (h : Digraph n) : Prop :=
  ∃ ord : Fin n → Fin n, Function.Injective ord ∧
    ∀ u v : Fin n, h u v = true → ord u < ord v

/-- Total number of directed edges in `g`. -/
def digraphEdgeCount {n : Nat} (g : Digraph n) : Nat :=
  ((List.finRange n).flatMap fun u => (List.finRange n).filter fun v => g u v).length

/-- Prefix encoding of an `n`-vertex digraph as Word-RAM input words: `[n]` followed by the
    row-major `n × n` adjacency matrix with `0/1` entries. -/
def encodeDigraph {n : Nat} (g : Digraph n) : List Nat :=
  n :: (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => if g u v then 1 else 0

/-- Decode a candidate `n`-vertex digraph from the first `n * n` memory words of a halted Word-RAM state. -/
def decodeDigraph (n : Nat) (st : WordRAMState) : Digraph n :=
  fun u v => st.mem (u.val * n + v.val) != 0

/-- Is there a constant `δ = 1/2 + a/b ∈ (1/2, 1)` and a uniform polynomial-time Word-RAM algorithm
    that outputs an acyclic subgraph `h ⊆ g` with `|E(h)| ≥ δ · OPT` on every simple digraph? -/
def Goal : Prop :=
  ∃ (a b : Nat), 0 < a ∧ 2 * a < b ∧
    ∃ (prog : WordRAMProg) (c k : Nat),
      ∀ (n : Nat), 1 ≤ n → ∀ (g : Digraph n), SimpleDigraph g →
        let inp := encodeDigraph g
        let w := max 64 (2 * (Nat.log2 (inp.length + 1) + 1))
        let st := runWordRAM w prog (polyBound c k inp.length) inp
        let h := decodeDigraph n st
        st.halted = true ∧
        IsSubgraph h g ∧
        IsAcyclic h ∧
        ∀ hOpt : Digraph n, IsSubgraph hOpt g → IsAcyclic hOpt →
          (b + 2 * a) * digraphEdgeCount hOpt ≤ 2 * b * digraphEdgeCount h

end Boundless.Problems.Curated.MaximumAcyclicSubgraphBeatingHalf
