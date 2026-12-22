/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138db-TC812): can TSP be
solved in time O*((4 − ε)^n) and polynomial space?

Sources: Dallant and Kozma, "Improved space-time tradeoff for TSP via extremal set systems"
(arXiv:2604.05645): the Gurevich–Shelah divide and conquer (1987) "uses 4^{n+O(log² n)} time and
polynomial space", and improving the decades-old bounds "remains elusive"; Jabal Ameli, Nederlof
and Wang (arXiv:2604.05661v2, Jul 2026): "it is a well-known open question whether this can be
improved to even O*(3.99^N) time and polynomial space" (Woeginger's open problem asks for
O*(2^N) time and polynomial space); Andoni, Dallant, Kozma and Yu (arXiv:2607.11311): "the
question of whether a polynomial-space algorithm exists with running time c^n for c<4 remains
unsolved". The 2026 papers improve only the space-time tradeoff away from the polynomial-space end.

What `Goal` states: there are one deterministic word-RAM program, a rational base `a/b < 4` and
constants such that on every TSP decision instance (`n ≥ 3` cities, a nonnegative integer distance
matrix, possibly asymmetric, and a budget `B`, all weights in binary) the program never accesses a
memory cell with address `≥ c_s (|x|+1)^{k_s}`, halts within
`c_t (|x|+1)^{k_t} (⌊aⁿ/bⁿ⌋ + 1)` steps, and outputs nonzero exactly when some Hamiltonian cycle
(cyclic order of all cities) has total length `≤ B`.

Formalisation choices: deterministic word-RAM with `Θ(log |x|)`-bit words (same model as other
word-RAM entries); space = range of memory addresses used (the input occupies the first `|x|`
cells; the finite program uses finitely many registers); `O*` hides factors polynomial in the
input length `|x|`, which also covers the bit lengths of the weights. Asymmetric (directed)
distances are allowed, as in Gurevich–Shelah; an algorithm for symmetric instances only would
not establish `Goal`. The decision version is equivalent to the optimisation version up to a
polynomial factor (binary search). Distinct from CS-F-ALG-0003 (beating 2^n time with
exponential space).
-/
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.TspPolySpaceBelowFourN

/-! ### Word-RAM model (w-bit registers, indirect addressing, total halting) -/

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
  deriving DecidableEq

/-- A uniform word-RAM program is a finite list of instructions fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state of a `w`-bit word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit word-RAM with binary input words in `mem[0..n-1]` and length `n`
in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step of a `w`-bit word-RAM. -/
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

/-- Execute a `w`-bit word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Standard `O(log N)`-bit word length for an input of `len` words. -/
def stdWordBits (len : Nat) : Nat := 64 * (Nat.log2 (len + 1) + 1)

/-! ### Space-bounded execution -/

/-- One step that fails (`none`) if an indirect access addresses a cell `≥ maxAddr`. -/
def stepBounded (w maxAddr : Nat) (prog : WordRAMProg) (st : WordRAMState) :
    Option WordRAMState :=
  if st.halted then some st
  else match prog[st.pc]? with
  | some (.loadInd _ a) => if st.regs a < maxAddr then some (stepWordRAM w prog st) else none
  | some (.storeInd a _) => if st.regs a < maxAddr then some (stepWordRAM w prog st) else none
  | _ => some (stepWordRAM w prog st)

def runBoundedSteps (w maxAddr : Nat) (prog : WordRAMProg) :
    Nat → WordRAMState → Option WordRAMState
  | 0, st => some st
  | n + 1, st =>
    match stepBounded w maxAddr prog st with
    | none => none
    | some st' => runBoundedSteps w maxAddr prog n st'

/-- Run for `steps` steps from the input; `none` if the space bound is ever violated. -/
def runBounded (w maxAddr : Nat) (prog : WordRAMProg) (steps : Nat) (input : List Nat) :
    Option WordRAMState :=
  runBoundedSteps w maxAddr prog steps (initWordRAM w input)

/-! ### TSP -/

/-- Little-endian binary digits as words. -/
def bitWords : Nat → List Nat
  | 0 => []
  | n + 1 => ((n + 1) % 2) :: bitWords ((n + 1) / 2)
decreasing_by omega

/-- Prefix-free: number of bits, then the bits. -/
def encodeNatWords (k : Nat) : List Nat := (bitWords k).length :: bitWords k

/-- Length of the tour visiting `ord 0, ord 1, …, ord (n-1)` and returning to `ord 0`. -/
def tourCost {n : Nat} (hn : 0 < n) (dist : Fin n → Fin n → Nat) (ord : Fin n → Fin n) : Nat :=
  (List.finRange n).foldl
    (fun acc i => acc + dist (ord i) (ord ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) 0

/-- Some Hamiltonian cycle has length at most `B`. -/
def HasTourAtMost {n : Nat} (hn : 0 < n) (dist : Fin n → Fin n → Nat) (B : Nat) : Prop :=
  ∃ ord : Fin n → Fin n, Function.Bijective ord ∧ tourCost hn dist ord ≤ B

/-- Input words: `n`, then `B` and the `n²` distances, each in binary. -/
def encodeInstance {n : Nat} (dist : Fin n → Fin n → Nat) (B : Nat) : List Nat :=
  [n] ++ encodeNatWords B ++
    (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => encodeNatWords (dist i j)

/-- TSP is solvable deterministically in time `O*((a/b)^n)` with `a/b < 4` and polynomial space. -/
def Goal : Prop :=
  ∃ (prog : WordRAMProg) (a b ct kt cs ks : Nat), 0 < b ∧ a < 4 * b ∧
    ∀ (n : Nat) (hn : 3 ≤ n) (dist : Fin n → Fin n → Nat) (B : Nat),
      let x := encodeInstance dist B
      match runBounded (stdWordBits x.length) (cs * (x.length + 1) ^ ks) prog
          (ct * (x.length + 1) ^ kt * (a ^ n / b ^ n + 1)) x with
      | none => False
      | some st => st.halted = true ∧
          (HasTourAtMost (by omega) dist B ↔ st.output ≠ 0)

end Boundless.Problems.Curated.TspPolySpaceBelowFourN
