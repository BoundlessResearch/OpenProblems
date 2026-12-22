/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138db-TC811): is Longest
Detour fixed-parameter tractable on directed graphs?

Source: Gutin and Mnich, "A Survey on Graph Problems Parameterized Above and Below Guaranteed
Values" (arXiv:2207.12278v2, 2024), Open Problem 6, originally Bezáková, Curticapean, Dell and
Fomin (ICALP 2017): "Is Longest Detour fixed-parameter tractable on digraphs?" Longest Detour asks,
given a graph, vertices `s, t` and `k`, for a simple `s`–`t` path of length at least
`dist(s, t) + k`. It is FPT on undirected graphs; on digraphs it is FPT where 3-Disjoint or 2-Disjoint Paths
is polynomial (e.g. planar digraphs; Fomin et al. STACS 2022, Jacob–Włodarczyk–Zehavi 2023).

What `Goal` states: there are one word-RAM program, a function `f` and a constant `c` such that on
every instance `(D, s, t, k)` with `D` a loopless digraph, the program halts within
`f(k) · (|x| + 1)^c` steps (`|x|` = number of input words) and outputs nonzero exactly when `t`
is reachable from `s` and `D` has a simple directed `s`–`t` path with at least `dist(s, t) + k`
arcs.

Formalisation choices: deterministic word-RAM with `stdWordBits (|x| + timeLimit)`-bit words so
workspace up to `timeLimit = f(k) · (|x| + 1)^c` is addressable, indirect addressing and masked
arithmetic; `f` is computable (`Nat.Partrec`); the input is `n, s, t`, `k` in binary
and the adjacency matrix; if `t` is unreachable the answer is no; `dist` is the exact shortest
path length (no `sInf` junk).
-/
import Mathlib.Computability.Partrec
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.LongestDetourDigraphFpt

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

/-! ### Longest Detour -/

/-- Little-endian binary digits as words. -/
def bitWords : Nat → List Nat
  | 0 => []
  | n + 1 => ((n + 1) % 2) :: bitWords ((n + 1) / 2)
decreasing_by omega

/-- Prefix-free: number of bits, then the bits. -/
def encodeNatWords (k : Nat) : List Nat := (bitWords k).length :: bitWords k

/-- Adjacency matrix of a digraph. -/
abbrev Digraph (n : Nat) := Fin n → Fin n → Bool

/-- Consecutive vertices are joined by arcs. -/
def IsDirWalk {n : Nat} (D : Digraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => D u v = true ∧ IsDirWalk D (v :: rest)

/-- A simple directed `s`–`t` path (as its vertex list; it has `p.length - 1` arcs). -/
def IsPath {n : Nat} (D : Digraph n) (s t : Fin n) (p : List (Fin n)) : Prop :=
  p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ IsDirWalk D p

/-- `d` is the distance from `s` to `t`. -/
def IsDist {n : Nat} (D : Digraph n) (s t : Fin n) (d : Nat) : Prop :=
  (∃ p, IsPath D s t p ∧ p.length - 1 = d) ∧ ∀ p, IsPath D s t p → d ≤ p.length - 1

/-- Yes-instances of Longest Detour. -/
def HasDetour {n : Nat} (D : Digraph n) (s t : Fin n) (k : Nat) : Prop :=
  ∃ d, IsDist D s t d ∧ ∃ p, IsPath D s t p ∧ d + k ≤ p.length - 1

/-- Input words: `n, s, t`, then `k` and the adjacency matrix. -/
def encodeInstance {n : Nat} (D : Digraph n) (s t : Fin n) (k : Nat) : List Nat :=
  [n, s.val, t.val] ++ encodeNatWords k ++
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => if D i j then 1 else 0

/-- Longest Detour on loopless digraphs is solvable in time `f(k) · |x|^c`. -/
def Goal : Prop :=
  ∃ (prog : WordRAMProg) (f : Nat → Nat) (c : Nat),
    Nat.Partrec (fun k => Part.some (f k)) ∧
    ∀ (n : Nat) (D : Digraph n) (s t : Fin n) (k : Nat), (∀ v, D v v = false) →
      let x := encodeInstance D s t k
      let timeLimit := f k * (x.length + 1) ^ c
      let st := runWordRAM (stdWordBits (x.length + timeLimit)) prog timeLimit x
      st.halted = true ∧ (HasDetour D s t k ↔ st.output ≠ 0)

end Boundless.Problems.Curated.LongestDetourDigraphFpt
