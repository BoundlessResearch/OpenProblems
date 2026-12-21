/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B129db-DB680): is counting
maximal common subsequences (#MCS) solvable in XP time when parameterized by the number of input
strings k?

Source: Giovanni Buzzega, Alessio Conte, Yasuaki Kobayashi, Kazuhiro Kurita and Giulia Punzi,
"The Complexity of Maximal Common Subsequence Enumeration" (arXiv:2504.04757, PODS 2025). A maximal
common subsequence (MCS) of a set S of strings is a common subsequence not contained in any strictly
longer one. For a bounded number of strings they give an XP-delay enumeration algorithm; the
conclusion states that it remains open whether efficient algorithms exist for MCS Counting or MCS
Indexing when the number of strings is a parameter.

What `Goal` states: there is one uniform word-RAM program and functions cMul, cExp such that for
every fixed number k ≥ 1 of nonempty input strings, the program computes each bit of #MCS(S) within
time cMul(k) · (N+1)^(cExp k), where N is the input encoding length. Since #MCS(S) ≤ 2^(maxStrLen S),
querying all maxStrLen S + 1 ≤ N bit indices reconstructs #MCS(S) in XP time.

Modelling choices: the word-RAM has `w = stdWordBits (enc.length + timeLimit)`-bit registers,
indirect addressing and masked (mod 2^w) arithmetic (`sub` performs truncating Nat subtraction before
`maskWord w`), so `O(N^{g(k)})` workspace is addressable without an `O(N^{64} log N)` cap; input
symbols fit in `stdWordBits enc.length` bits so `initWordRAM` never truncates them; `prog` is uniform
and `cMul, cExp : Nat → Nat` are computable (`Nat.Partrec`) so `w` leaks no uncomputable bits; the decision bit is `Nat.testBit (#MCS S) bitIdx`;
`HasMCSCount S c`
pins the exact number of distinct MCS of S (finite for nonempty S). Related site entries concern
the LONGEST common subsequence, a different object: CS-E-IR-0002, CS-E-IR-0030, CS-J-CB-0001.
-/

import Mathlib.Computability.Partrec

namespace Boundless.Problems.Curated.McsCountingXp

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
  deriving Repr, DecidableEq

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

/-- Initialize a `w`-bit word-RAM with `w`-bit unsigned input words in `mem[0..inputWords.length-1]` and length in `regs[0]`. -/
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

/-! ### Maximal common subsequences -/

/-- Constructive subsequence relation on finite strings over `Nat`. -/
inductive IsSubseq : List Nat → List Nat → Prop where
  | nil (s : List Nat) : IsSubseq [] s
  | cons_match (a : Nat) {u s : List Nat} : IsSubseq u s → IsSubseq (a :: u) (a :: s)
  | cons_skip (b : Nat) {u s : List Nat} : IsSubseq u s → IsSubseq u (b :: s)

/-- `u` is a common subsequence of every string in `S`. -/
def IsCommonSubseq (u : List Nat) (S : List (List Nat)) : Prop :=
  ∀ s ∈ S, IsSubseq u s

/-- `u` is a maximal common subsequence (MCS) of `S`: a common subsequence of `S` with no strictly
    longer common subsequence of `S` containing it. -/
def IsMaximalCommonSubseq (u : List Nat) (S : List (List Nat)) : Prop :=
  IsCommonSubseq u S ∧ ∀ v : List Nat, IsCommonSubseq v S → IsSubseq u v → v = u

/-- `HasMCSCount S c` holds iff the set of all distinct maximal common subsequences of `S` has exact
    cardinality `c`. For nonempty `S` this set is finite (bounded by `2^|s₀|`), so `c` is unique. -/
def HasMCSCount (S : List (List Nat)) (c : Nat) : Prop :=
  ∃ L : List (List Nat), L.Nodup ∧ (∀ u : List Nat, u ∈ L ↔ IsMaximalCommonSubseq u S) ∧ L.length = c

/-- Maximum length of a string in `S` (0 if `S` is empty). -/
def maxStrLen (S : List (List Nat)) : Nat :=
  S.foldl (fun acc s => max acc s.length) 0

/-- Canonical prefix-free encoding of a list of strings `S` together with a bit index `bitIdx`. -/
def encodeMCSBitQuery (S : List (List Nat)) (bitIdx : Nat) : List Nat :=
  [bitIdx, S.length] ++ S.flatMap (fun s => s.length :: s)

/-- Is #MCS Counting in XP when parameterized by the number of strings `k`? There is a uniform
    word-RAM program and functions `cMul, cExp` computing every bit of `#MCS(S)` in XP time for each
    fixed `k ≥ 1` of nonempty strings whose symbols fit in a machine word (`a < 2 ^ w`). -/
def Goal : Prop :=
  ∃ (prog : WordRAMProg) (cMul cExp : Nat → Nat),
    Nat.Partrec (fun k => Part.some (cMul k)) ∧
    Nat.Partrec (fun k => Part.some (cExp k)) ∧
    ∀ (S : List (List Nat)) (c bitIdx : Nat),
      let enc := encodeMCSBitQuery S bitIdx
      let k := S.length
      let timeLimit := cMul k * (enc.length + 1) ^ (cExp k)
      let w := stdWordBits (enc.length + timeLimit)
      1 ≤ S.length →
      (∀ s ∈ S, 1 ≤ s.length) →
      (∀ s ∈ S, ∀ a ∈ s, a < 2 ^ stdWordBits enc.length) →
      HasMCSCount S c →
      bitIdx ≤ maxStrLen S →
      let st := runWordRAM w prog timeLimit enc
      st.halted = true ∧ (Nat.testBit c bitIdx = true ↔ st.output ≠ 0)

end Boundless.Problems.Curated.McsCountingXp
