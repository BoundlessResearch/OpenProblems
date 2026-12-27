/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B164db-TC913): does every
language `L ∈ E = DTIME(2^{O(n)})` polynomial-time many-one reduce to some language `L'` computable
by a non-uniform family of polynomial-size DNF formulas?

Source: Xin Li, Hanlin Ren and Yan Zhong, "Many Proof Complexity Generators Inside One Demi-Bits
Generator" (arXiv:2609.23228v1, Sep 2026), Question 1.3,
verbatim: "Is it possible that for every language `L ∈ E`, there is a language `L'` computable by a
(non-uniform family of) polynomial-size DNF, such that `L ≤_m L'`?" The paper calls this
"innocent-looking question" open; it is motivated by proof-complexity generators and demi-bits.

What `Goal` states: for every language `L ∈ E` there is a language `L'` computable by a non-uniform
polynomial-size DNF family with `L ≤_m L'` (polynomial-time many-one reduction).

Modelling choices:
* Deterministic word-RAM with indirect addressing and masked `w`-bit arithmetic (the same model as
  other word-RAM entries). FIX over the supplied statement: machines for `E` are given word size
  LINEAR in the input length, `w = max 64 (c·(|x|+1))`, so that `2^w ≥ 2^{c(|x|+1)}` matches the
  time budget and all `2^{O(n)}` reachable memory cells have distinct addresses. The original
  version hard-coded `w = Θ(log n)`, which caps the addressable memory at `poly(n)` cells and makes
  `InClassE` a strict subclass of `E` (exponential time but only polynomial space), weakening the
  question. `PolyManyOneReduces` uses logarithmic word width `polyWordBits T` (`max 64 (Nat.log2 T + 1)`)
  and `WordRAMOutputsList` enforces `out.length ≤ T` so polynomial-time reductions cannot encode
  arbitrary strings into an exponential output length.
* `E`: on input `x` the machine runs for `2^{c(|x|+1)}` steps and outputs nonzero iff `L x`,
  halting on every input (total, uniform program).
* DNF family: polynomial size `c·(m+1)^d` over `m` variables, non-uniform (one formula per length).
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.EManyOneReducesPolyDNF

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

/-- Word size linear in the input length: `max 64 (c·(len+1))` bits, so `2^w ≥ 2^{c(len+1)}`
addresses the full exponential-time memory of `E`. -/
def linWordBits (c len : Nat) : Nat := max 64 (c * (len + 1))

/-- Logarithmic word size scaling with `T`: `max 64 (Nat.log2 T + 1)` bits, so `2^w > T`
addresses all `T` cells reachable by a `T`-step polynomial-time reduction while keeping `w = O(log |x|)`. -/
def polyWordBits (T : Nat) : Nat := max 64 (Nat.log2 T + 1)

/-- The program outputs `out` (of length at most `T`) into memory cells `0..|out|-1` and halts within `T` steps. -/
def WordRAMOutputsList (prog : WordRAMProg) (w : Nat) (inp out : List Nat) (T : Nat) : Prop :=
  let st := runWordRAM w prog T inp
  st.halted = true ∧ out.length ≤ T ∧ st.output = out.length ∧
    ∀ (i : Nat) (hi : i < out.length), st.mem i = out.get ⟨i, hi⟩

/-! ### DNF formulas and the classes -/

/-- A DNF formula over `m` Boolean variables: a disjunction of conjunctions of literals. -/
abbrev DNFFormula (m : Nat) := List (List (Fin m × Bool))

/-- Evaluate a DNF formula on `x : Fin m → Bool`. -/
def evalDNF {m : Nat} (φ : DNFFormula m) (x : Fin m → Bool) : Bool :=
  φ.any (fun term => term.all (fun lit => x lit.1 == lit.2))

/-- Size (number of terms) of a DNF formula. -/
def dnfSize {m : Nat} (φ : DNFFormula m) : Nat := φ.length

/-- A language `L : List Bool → Prop` belongs to `E = DTIME(2^{O(n)})` on the word-RAM, with word
size linear in the input length so that the exponential address space is representable. -/
def InClassE (L : List Bool → Prop) : Prop :=
  ∃ (M : WordRAMProg) (c : Nat), 1 ≤ c ∧
    ∀ x : List Bool,
      let inp := x.map (fun b => if b then 1 else 0)
      let w := linWordBits c inp.length
      let st := runWordRAM w M (2 ^ (c * (x.length + 1))) inp
      st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-- A language `L'` is computable by a non-uniform family of polynomial-size DNF formulas. -/
def InPolySizeDNF (L' : List Bool → Prop) : Prop :=
  ∃ (c d : Nat), 1 ≤ c ∧
    ∀ m : Nat, ∃ φ : DNFFormula m,
      dnfSize φ ≤ c * (m + 1) ^ d ∧
      ∀ x : Fin m → Bool,
        L' ((List.finRange m).map x) ↔ evalDNF φ x = true

/-- Polynomial-time many-one reduction `L ≤_m L'` on the word-RAM (logarithmic word size
`polyWordBits T = max 64 (Nat.log2 T + 1)`, so all `T` reachable cells are addressable and `out.length ≤ T`). -/
def PolyManyOneReduces (L L' : List Bool → Prop) : Prop :=
  ∃ (R : WordRAMProg) (c d : Nat), 1 ≤ c ∧ 1 ≤ d ∧
    ∀ x : List Bool,
      let inp := x.map (fun b => if b then 1 else 0)
      let T := c * (x.length + 2) ^ d
      let w := polyWordBits T
      ∃ y : List Bool,
        let out := y.map (fun b => if b then 1 else 0)
        WordRAMOutputsList R w inp out T ∧ (L x ↔ L' y)

/--
**TC913 (Li–Ren–Zhong, arXiv:2609.23228v1, Question 1.3)**: is it possible that for every language
`L ∈ E`, there is a language `L'` computable by a (non-uniform family of) polynomial-size DNF such
that `L ≤_m L'`?
-/
def Goal : Prop :=
  ∀ L : List Bool → Prop, InClassE L →
    ∃ L' : List Bool → Prop, InPolySizeDNF L' ∧ PolyManyOneReduces L L'

end Boundless.Problems.Curated.EManyOneReducesPolyDNF
