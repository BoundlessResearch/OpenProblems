/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170db-SE803): is `FNC¹`
strictly contained in `FCH`?

Source: Antonelli, Ertel and Skapinakis, "Applicative theories can count"
(arXiv:2611.10711, November 2026). The paper gives a function-class characterisation of `FPSPACE`
inside the counting hierarchy and studies the functional counting hierarchy `FCH`. In the abstract
it records that "While it is unknown whether `FNC¹` and `FCH` are different, ...", i.e. whether the
inclusion `FNC¹ ⊆ FCH` is strict is open.

What `Goal` states: there is a bit-string function `f : List Bool → List Bool` that lies in `FCH`
but not in non-uniform `FNC¹/poly` (a stronger unrelativized separation target than
DLOGTIME-uniform `FNC¹` in `arXiv:2611.10711`).

Formalisation choices and the caveat carried from the checker: the paper separates only the
*relativized* classes and solves the `FPSPACE` characterization; the unrelativized separation
`FNC¹ ⊊ FCH` is the stated open problem. `FNC¹` is modelled as a non-uniform family of
polynomial-size, logarithmic-depth fan-in-2 Boolean circuits, one per output bit. `FCH` is modelled
via its bit-graph lying in some level `CH_k` of the counting hierarchy, where `CH_0 = P` (a
deterministic polynomial-time word-RAM language) and `CH_{k+1} = PP^{CH_k}` is a majority-threshold
count over polynomially many witness strings decided by a `CH_k` predicate. The majority threshold
is expressed with an explicit list of accepting witnesses (`2 * |S| ≥ 2^m`); `FNC¹` uses explicit
logarithmic-depth polynomial-size circuits per output bit.
-/
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.Fnc1StrictSubsetFch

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

/-- Standard logarithmic word-width schedule for word-RAM computations. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-- Total halting decision on a word-RAM within `timeBound` steps. -/
def WordRAMDecidesInTime (prog : WordRAMProg) (wordBits : Nat → Nat) (timeBound : Nat → Nat)
    (L : List Nat → Prop) : Prop :=
  ∀ x : List Nat,
    let w := wordBits x.length
    let t := timeBound x.length
    let st := runWordRAM w prog t x
    st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-- A language on `List Bool` is in `P` on the word-RAM (quantifying only over valid `0`/`1` bit inputs). -/
def WordRAMInPBits (L : List Bool → Prop) : Prop :=
  ∃ (prog : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    ∀ x : List Bool,
      let inp := x.map (fun b => if b then 1 else 0)
      let st := runWordRAM (stdWordWidth inp.length) prog (c * (inp.length + 1) ^ d) inp
      st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-! ### FNC¹: non-uniform log-depth polynomial-size Boolean circuit families
(Note: arXiv:2611.10711 studies DLOGTIME-uniform `FNC¹`; `InFNC1` below formalizes non-uniform
`FNC¹/poly`, a stronger unrelativized separation target.) -/

/-- Fan-in-2 Boolean circuit over `n` input bits. -/
inductive BoolCircuit (n : Nat) : Type where
  | input : Fin n → BoolCircuit n
  | const : Bool → BoolCircuit n
  | notGate : BoolCircuit n → BoolCircuit n
  | andGate : BoolCircuit n → BoolCircuit n → BoolCircuit n
  | orGate : BoolCircuit n → BoolCircuit n → BoolCircuit n

/-- Exact evaluation of a Boolean circuit on an input vector `x : Fin n → Bool`. -/
def evalBoolCircuit {n : Nat} (x : Fin n → Bool) : BoolCircuit n → Bool
  | .input i => x i
  | .const b => b
  | .notGate g => !(evalBoolCircuit x g)
  | .andGate g₁ g₂ => evalBoolCircuit x g₁ && evalBoolCircuit x g₂
  | .orGate g₁ g₂ => evalBoolCircuit x g₁ || evalBoolCircuit x g₂

/-- Circuit size (number of nodes in the AST). -/
def boolCircuitSize {n : Nat} : BoolCircuit n → Nat
  | .input _ => 1
  | .const _ => 1
  | .notGate g => 1 + boolCircuitSize g
  | .andGate g₁ g₂ => 1 + boolCircuitSize g₁ + boolCircuitSize g₂
  | .orGate g₁ g₂ => 1 + boolCircuitSize g₁ + boolCircuitSize g₂

/-- Circuit depth (maximum root-to-leaf gate path length). -/
def boolCircuitDepth {n : Nat} : BoolCircuit n → Nat
  | .input _ => 0
  | .const _ => 0
  | .notGate g => 1 + boolCircuitDepth g
  | .andGate g₁ g₂ => 1 + max (boolCircuitDepth g₁) (boolCircuitDepth g₂)
  | .orGate g₁ g₂ => 1 + max (boolCircuitDepth g₁) (boolCircuitDepth g₂)

/-- A function `f : List Bool → List Bool` is in `FNC¹`: a non-uniform family of polynomial-size,
logarithmic-depth fan-in-2 circuits, one per output bit. -/
def InFNC1 (f : List Bool → List Bool) : Prop :=
  ∃ (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    (∀ x : List Bool, (f x).length ≤ c * (x.length + 1) ^ d) ∧
    (∀ n : Nat,
      ∃ (outLen : Nat) (circs : Fin outLen → BoolCircuit n),
        outLen ≤ c * (n + 1) ^ d ∧
        (∀ j, boolCircuitSize (circs j) ≤ c * (n + 1) ^ d) ∧
        (∀ j, boolCircuitDepth (circs j) ≤ c * (Nat.log2 (n + 1) + 1)) ∧
        (∀ x : List Bool, x.length = n →
          (f x).length = outLen ∧
          ∀ j : Fin outLen,
            (f x).getD j.val false =
              evalBoolCircuit (fun i => x.getD i.val false) (circs j)))

/-! ### FCH: the functional counting hierarchy -/

/-- Convert a list of Booleans to `0`/`1` words for word-RAM encoding. -/
def bitsToWords (bs : List Bool) : List Nat :=
  bs.map (fun b => if b then 1 else 0)

/-- The `k`-th level of the counting hierarchy `CH_k` on `List Bool`:
`CH_0 = P`; `CH_{k+1} = PP^{CH_k}` is a majority-threshold count over polynomial-length witness
strings decided by a `CH_k` predicate `R(x ++ w)`. -/
def InCHLevel : Nat → (List Bool → Prop) → Prop
  | 0, L => WordRAMInPBits L
  | k + 1, L =>
      ∃ (R : List Bool → Prop) (c d : Nat),
        c ≥ 1 ∧ d ≥ 1 ∧
        InCHLevel k R ∧
        ∀ x : List Bool,
          let m := c * (x.length + 1) ^ d
          L x ↔
            ∃ S : List (List Bool),
              S.Nodup ∧
              (∀ w ∈ S, w.length = m ∧ R (x ++ w)) ∧
              2 * S.length ≥ 2 ^ m

/-- Encode a bit query `(x, i, b)` of `f`. -/
def encodeBitQuery (x : List Bool) (i : Nat) (b : Bool) : List Bool :=
  b :: (List.replicate i true ++ [false] ++ x)

/-- A function `f : List Bool → List Bool` is in `FCH` if it has polynomially bounded output length
and its bit-graph lies in some counting-hierarchy level `CH_k`. -/
def InFCH (f : List Bool → List Bool) : Prop :=
  ∃ (k c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    (∀ x y : List Bool, x.length = y.length → (f x).length = (f y).length) ∧
    (∀ x : List Bool, (f x).length ≤ c * (x.length + 1) ^ d) ∧
    InCHLevel k (fun q =>
      ∃ (x : List Bool) (i : Nat) (b : Bool),
        q = encodeBitQuery x i b ∧ i < (f x).length ∧ (f x).getD i false = b)

/-- **Open problem (Antonelli, Ertel & Skapinakis, arXiv:2611.10711).** Is `FNC¹` strictly contained
in `FCH`: is there a function in `FCH` not computable in `FNC¹`? -/
def Goal : Prop :=
  ∃ f : List Bool → List Bool, InFCH f ∧ ¬ InFNC1 f

end Boundless.Problems.Curated.Fnc1StrictSubsetFch
