/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B134db-TC796): is there a truly
subquadratic O(n^(2-eps)) word-RAM algorithm for General Position Testing -- deciding whether n
distinct integer points in the plane contain three collinear points?

Source: Boris Aronov and Jean Cardinal, "Geometric Pattern Matching Reduces to k-SUM"
(arXiv:2003.11890, 2020), Section 1, which states verbatim: "Despite recent attempts [9, 13], it is
still an open problem to find a subquadratic algorithm for GENERAL POSITION TESTING." The problem
goes back to Gajentaan-Overmars (1995), who reduced 3SUM to it via a -> (a, a^3); the classical upper
bound is O(n^2). CONTEXT: on 5 Oct 2026 Alman and Vassilevska Williams (arXiv:2610.06783) gave an
O(n^1.9992) algorithm for 3SUM, refuting the 3SUM hypothesis. This removes the conditional barrier
for General Position Testing, but because General Position Testing is only known to be 3SUM-HARD (not
3SUM-equivalent), the refutation does NOT resolve it: a truly subquadratic algorithm for General
Position Testing itself is still open.

What `Goal` states: for every polynomial coordinate-exponent d >= 1 there is a uniform O(log n)-bit
word-RAM program that halts on every input in time O(n^(2-eps)) for some eps > 0 and decides whether
n distinct integer points (coordinates < (n+1)^d) contain three collinear points.

Modelling choices:
* Word-RAM model (copied from the Boundless reserve machine model): w-bit registers with mod-2^w
  arithmetic, indirect addressing, and total halting; word size w = c_w * (log2(len+1)+1) = O(log n)
  with a free constant c_w so cross-products fit and masking is range-guarded. The program is fixed
  before the instance and must halt on EVERY input. Input is encoded as [n, x_0, y_0, ...], of length
  1 + 2n, so O((len+1)^(2-eps)) is O(n^(2-eps)).
* Collinearity is the exact integer cross-product test (no floats, no division); translation
  invariance makes shifting coordinates into a nonnegative box lossless.
* Guards: 3 <= pts.length, pts.Nodup (duplicate points would be collinear with every third point),
  coordinate bound < (n+1)^d, and 0 < eps < 2 so the bound is strictly subquadratic. The
  coordinate-exponent d is universally quantified.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.SubquadraticGeneralPositionTesting

/-! ### Word-RAM machine model (copied from the Boundless reserve machine model) -/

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

/-- Initialize a `w`-bit Word-RAM with binary input words stored in `mem[0..n-1]` and length `n` in
    `regs[0]`. -/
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

/-- Execute a `w`-bit Word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Total halting decision on a `w`-bit Word-RAM within `timeBound` steps: halts on EVERY input and
    outputs `1` iff `L x`. -/
def WordRAMDecidesInTime (prog : WordRAMProg) (wordBits : Nat → Nat) (timeBound : Nat → Nat)
    (L : List Nat → Prop) : Prop :=
  ∀ x : List Nat,
    let w := wordBits x.length
    let t := timeBound x.length
    let st := runWordRAM w prog t x
    st.halted = true ∧ (L x ↔ st.output ≠ 0)

/-! ### General Position Testing -/

/-- Exact collinearity predicate on three integer lattice points. -/
def ThreePointsCollinear (p1 p2 p3 : Nat × Nat) : Prop :=
  ((p2.1 : Int) - (p1.1 : Int)) * ((p3.2 : Int) - (p1.2 : Int)) =
  ((p2.2 : Int) - (p1.2 : Int)) * ((p3.1 : Int) - (p1.1 : Int))

/-- A list of lattice points contains three distinct-index collinear points. -/
def HasThreeCollinear (pts : List (Nat × Nat)) : Prop :=
  ∃ (i j k : Fin pts.length),
    i.val < j.val ∧ j.val < k.val ∧
    ThreePointsCollinear pts[i] pts[j] pts[k]

/-- Word-RAM encoding of a list of `n` planar lattice points: `[n, x_0, y_0, …, x_{n-1}, y_{n-1}]`. -/
def encodePointSet (pts : List (Nat × Nat)) : List Nat :=
  pts.length :: pts.flatMap (fun p => [p.1, p.2])

/-- Decision language of valid `n`-point sets (`n ≥ 3`, pairwise distinct, integer coordinates
    bounded by `(n + 1)^coordExp`) that contain three collinear points. -/
def GeneralPositionFailLang (coordExp : Nat) (x : List Nat) : Prop :=
  ∃ (pts : List (Nat × Nat)),
    3 ≤ pts.length ∧
    pts.Nodup ∧
    (∀ p ∈ pts, p.1 < (pts.length + 1) ^ coordExp ∧ p.2 < (pts.length + 1) ^ coordExp) ∧
    x = encodePointSet pts ∧
    HasThreeCollinear pts

/-- For every polynomial coordinate exponent `d ≥ 1`, is there a uniform `O(log n)`-bit word-RAM
    program that halts on every input in truly subquadratic time `O(n^(2-eps))` and decides General
    Position Testing? -/
def Goal : Prop :=
  ∀ (d : Nat), 1 ≤ d →
    ∃ (prog : WordRAMProg) (c_w C : Nat) (ε : ℝ),
      0 < ε ∧ ε < 2 ∧ 1 ≤ c_w ∧
      ∃ (timeBound : Nat → Nat),
        (∀ len : Nat, (timeBound len : ℝ) ≤ (C : ℝ) * ((len + 1 : ℝ) ^ ((2 : ℝ) - ε))) ∧
        WordRAMDecidesInTime prog
          (fun len => c_w * (Nat.log2 (len + 1) + 1))
          timeBound
          (GeneralPositionFailLang d)

end Boundless.Problems.Curated.SubquadraticGeneralPositionTesting
