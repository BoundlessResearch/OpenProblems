/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B164db-TC914): is there a
deterministic polynomial-time algorithm for the XOR-Remote-Point Problem that finds points
POLYNOMIALLY far (distance `≥ n^δ`) from a binary linear code of dimension `≤ n/2`?

Source: Xin Li, Hanlin Ren and Yan Zhong (arXiv:2609.23228v1, Sep 2026), Sec. 1.2, verbatim:
"[CL24] mentioned that the hardness of XOR-Remote-Point, i.e., the original 'Remote Point Problem'
considered in [APY09], remains open." The Remote Point Problem is from Alon, Panigrahy and Yekhanin,
"Deterministic Approximation Algorithms for the Nearest Codeword Problem" (APPROX-RANDOM 2009, ECCC
TR08-065). APY09, verbatim: "Given a linear space `L ⊆ F_2^n` of dimension `k` RPP asks to find a
point `v ∈ F_2^n` that is far from `L` ... We present a deterministic polynomial time algorithm that
achieves a remoteness of `Ω(n log k / k)` for all `k ≤ n/2`." For `dim L = n/2` this is only
`Ω(log n)`, and APY09 write: "We are not aware of efficient algorithms to generate points (or
`O(n)`-sized collections of points) further away from a given arbitrary linear space of dimension
`n/2`." Reaching remoteness `n^ε` (polynomially far) for dimension `n/2` is the rigidity-relevant
open goal (Valiant rigidity ⇒ circuit lower bounds). The Sept-2026 "Improved Algorithms for the
Remote Point Problem" (arXiv:2609.25765) still gives only `Ω(log n)` over finite fields at
`k = n/2` (its optimal `n - k` remoteness is over the rationals), so the F_2 problem remains open.

What `Goal` states: there is one deterministic poly-time word-RAM algorithm `A` and a constant
`δ > 0` such that for all large `n` and every generator matrix `G ∈ F_2^{n×(n/2)}`, `A` outputs a
point `y ∈ F_2^n` whose Hamming distance from EVERY codeword `G z` is at least `n^δ` (remoteness
`≥ n^δ` from the subspace spanned by `G`, whose dimension is at most `n/2`).

Modelling choices:
* FIX over the supplied statement, which demanded remoteness `≥ (1/2 - ε)·n` from a dimension-`≤n/2`
  subspace for ALL `ε > 0`. A dimension-`n/2` binary code has covering radius `≈ 0.11 n`, so for
  small `ε` no point is that far from every codeword — the old statement was FALSE, not open. Here
  the target is `n^δ`, which is below the covering radius (so remote points exist) yet far beyond
  the `Ω(log n)` that APY09 and arXiv:2609.25765 reach in deterministic polynomial time; finding one
  efficiently and deterministically is the open question.
* `∀ z, dist(y, G z) ≥ n^δ` is remoteness: distance to the nearest codeword is at least `n^δ`.
* Deterministic word-RAM with `Θ(log)`-bit words (standard for polynomial time); the algorithm is
  uniform and halts within `c·(|x|+2)^d` steps, outputting the point `y` into cells `0..n-1`.
* Using `n/2` columns captures dimension at most `n/2` (the hard regime is exactly `n/2`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.XorRemotePointPolynomialRemoteness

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

/-- The program outputs the list `out` into memory cells `0..|out|-1` and halts within `T` steps. -/
def WordRAMOutputsList (prog : WordRAMProg) (w : Nat) (inp out : List Nat) (T : Nat) : Prop :=
  let st := runWordRAM w prog T inp
  st.halted = true ∧ st.output = out.length ∧
    ∀ (i : Nat) (hi : i < out.length), st.mem i = out.get ⟨i, hi⟩

/-! ### XOR-Remote-Point -/

/-- Hamming distance between two binary vectors in `{0,1}^n`. -/
def hammingDistBool {n : Nat} (u v : Fin n → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => u i ≠ v i)).card

/-- Matrix-vector product over `GF(2)` for `G : Fin n → Fin k → Bool` and message `z : Fin k → Bool`
(so `G z` ranges over the codewords of the subspace spanned by the columns of `G`). -/
def gf2MatVec {n k : Nat} (G : Fin n → Fin k → Bool) (z : Fin k → Bool) : Fin n → Bool :=
  fun i => (List.finRange k).foldl (fun acc j => xor acc (G i j && z j)) false

/-- Canonical flat encoding of a generator matrix `G : Fin n → Fin k → Bool`. -/
def encodeGF2Matrix {n k : Nat} (G : Fin n → Fin k → Bool) : List Nat :=
  n :: k :: (List.finRange n).foldl (fun acc i =>
    acc ++ (List.finRange k).map (fun j => if G i j then 1 else 0)) []

/--
**TC914 (APY09 Remote Point Problem; Li–Ren–Zhong, arXiv:2609.23228v1, Sec. 1.2)**: is there a
deterministic polynomial-time word-RAM algorithm `A` and a constant `δ > 0` such that for all
sufficiently large `n`, given the generator matrix `G ∈ F_2^{n×(n/2)}` of a binary linear code of
dimension at most `n/2`, `A` outputs a point `y ∈ F_2^n` at Hamming distance at least `n^δ` from
every codeword `G z` (i.e. remoteness `≥ n^δ`)?
-/
noncomputable def Goal : Prop :=
  ∃ (A : WordRAMProg) (c d : Nat) (δ : Real), 1 ≤ c ∧ 1 ≤ d ∧ 0 < δ ∧
    ∃ n0 : Nat, 2 ≤ n0 ∧
      ∀ (n : Nat), n0 ≤ n → ∀ (G : Fin n → Fin (n / 2) → Bool),
        let inp := encodeGF2Matrix G
        let w := stdWordBits inp.length
        let T := c * (inp.length + 2) ^ d
        ∃ y : Fin n → Bool,
          let out := (List.finRange n).map (fun i => if y i then 1 else 0)
          WordRAMOutputsList A w inp out T ∧
          ∀ z : Fin (n / 2) → Bool,
            ((hammingDistBool y (gf2MatVec G z) : Nat) : Real) ≥ (n : Real) ^ δ

end Boundless.Problems.Curated.XorRemotePointPolynomialRemoteness
