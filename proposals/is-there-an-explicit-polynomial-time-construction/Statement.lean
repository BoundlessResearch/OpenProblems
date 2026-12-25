/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B160db-TC897): is there a
deterministic polynomial-time algorithm that, given `n`, outputs an explicit real subspace of `ℝⁿ`
of constant rate (dimension `d ≥ ρ·n`) and constant `ℓ₂/ℓ₁` distortion (an almost-Euclidean /
"spread" subspace)?

Source: V. Bhattiprolu, "Inapproximability of L1→L2 Subspace Distortion" (arXiv:2611.22531,
Nov 2026), §2 ("Coding Challenges over Reals"): "explicit construction of a real subspace with
constant distortion and constant rate ... is a long standing open problem." Attributed to
Indyk (2007); that paper proves the ℓ₂/ℓ₁ distortion hard to approximate, it does not construct
such a subspace. A random subspace works with high probability; the open problem is to derandomise.

What `Goal` states: there is a Word-RAM program `prog`, constants `ρ ∈ (0,1]`, `Δ ≥ 1`, `C ≥ 1`,
`deg`, such that for all `n ≥ 2`, on input `n` the program halts within `C·n^deg` steps and outputs
(in register 0) a dimension `d` with `ρ·n ≤ d ≤ n`, together with an integer basis matrix
`M ∈ ℤ^{n×d}` (decoded from memory) of full column rank whose column span `{M x : x ∈ ℝ^d}` has
`ℓ₂/ℓ₁` distortion at most `Δ`: `√n · ‖M x‖₂ ≤ Δ · ‖M x‖₁` for all `x` (written as
`n · ‖M x‖₂² ≤ Δ² · ‖M x‖₁²`).

Modelling choices and caveats:
* Computation is a uniform, total-halting `w`-bit Word-RAM (registers and memory are naturals
  truncated mod `2^w`), embedded self-contained below in house style.
* The word width must grow with `n` so that `n` can be read and `d` (up to `n`) written: a `w`-bit
  machine masks every register and memory cell modulo `2^w`, so a fixed width (e.g. 64) would cap
  `d < 2^w` and make `d ≥ ρ·n` unsatisfiable for large `n`. We set `w = wordWidth n ≥
  ⌈log₂(n+1)⌉` (grows like `2·log₂ n`), the standard transdichotomous choice `w = Θ(log n)`; this
  is the fix relative to the as-supplied statement, which took the width from the length of the
  length-1 input list `[n]` and so pinned `w = 64`.
* The input is the single number `n` (stored in memory word 0); the output dimension is register 0
  and the matrix is decoded cell by cell via zig-zag integer coding. Entries are integers (an
  explicit construction may be rescaled to integers without changing the span or the ℓ₂/ℓ₁ ratio).
* "Explicit" = produced by a deterministic polynomial-time uniform algorithm; "constant rate" and
  "constant distortion" = `ρ, Δ` are fixed constants independent of `n`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.ExplicitRealSubspaceDistortion

/-! ### A uniform, total-halting `w`-bit Word-RAM (self-contained, house style) -/

/-- Word-RAM instructions on `w`-bit unsigned words (arithmetic mod `2^w`). -/
inductive Instr where
  | loadConst (dst val : ℕ)
  | mov (dst src : ℕ)
  | loadInd (dst addrReg : ℕ)
  | storeInd (addrReg src : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | mul (dst a b : ℕ)
  | div (dst a b : ℕ)
  | bitAnd (dst a b : ℕ)
  | bitOr (dst a b : ℕ)
  | bitXor (dst a b : ℕ)
  | shl (dst a b : ℕ)
  | shr (dst a b : ℕ)
  | jz (reg target : ℕ)
  | jlt (a b target : ℕ)
  | halt (outReg : ℕ)

/-- A uniform Word-RAM program: a finite instruction list fixed before the instance. -/
abbrev Prog := List Instr

/-- Execution state: program counter, registers, memory, halted flag, output word. -/
structure State where
  pc : ℕ
  regs : ℕ → ℕ
  mem : ℕ → ℕ
  halted : Bool
  output : ℕ

/-- Truncate a natural to a `w`-bit unsigned machine word. -/
def maskWord (w x : ℕ) : ℕ := x % (2 ^ w)

/-- Initialise a `w`-bit Word-RAM: input words in `mem[0..]`, their count in register 0. -/
def initRAM (w : ℕ) (inputWords : List ℕ) : State :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- One deterministic execution step. -/
def step (w : ℕ) (prog : Prog) (st : State) : State :=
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

/-- Iterate `step` for `steps` steps. -/
def runSteps (w : ℕ) (prog : Prog) : ℕ → State → State
  | 0, st => st
  | k + 1, st => runSteps w prog k (step w prog st)

/-- Execute a `w`-bit Word-RAM for `steps` steps from the initial state on `inputWords`. -/
def runRAM (w : ℕ) (prog : Prog) (steps : ℕ) (inputWords : List ℕ) : State :=
  runSteps w prog steps (initRAM w inputWords)

/-- Word width as a function of the magnitude of `n`: `max 64 (2·(⌊log₂(n+1)⌋ + 1))`. This is
`≥ ⌈log₂(n+1)⌉`, so the single input word `n` and any output `d ≤ n` fit in one machine word, and
`2^w` grows polynomially in `n` (like `n²`). -/
def wordWidth (n : ℕ) : ℕ :=
  max 64 (2 * (Nat.log2 (n + 1) + 1))

/-! ### Subspace distortion -/

/-- Squared `ℓ₂` norm of `v : Fin n → ℝ`. -/
def vecL2Sq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin n => (v i) ^ 2)

/-- `ℓ₁` norm of `v : Fin n → ℝ`. -/
def vecL1 {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin n => |v i|)

/-- Matrix-vector product `(M x)_i = Σ_j M_{i,j} · x_j` for an integer `n×d` matrix `M`. -/
def matVecProd {n d : ℕ} (M : Fin n → Fin d → ℤ) (x : Fin d → ℝ) : Fin n → ℝ :=
  fun i => Finset.univ.sum (fun j : Fin d => (M i j : ℝ) * x j)

/-- `M` has full column rank and `ℓ₂/ℓ₁` distortion at most `Δ` (`Δ ≥ 1`): its columns are
independent and `√n · ‖M x‖₂ ≤ Δ · ‖M x‖₁` for every `x`. -/
def HasConstSubspaceDistortion {n d : ℕ} (M : Fin n → Fin d → ℤ) (Δ : ℝ) : Prop :=
  (∀ x : Fin d → ℝ, (∀ i : Fin n, matVecProd M x i = 0) → ∀ j : Fin d, x j = 0) ∧
  (∀ x : Fin d → ℝ,
    (n : ℝ) * vecL2Sq (matVecProd M x) ≤ (Δ ^ 2) * (vecL1 (matVecProd M x)) ^ 2)

/-- Zig-zag decoding of an unsigned machine word into an integer. -/
def decodeZigZagInt (u : ℕ) : ℤ :=
  if u % 2 = 0 then (u / 2 : ℤ) else -((u / 2 + 1 : ℕ) : ℤ)

/-- Decode an integer `n×d` matrix from Word-RAM memory in row-major order. -/
def decodeIntMatrix (n d : ℕ) (mem : ℕ → ℕ) : Fin n → Fin d → ℤ :=
  fun i j => decodeZigZagInt (mem (i.val * d + j.val))

/-- **Explicit real subspace with constant distortion and constant rate** (Indyk 2007; Bhattiprolu,
arXiv:2611.22531): there is a deterministic polynomial-time Word-RAM algorithm that on input `n`
outputs an integer basis of a full-column-rank subspace of `ℝⁿ` with dimension `d ≥ ρ·n` and
`ℓ₂/ℓ₁` distortion at most `Δ`, for fixed constants `ρ, Δ`. -/
def Goal : Prop :=
  ∃ (prog : Prog) (ρ Δ : ℝ) (C deg : ℕ),
    0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Δ ∧ 1 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n →
      let w := wordWidth n
      ∃ steps : ℕ,
        steps ≤ C * (n ^ deg) ∧
        let st := runRAM w prog steps [n]
        st.halted = true ∧
        let d := st.regs 0
        (d : ℝ) ≥ ρ * (n : ℝ) ∧
        d ≤ n ∧
        HasConstSubspaceDistortion (decodeIntMatrix n d st.mem) Δ

end Boundless.Problems.Curated.ExplicitRealSubspaceDistortion
