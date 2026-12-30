import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TC1087: Matrix-Multiplication Optimality of Rectangular Rank Computation and Approximate Linear Systems

Primary source:
  Mitali Bafna and Nikhil Vyas,
  "Optimal Fine-grained Hardness of Approximation of Linear Equations",
  arXiv:2106.13210 (ICALP 2021).
  URL: https://arxiv.org/abs/2106.13210

Problem summary:
  Bafna and Vyas (2021) establish a fine-grained reduction from computing the exact rank of
  `n × O(n)` matrices to finding `ε`-approximate solutions to dense linear systems. Their lower
  bound rests on the conjecture that the best known `O(n^ω)` algorithms for exact rank of
  `m × n` (`m ≤ 2n`) bounded-entry integer matrices are optimal up to subpolynomial factors:
  any randomized `O(n^{p/q})` algorithm for exact `m × n` rank yields a randomized
  `O(n^{p/q + δ})` algorithm for `n × n` matrix multiplication for every rational `δ = a / b > 0`.
-/

namespace DriveCurated.Batch207.TC1087

/-! ### Standalone Word-RAM Machine Model (from MachineModel.lean) -/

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

/-- Execution state of a `w`-bit Word-RAM: program counter, register bank, memory, halted flag,
output word. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit Word-RAM with input words stored in `mem[0..n-1]` and length `n` in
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

/-- Execute a `w`-bit Word-RAM for `steps` steps from initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) :
    WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Standard logarithmic word bit-width `w = cW * (⌊log₂(len + 2)⌋ + 4)`. -/
def logWordBits (cW len : ℕ) : ℕ := cW * (Nat.log2 (len + 2) + 4)

/-! ### Bounded-Entry Matrix Encodings and Randomized Exponent Bounds -/

/-- Bounded-entry integer matrices: every entry satisfies `|A_{i,j}| ≤ n`. -/
def BoundedEntries (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, |A i j| ≤ (n : ℤ)

/-- Encode an `m × n` bounded-entry integer matrix as nonnegative offset words `A_{i,j} + n`. -/
def encodeRectIntMatrix (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : List ℕ :=
  m :: n ::
    ((List.finRange m).flatMap fun i => (List.finRange n).map fun j => Int.toNat (A i j + (n : ℤ)))

/-- Encode a pair of `n × n` bounded-entry integer matrices as nonnegative offset words. -/
def encodeSquarePair (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) : List ℕ :=
  n ::
    (((List.finRange n).flatMap fun i =>
        (List.finRange n).map fun j => Int.toNat (A i j + (n : ℤ))) ++
      ((List.finRange n).flatMap fun i =>
        (List.finRange n).map fun j => Int.toNat (B i j + (n : ℤ))))

section
open Classical

/-- A randomized Word-RAM computes the exact `ℚ`-rank of `m × n` (`1 ≤ m ≤ 2n`) bounded-entry
integer matrices in time `T(n) = O(n^{p/q})` (via `(T n)^q ≤ cT * n^p`) with success probability
at least `2/3` over `R(n) ≤ T(n)` coin-flip words. -/
def RandWordRAMRankInExp (p q : ℕ) : Prop :=
  ∃ (prog : WordRAMProg) (cW cT : ℕ) (T R : ℕ → ℕ),
    1 ≤ cW ∧ 1 ≤ cT ∧
    (∀ n, 1 ≤ n → (T n) ^ q ≤ cT * n ^ p ∧ R n ≤ T n) ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
      1 ≤ n → 1 ≤ m → m ≤ 2 * n → BoundedEntries m n A →
      2 * 2 ^ (R n) ≤
        3 * (Finset.univ.filter fun coins : Fin (R n) → Bool =>
          let input := encodeRectIntMatrix m n A ++
            (List.finRange (R n)).map (fun r => if coins r then 1 else 0)
          let st := runWordRAM (logWordBits cW input.length) prog (T n) input
          st.halted = true ∧
          st.output = Matrix.rank (A.map (Int.cast : ℤ → ℚ))).card

/-- A randomized Word-RAM multiplies `n × n` bounded-entry integer matrices in time
`T(n) = O(n^{p/q})` (via `(T n)^q ≤ cT * n^p`), storing offset product entries
`(A * B)_{i,j} + n^3` in memory with success probability at least `2/3`. -/
def RandWordRAMMatMulInExp (p q : ℕ) : Prop :=
  ∃ (prog : WordRAMProg) (cW cT : ℕ) (T R : ℕ → ℕ),
    1 ≤ cW ∧ 1 ≤ cT ∧
    (∀ n, 1 ≤ n → (T n) ^ q ≤ cT * n ^ p ∧ R n ≤ T n) ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
      1 ≤ n → BoundedEntries n n A → BoundedEntries n n B →
      2 * 2 ^ (R n) ≤
        3 * (Finset.univ.filter fun coins : Fin (R n) → Bool =>
          let input := encodeSquarePair n A B ++
            (List.finRange (R n)).map (fun r => if coins r then 1 else 0)
          let st := runWordRAM (logWordBits cW input.length) prog (T n) input
          st.halted = true ∧
          ∀ i j : Fin n,
            st.mem (i.val * n + j.val) = Int.toNat ((A * B) i j + (n : ℤ) ^ 3)).card

end

/--
**Open Problem (Bafna and Vyas, ICALP 2021, arXiv:2106.13210)**:
Exact rectangular matrix rank (`m × n` with `1 ≤ m ≤ 2n`) cannot be computed polynomially faster
than square matrix multiplication: for any rational exponent `p / q ≥ 2`, if randomized
Word-RAM computes `m × n` rank in `O(n^{p/q})` time, then for every rational slack `a / b > 0`,
randomized Word-RAM multiplies `n × n` matrices in `O(n^{p/q + a/b})` time.
-/
def MatrixRankMatrixMultiplicationOptimality : Prop :=
  ∀ (p q : ℕ), 1 ≤ q → 2 * q ≤ p → RandWordRAMRankInExp p q →
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → RandWordRAMMatMulInExp (p * b + a * q) (q * b)

/-! ### Sanity Theorems -/

/-- Sanity check 1: the product of two `n × n` matrices with entries bounded by `n` has all
entries bounded in absolute value by `n^3`, so the offset `(A * B) i j + n^3` is nonnegative. -/
theorem boundedEntries_mul_abs_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : BoundedEntries n n A) (hB : BoundedEntries n n B) (i j : Fin n) :
    |(A * B) i j| ≤ (n : ℤ) ^ 3 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n, |A i k * B k j| ≤ (n : ℤ) * (n : ℤ) := fun k => by
    calc
      |A i k * B k j| = |A i k| * |B k j| := abs_mul _ _
      _ ≤ (n : ℤ) * |B k j| := mul_le_mul_of_nonneg_right (hA i k) (abs_nonneg _)
      _ ≤ (n : ℤ) * (n : ℤ) := mul_le_mul_of_nonneg_left (hB k j) (Int.natCast_nonneg n)
  calc
    |∑ k : Fin n, A i k * B k j| ≤ ∑ k : Fin n, |A i k * B k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (n : ℤ) * (n : ℤ) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = (n : ℤ) ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Sanity check 2: the rational rank of an `m × n` integer matrix is at most `n`. -/
theorem matrix_rank_le_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix.rank (A.map (Int.cast : ℤ → ℚ)) ≤ n :=
  Matrix.rank_le_width (A.map (Int.cast : ℤ → ℚ))

/-- Sanity check 3: shifting bounded-entry values by `+ n` yields nonnegative integers. -/
theorem offset_entry_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : BoundedEntries m n A) (i : Fin m) (j : Fin n) :
    0 ≤ A i j + (n : ℤ) := by
  have h := (abs_le.mp (hA i j)).1
  linarith

/-- Sanity check 4: the logarithmic word bit-width is strictly positive whenever `1 ≤ cW`. -/
theorem logWordBits_pos {cW len : ℕ} (hc : 1 ≤ cW) :
    0 < logWordBits cW len := by
  unfold logWordBits
  exact Nat.mul_pos hc (Nat.succ_pos _)

end DriveCurated.Batch207.TC1087
