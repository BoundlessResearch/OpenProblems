import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem CS-F-ALG-0060: Linear-Time Integer Sorting on the Word RAM

## Problem Statement
On a word RAM with word size `w ≥ log₂ n` (equivalently `n ≤ 2^w`) and the standard
unit-cost instructions (addition, subtraction, multiplication, division, bitwise Boolean
operations, shifts, indirect memory access, branching, and random-bit reads), is there a
deterministic or Las Vegas randomized algorithm that sorts any `n` integers from
`{0, ..., 2^w - 1}` in `O(n)` expected time, with the constant factor independent of `w`?

## References
- Erik D. Demaine,
  *MIT 6.851: Advanced Data Structures (Spring 2007), Lecture 17* (April 18, 2007).
- Yijie Han and Mikkel Thorup,
  *Integer Sorting in O(n sqrt(log log n)) Expected Time and Linear Space*,
  FOCS 2002, pp. 135-144.
- Yijie Han,
  *Sorting Real Numbers in O(n sqrt(log n)) Time and Linear Space*,
  arXiv:1801.00776 (2018).
-/

namespace Boundless.Curated.CS_F_ALG_0060

/-! ### Randomized Word-RAM Model -/

/-- Standard unit-cost word-RAM instructions over `w`-bit unsigned integers (`mod 2^w`).
`readRand r` reads the next random bit into register `r` and advances the random-tape index. -/
inductive WordInstr (numRegs : ℕ) : Type where
  | loadConst : Fin numRegs → ℕ → WordInstr numRegs
  | add : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | sub : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | mul : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | div : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | mod : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitAnd : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitOr : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitXor : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | shl : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | shr : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | loadMem : Fin numRegs → Fin numRegs → WordInstr numRegs
  | storeMem : Fin numRegs → Fin numRegs → WordInstr numRegs
  | branchZero : Fin numRegs → ℕ → WordInstr numRegs
  | branchLt : Fin numRegs → Fin numRegs → ℕ → WordInstr numRegs
  | readRand : Fin numRegs → WordInstr numRegs
  | halt : WordInstr numRegs

/-- A finite word-RAM program with `numRegs` registers. -/
structure WordRAMProgram where
  numRegs : ℕ
  code : List (WordInstr numRegs)

/-- Machine state of a word-RAM execution with word size `w` bits. -/
structure RAMState (numRegs : ℕ) where
  pc : ℕ
  regs : Fin numRegs → ℕ
  mem : ℕ → ℕ
  randPos : ℕ
  halted : Bool

/-- Single unit-cost step of `P` with `w`-bit word arithmetic (`mod 2^w`) and random bit
stream `ρ : ℕ → Bool`. -/
def ramStep (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → Bool)
    (st : RAMState P.numRegs) : RAMState P.numRegs :=
  if st.halted then st
  else
    let mask := 2 ^ w
    match P.code[st.pc]? with
    | none => { st with halted := true }
    | some instr =>
      match instr with
      | .loadConst d c => { st with pc := st.pc + 1, regs := fun r => if r = d then c % mask else st.regs r }
      | .add d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a + st.regs b) % mask else st.regs r }
      | .sub d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a + mask - st.regs b % mask) % mask else st.regs r }
      | .mul d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a * st.regs b) % mask else st.regs r }
      | .div d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a / st.regs b) % mask else st.regs r }
      | .mod d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a % st.regs b) % mask else st.regs r }
      | .bitAnd d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a &&& st.regs b) % mask else st.regs r }
      | .bitOr d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ||| st.regs b) % mask else st.regs r }
      | .bitXor d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ^^^ st.regs b) % mask else st.regs r }
      | .shl d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a <<< (st.regs b % (w + 1))) % mask else st.regs r }
      | .shr d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a >>> (st.regs b % (w + 1))) % mask else st.regs r }
      | .loadMem d addr => { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem (st.regs addr) % mask else st.regs r }
      | .storeMem addr val => { st with pc := st.pc + 1, mem := fun i => if i = st.regs addr then st.regs val % mask else st.mem i }
      | .branchZero a tgt => { st with pc := if st.regs a = 0 then tgt else st.pc + 1 }
      | .branchLt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
      | .readRand d => { st with pc := st.pc + 1, randPos := st.randPos + 1, regs := fun r => if r = d then (if ρ st.randPos then 1 else 0) else st.regs r }
      | .halt => { st with halted := true }

/-- Run `P` for `t` steps from `st`. -/
def ramRun (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → Bool) :
    ℕ → RAMState P.numRegs → RAMState P.numRegs
  | 0, st => st
  | t + 1, st => ramRun P w ρ t (ramStep P w ρ st)

/-! ### Sorting Specification and Exact Expected Running Time -/

/-- Initial memory convention: `mem 0 = n`, `mem 1 = w`, and for `i < n`,
`mem (2 + i) = a i`, zero elsewhere. -/
def initSortMem {n : ℕ} (w : ℕ) (a : Fin n → ℕ) (addr : ℕ) : ℕ :=
  if addr = 0 then n
  else if addr = 1 then w
  else if h : addr - 2 < n then a ⟨addr - 2, h⟩
  else 0

/-- Initial machine state for sorting `a` with word size `w`. -/
def initSortState (P : WordRAMProgram) {n : ℕ} (w : ℕ) (a : Fin n → ℕ) : RAMState P.numRegs :=
  ⟨0, fun _ => 0, initSortMem w a, 0, false⟩

/-- Read the output array of length `n` from memory cells `2, ..., n + 1`. -/
def readOutArray (mem : ℕ → ℕ) (n : ℕ) (i : Fin n) : ℕ :=
  mem (2 + i.val)

/-- `b` is a non-decreasing permutation of `a`. -/
def isSortedPerm {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, i ≤ j → b i ≤ b j) ∧
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, b i = a (σ i)

/-- Pad a finite random coin string `ρ : Fin t → Bool` to an infinite stream. -/
def padRand {t : ℕ} (ρ : Fin t → Bool) (i : ℕ) : Bool :=
  if h : i < t then ρ ⟨i, h⟩ else false

/-- Number of `t`-bit random prefixes on which `P` has not halted after `t` steps on `(w, a)`.
Because a `t`-step run reads at most `t` random bits, `Pr[T > t] = notHaltedCount / 2^t`. -/
def notHaltedCount (P : WordRAMProgram) {n : ℕ} (w : ℕ)
    (a : Fin n → ℕ) (t : ℕ) : ℕ :=
  Fintype.card {ρ : Fin t → Bool //
    (ramRun P w (padRand ρ) t (initSortState P w a)).halted = false}

/-! ### Open Problem Statement -/

/-- **Linear-Time Word-RAM Integer Sorting for Every Word Size**:
There exists a word-RAM program `P` (deterministic or Las Vegas randomized) and a constant
`C ≥ 1` independent of `w` such that for every `n ≥ 1`, every word size `w` with `n ≤ 2^w`,
and every array `a : Fin n → ℕ` of `w`-bit integers (`a i < 2^w`):
1. (Zero-error correctness) whenever `P` halts at step `t` on random prefix `ρ : Fin t → Bool`,
   the output array in memory cells `2, ..., n + 1` is a sorted permutation of `a`;
2. (Linear expected time) `E[T] = ∑_{t=0}^∞ Pr[T > t] ≤ C * n`, expressed equivalently in
   exact integer arithmetic via all finite prefix sums
   `∑_{t < M} notHaltedCount P w a t * 2^(M - t) ≤ C * n * 2^M`. -/
def OpenProblem : Prop :=
  ∃ (P : WordRAMProgram) (C : ℕ),
    1 ≤ C ∧
    ∀ (n w : ℕ), 1 ≤ n → n ≤ 2 ^ w →
      ∀ (a : Fin n → ℕ), (∀ i : Fin n, a i < 2 ^ w) →
        (∀ (t : ℕ) (ρ : Fin t → Bool),
          let st := ramRun P w (padRand ρ) t (initSortState P w a)
          st.halted = true → isSortedPerm a (readOutArray st.mem n)) ∧
        (∀ M : ℕ,
          (Finset.range M).sum (fun t => notHaltedCount P w a t * 2 ^ (M - t)) ≤
            C * n * 2 ^ M)

end Boundless.Curated.CS_F_ALG_0060
