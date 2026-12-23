import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem CS-F-ALG-0060: Linear-Time Integer Sorting on the Word RAM

## Problem Statement
On a word RAM with word size `w ≥ log₂ n + O(1)` (sufficient to address the `n` input words
and linear working space) and the standard unit-cost instructions (addition, subtraction,
multiplication, bitwise Boolean operations, shifts, indirect memory access, branching, and
unit-cost uniform random `w`-bit word draws), is there a deterministic or Las Vegas
randomized algorithm that sorts any `n` integers from `{0, ..., 2^w - 1}` in `O(n)` expected
time, with the constant factor independent of `w`?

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

/-- Standard unit-cost word-RAM instructions over `w`-bit unsigned integers (`mod 2^w`):
addition, subtraction, multiplication, bitwise Boolean operations, shifts, indirect memory
load/store, branching, unit-cost uniform random `w`-bit word draw `readRandWord`, and `halt`. -/
inductive WordInstr (numRegs : ℕ) : Type where
  | loadConst : Fin numRegs → ℕ → WordInstr numRegs
  | add : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | sub : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | mul : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitAnd : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitOr : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | bitXor : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | shl : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | shr : Fin numRegs → Fin numRegs → Fin numRegs → WordInstr numRegs
  | loadMem : Fin numRegs → Fin numRegs → WordInstr numRegs
  | storeMem : Fin numRegs → Fin numRegs → WordInstr numRegs
  | branchZero : Fin numRegs → ℕ → WordInstr numRegs
  | branchLt : Fin numRegs → Fin numRegs → ℕ → WordInstr numRegs
  | readRandWord : Fin numRegs → WordInstr numRegs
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

/-- Single unit-cost step of `P` with `w`-bit word arithmetic (`mod 2^w`) and random `w`-bit
word stream `ρ : ℕ → ℕ`. Shifts by `≥ w` bits evaluate to `0`. -/
def ramStep (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → ℕ)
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
      | .bitAnd d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a &&& st.regs b) % mask else st.regs r }
      | .bitOr d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ||| st.regs b) % mask else st.regs r }
      | .bitXor d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ^^^ st.regs b) % mask else st.regs r }
      | .shl d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (if st.regs b ≥ w then 0 else (st.regs a <<< st.regs b) % mask) else st.regs r }
      | .shr d a b => { st with pc := st.pc + 1, regs := fun r => if r = d then (if st.regs b ≥ w then 0 else (st.regs a >>> st.regs b) % mask) else st.regs r }
      | .loadMem d addr => { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem (st.regs addr) % mask else st.regs r }
      | .storeMem addr val => { st with pc := st.pc + 1, mem := fun i => if i = st.regs addr then st.regs val % mask else st.mem i }
      | .branchZero a tgt => { st with pc := if st.regs a = 0 then tgt else st.pc + 1 }
      | .branchLt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
      | .readRandWord d => { st with pc := st.pc + 1, randPos := st.randPos + 1, regs := fun r => if r = d then ρ st.randPos % mask else st.regs r }
      | .halt => { st with halted := true }

/-- Run `P` for `t` steps from `st`. -/
def ramRun (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → ℕ) :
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

/-- Pad a finite sequence of `t` random `w`-bit words `ρ : Fin t → Fin (2 ^ w)` to an
infinite stream. -/
def padRandWords {t w : ℕ} (ρ : Fin t → Fin (2 ^ w)) (i : ℕ) : ℕ :=
  if h : i < t then (ρ ⟨i, h⟩).val else 0

/-- Number of `t`-word random prefixes `ρ : Fin t → Fin (2 ^ w)` on which `P` has not
halted after `t` steps on `(w, a)`. Because a `t`-step run reads at most `t` random words,
`Pr[T > t] = notHaltedCount / (2^w)^t`. -/
def notHaltedCount (P : WordRAMProgram) {n : ℕ} (w : ℕ)
    (a : Fin n → ℕ) (t : ℕ) : ℕ :=
  Fintype.card {ρ : Fin t → Fin (2 ^ w) //
    (ramRun P w (padRandWords ρ) t (initSortState P w a)).halted = false}

/-! ### Open Problem Statement -/

/-- **Linear-Time Word-RAM Integer Sorting for Every Word Size**:
There exist a word-RAM program `P` (deterministic or Las Vegas randomized), a time constant
`C ≥ 1`, and a linear-space addressing slack `s ≥ 1` (both independent of `n` and `w`) such
that for every `n ≥ 1`, every word size `w` with `s * n + 2 ≤ 2^w` (ensuring all input/output
cells `0, ..., n + 1` and `(s - 1) * n` linear working-memory cells fit in `w`-bit addresses),
and every array `a : Fin n → ℕ` of `w`-bit integers (`a i < 2^w`):
1. (Zero-error correctness) whenever `P` halts at step `t` on random prefix
   `ρ : Fin t → Fin (2^w)`, the output array in memory cells `2, ..., n + 1` is a sorted
   permutation of `a`;
2. (Linear expected time) `E[T] = ∑_{t=0}^∞ Pr[T > t] ≤ C * n`, expressed equivalently in
   exact integer arithmetic via all finite prefix sums
   `∑_{t < M} notHaltedCount P w a t * (2^w)^(M - t) ≤ C * n * (2^w)^M`. -/
def OpenProblem : Prop :=
  ∃ (P : WordRAMProgram) (C s : ℕ),
    1 ≤ C ∧ 1 ≤ s ∧
    ∀ (n w : ℕ), 1 ≤ n → s * n + 2 ≤ 2 ^ w →
      ∀ (a : Fin n → ℕ), (∀ i : Fin n, a i < 2 ^ w) →
        (∀ (t : ℕ) (ρ : Fin t → Fin (2 ^ w)),
          let st := ramRun P w (padRandWords ρ) t (initSortState P w a)
          st.halted = true → isSortedPerm a (readOutArray st.mem n)) ∧
        (∀ M : ℕ,
          (Finset.range M).sum (fun t => notHaltedCount P w a t * (2 ^ w) ^ (M - t)) ≤
            C * n * (2 ^ w) ^ M)

end Boundless.Curated.CS_F_ALG_0060
