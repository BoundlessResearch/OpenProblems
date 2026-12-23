import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log

/-!
# Open Problem CS-F-ALG-0004: The OMv Conjecture

## Problem Statement
In the Online Boolean Matrix-Vector Multiplication (OMv) problem, an `n × n` Boolean matrix
`M` is given first and may be preprocessed; then `n` Boolean vectors `v_1, ..., v_n` arrive
online one at a time, and the Boolean matrix-vector product `M v_i` must be output before
`v_{i+1}` is revealed.

The OMv conjecture (Henzinger, Krinninger, Nanongkai, and Saranurak, STOC 2015) states that
for every constant `ε > 0` (equivalently every positive rational `p / q` with `0 < p < 3 * q`),
there is no `O(n^{3 - p / q})`-time randomized word-RAM algorithm solving OMv with error
probability at most `1 / 3` (i.e., succeeding on all `n` rounds simultaneously with
probability at least `2 / 3`).

## References
- Monika Henzinger, Sebastian Krinninger, Danupon Nanongkai, and Thatchaphol Saranurak,
  *Unifying and Strengthening Hardness for Dynamic Problems via the Online Matrix-Vector
  Multiplication Conjecture*,
  STOC 2015, pp. 21-30 (arXiv:1511.06773; Conjecture 1.1).
- Kasper Green Larsen and Ryan Williams,
  *Faster Online Matrix-Vector Multiplication*,
  SODA 2017, pp. 2182-2189 (arXiv:1605.01695).
-/

namespace Boundless.Curated.CS_F_ALG_0004

/-! ### Boolean Matrix-Vector Multiplication -/

/-- Exact Boolean matrix-vector product `(M * v)_i = ⋁_{j} (M i j ∧ v j)`. -/
def boolMatVec {n : ℕ} (M : Fin n → Fin n → Bool) (v : Fin n → Bool) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => M i j && v j

/-! ### Randomized Word-RAM Model for Online Computation -/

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

/-- Single unit-cost step of a word-RAM program with `w`-bit word arithmetic (`2^w`) and
random bit stream `ρ : ℕ → Bool`. -/
def ramStep (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → Bool)
    (st : RAMState P.numRegs) : RAMState P.numRegs :=
  if st.halted then st
  else
    let mask := 2 ^ w
    match P.code[st.pc]? with
    | none => { st with halted := true }
    | some instr =>
      match instr with
      | .loadConst d c =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then c % mask else st.regs r }
      | .add d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a + st.regs b) % mask else st.regs r }
      | .sub d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a + mask - st.regs b % mask) % mask else st.regs r }
      | .mul d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a * st.regs b) % mask else st.regs r }
      | .div d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a / st.regs b) % mask else st.regs r }
      | .mod d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a % st.regs b) % mask else st.regs r }
      | .bitAnd d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a &&& st.regs b) % mask else st.regs r }
      | .bitOr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ||| st.regs b) % mask else st.regs r }
      | .bitXor d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a ^^^ st.regs b) % mask else st.regs r }
      | .shl d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a <<< (st.regs b % (w + 1))) % mask else st.regs r }
      | .shr d a b =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then (st.regs a >>> (st.regs b % (w + 1))) % mask else st.regs r }
      | .loadMem d addr =>
        { st with pc := st.pc + 1, regs := fun r => if r = d then st.mem (st.regs addr) % mask else st.regs r }
      | .storeMem addr val =>
        { st with pc := st.pc + 1, mem := fun i => if i = st.regs addr then st.regs val % mask else st.mem i }
      | .branchZero a tgt =>
        { st with pc := if st.regs a = 0 then tgt else st.pc + 1 }
      | .branchLt a b tgt =>
        { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
      | .readRand d =>
        { st with pc := st.pc + 1, randPos := st.randPos + 1, regs := fun r => if r = d then (if ρ st.randPos then 1 else 0) else st.regs r }
      | .halt => { st with halted := true }

/-- Run `P` for at most `steps` steps, returning `(finalState, actualStepsUsed)`. -/
def ramRun (P : WordRAMProgram) (w : ℕ) (ρ : ℕ → Bool) :
    ℕ → RAMState P.numRegs → RAMState P.numRegs × ℕ
  | 0, st => (st, 0)
  | t + 1, st =>
    if st.halted then (st, 0)
    else
      let (st', used) := ramRun P w ρ t (ramStep P w ρ st)
      (st', used + 1)

/-! ### Online OMv Protocol Execution -/

/-- An online OMv word-RAM algorithm consists of a preprocessing program `prep` and a
per-vector query program `query` sharing the same register count and memory layout:
- Initial memory before `prep`: `mem 0 = n`, and for `i, j < n`,
  `mem (1 + i * n + j) = if M i j then 1 else 0`, zero elsewhere.
- Before round `k` (`query`), the online vector `v_k` is written into memory cells
  `mem (1 + i) = if v_k i then 1 else 0` (for `i < n`), with `mem 0 = n`, preserving all
  data-structure state stored at addresses `≥ 1 + n`.
- Upon halting of `query`, the round's Boolean output vector `y_k` is read from cells
  `mem (1 + i) ≠ 0` for `i < n`. -/
structure OMvAlgorithm where
  numRegs : ℕ
  prep : List (WordInstr numRegs)
  query : List (WordInstr numRegs)

/-- Initial memory loading `n` and matrix `M`. -/
def initMatrixMem {n : ℕ} (M : Fin n → Fin n → Bool) (addr : ℕ) : ℕ :=
  if addr = 0 then n
  else if addr - 1 < n * n then
    let i := (addr - 1) / n
    let j := (addr - 1) % n
    if hi : i < n then
      if hj : j < n then
        if M ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0
      else 0
    else 0
  else 0

/-- Write online query vector `v` into the designated input buffer `1, ..., n`, leaving all
working memory at addresses `≥ 1 + n` intact. -/
def loadQueryVector {n : ℕ} (mem : ℕ → ℕ) (v : Fin n → Bool) (addr : ℕ) : ℕ :=
  if addr = 0 then n
  else if h : addr - 1 < n then
    if v ⟨addr - 1, h⟩ then 1 else 0
  else mem addr

/-- Pad a finite random coin string `ρ : Fin R → Bool` to an infinite stream. -/
def padRand {R : ℕ} (ρ : Fin R → Bool) (i : ℕ) : Bool :=
  if h : i < R then ρ ⟨i, h⟩ else false

/-- Execute the online OMv protocol on `(M, vs)` with word size `w`, random coins `ρ`, and
total step budget `budget`: returns `true` iff preprocessing and all `n` online rounds halt
within total step budget `budget` and every round outputs the exact Boolean product `M * v_k`. -/
def omvSucceeds (A : OMvAlgorithm) (w budget : ℕ) {n R : ℕ}
    (M : Fin n → Fin n → Bool) (vs : Fin n → Fin n → Bool) (ρ : Fin R → Bool) : Bool :=
  let stream := padRand ρ
  let prepProg : WordRAMProgram := ⟨A.numRegs, A.prep⟩
  let queryProg : WordRAMProgram := ⟨A.numRegs, A.query⟩
  let st0 : RAMState A.numRegs := ⟨0, fun _ => 0, initMatrixMem M, 0, false⟩
  let (stPrep, usedPrep) := ramRun prepProg w stream budget st0
  if !stPrep.halted then false
  else
    let rec runRounds (k : ℕ) (mem : ℕ → ℕ) (rPos rem : ℕ) : Bool :=
      if hk : k < n then
        let stIn : RAMState A.numRegs :=
          ⟨0, fun _ => 0, loadQueryVector mem (vs ⟨k, hk⟩), rPos, false⟩
        let (stOut, used) := ramRun queryProg w stream rem stIn
        if !stOut.halted then false
        else
          let correct := (List.finRange n).all fun i =>
            (stOut.mem (1 + i.val) != 0) == boolMatVec M (vs ⟨k, hk⟩) i
          if !correct then false
          else runRounds (k + 1) stOut.mem stOut.randPos (rem - used)
      else true
    runRounds 0 stPrep.mem stPrep.randPos (budget - usedPrep)

/-! ### Open Problem Statement -/

/-- **The OMv Conjecture**:
For every positive rational `ε = p / q` (`0 < p`, `0 < q`, `p < 3 * q`), there is no
randomized word-RAM algorithm `A` (with standard `Θ(log n)`-bit words
`w = cw * (Nat.log 2 (n + 2) + 1)`) and constant `C ≥ 1` such that for every `n ≥ 1`, there
is a step budget `budget : ℕ` with `budget ^ q ≤ C ^ q * n ^ (3 * q - p)` (i.e.,
`budget ≤ C * n^{3 - p / q}`) on which `A` solves every `n × n` online OMv instance `(M, vs)`
within `budget` total steps with probability at least `2 / 3` over its random bits. -/
def OpenProblem : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q → p < 3 * q →
    ¬ ∃ (A : OMvAlgorithm) (cw C : ℕ),
        1 ≤ cw ∧ 1 ≤ C ∧
        ∀ (n : ℕ), 1 ≤ n →
          let w := cw * (Nat.log 2 (n + 2) + 1)
          ∃ budget : ℕ,
            budget ^ q ≤ C ^ q * n ^ (3 * q - p) ∧
            ∀ (M : Fin n → Fin n → Bool) (vs : Fin n → Fin n → Bool),
              3 * Fintype.card {ρ : Fin budget → Bool // omvSucceeds A w budget M vs ρ = true} ≥
                2 * 2 ^ budget

end Boundless.Curated.CS_F_ALG_0004
