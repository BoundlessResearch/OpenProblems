import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log

/-!
# Open Problem CS-F-CPLX-0017: The Orthogonal Vectors Hypothesis

## Problem Statement
Given two sets `A, B` of `n` Boolean vectors each in `{0, 1}^d`, the Orthogonal Vectors
(OV) problem asks to decide whether there exist `a ∈ A` and `b ∈ B` such that
`⟨a, b⟩ = 0` (i.e., `∀ k, ¬(a k ∧ b k)`).

The Orthogonal Vectors Hypothesis (OVH) states that for every constant `ε > 0`
(equivalently every positive rational `p / q` with `0 < p < 2 * q`), there exists a
constant `c ≥ 1` such that for dimension `d = c * (⌊log₂ n⌋ + 1)`, OV cannot be solved in
`O(n^{2 - p / q})` time by a randomized word-RAM algorithm (with standard `Θ(log n)`-bit
words and error probability at most `1 / 3`).

## References
- Karl Bringmann,
  *Fine-Grained Complexity Theory: Conditional Lower Bounds for Computational Geometry*,
  arXiv:2110.10283 (2021).
- Ryan Williams,
  *A New Algorithm for Optimal 2-Constraint Satisfaction and Its Implications*,
  Theoretical Computer Science 348(2-3) (2005), 357-365.
- Amir Abboud, Ryan Williams, and Huacheng Yu,
  *More Applications of the Polynomial Method to Algorithm Design*,
  SODA 2015, pp. 218-230.
-/

namespace Boundless.Curated.CS_F_CPLX_0017

/-! ### Orthogonal Vectors Instance -/

/-- Exact orthogonality predicate for two Boolean vectors in `{0, 1}^d`:
`⟨a, b⟩ = 0` iff no coordinate has both `a k = true` and `b k = true`. -/
def areOrthogonal {d : ℕ} (a b : Fin d → Bool) : Prop :=
  ∀ k : Fin d, ¬ (a k = true ∧ b k = true)

/-- Existence of an orthogonal pair `(a, b) ∈ A × B`. -/
def hasOrthogonalPair {n d : ℕ} (A B : Fin n → Fin d → Bool) : Prop :=
  ∃ i j : Fin n, areOrthogonal (A i) (B j)

/-! ### Randomized Word-RAM Model -/

/-- Standard unit-cost word-RAM instructions over `w`-bit unsigned integers (`mod 2^w`),
with clamped shifts (`≥ w` yields `0`) and unit-cost uniform random `w`-bit word draws. -/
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
word stream `ρ : ℕ → ℕ`. -/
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

/-- Initial memory convention for an OV instance `(A, B)`:
- `mem 0 = n`, `mem 1 = d`,
- `mem (2 + i * d + k) = if A i k then 1 else 0` for `i < n, k < d`,
- `mem (2 + n * d + j * d + k) = if B j k then 1 else 0` for `j < n, k < d`,
- zero elsewhere. Upon halting, the decision bit is read from `mem 0 ≠ 0`. -/
def initOVMem {n d : ℕ} (A B : Fin n → Fin d → Bool) (addr : ℕ) : ℕ :=
  if addr = 0 then n
  else if addr = 1 then d
  else if addr - 2 < n * d then
    let off := addr - 2
    let i := off / d
    let k := off % d
    if hi : i < n then
      if hk : k < d then
        if A ⟨i, hi⟩ ⟨k, hk⟩ then 1 else 0
      else 0
    else 0
  else if addr - 2 < 2 * n * d then
    let off := addr - 2 - n * d
    let j := off / d
    let k := off % d
    if hj : j < n then
      if hk : k < d then
        if B ⟨j, hj⟩ ⟨k, hk⟩ then 1 else 0
      else 0
    else 0
  else 0

/-- Pad a finite sequence of `budget` random `w`-bit words to an infinite stream. -/
def padRandWords {budget w : ℕ} (ρ : Fin budget → Fin (2 ^ w)) (i : ℕ) : ℕ :=
  if h : i < budget then (ρ ⟨i, h⟩).val else 0

/-- Decidable Boolean test for `hasOrthogonalPair A B`. -/
def hasOrthogonalPairBool {n d : ℕ} (A B : Fin n → Fin d → Bool) : Bool :=
  (List.finRange n).any fun i =>
    (List.finRange n).any fun j =>
      (List.finRange d).all fun k => !(A i k && B j k)

/-- `P` succeeds on OV instance `(A, B)` within `budget` steps on random words `ρ` iff it
halts within `budget` steps and writes the exact decision bit into `mem 0 ≠ 0`. -/
def ovSucceeds (P : WordRAMProgram) (w budget : ℕ) {n d : ℕ}
    (A B : Fin n → Fin d → Bool) (ρ : Fin budget → Fin (2 ^ w)) : Bool :=
  let st0 : RAMState P.numRegs := ⟨0, fun _ => 0, initOVMem A B, 0, false⟩
  let st := ramRun P w (padRandWords ρ) budget st0
  st.halted && ((st.mem 0 != 0) == hasOrthogonalPairBool A B)

/-! ### Open Problem Statement -/

/-- **The Orthogonal Vectors Hypothesis (OVH)**:
For every positive rational `ε = p / q` (`0 < p`, `0 < q`, `p < 2 * q`), there exists a
constant `c ≥ 1` such that for dimension `d = c * (Nat.log 2 n + 1)`, there is no
randomized word-RAM algorithm `P` (with `Θ(log n)`-bit words `w = cw * (Nat.log 2 (n + 2) + 1)`)
and constants `C ≥ 1`, `n0` such that for all `n ≥ n0`, there is a step budget `budget`
with `budget ^ q ≤ C ^ q * n ^ (2 * q - p)` (i.e., `budget ≤ C * n^{2 - p / q}`) on which
`P` solves every `(n, d)` OV instance `(A, B)` with probability at least `2 / 3`. -/
def OpenProblem : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q → p < 2 * q →
    ∃ c : ℕ, 1 ≤ c ∧
      ¬ ∃ (P : WordRAMProgram) (cw C n0 : ℕ),
          1 ≤ cw ∧ 1 ≤ C ∧
          ∀ (n : ℕ), n0 ≤ n →
            let d := c * (Nat.log 2 n + 1)
            let w := cw * (Nat.log 2 (n + 2) + 1)
            ∃ budget : ℕ,
              budget ^ q ≤ C ^ q * n ^ (2 * q - p) ∧
              ∀ (A B : Fin n → Fin d → Bool),
                3 * Fintype.card {ρ : Fin budget → Fin (2 ^ w) //
                  ovSucceeds P w budget A B ρ = true} ≥
                  2 * (2 ^ w) ^ budget

end Boundless.Curated.CS_F_CPLX_0017
