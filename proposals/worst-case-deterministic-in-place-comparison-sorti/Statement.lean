/-!
# TC1201: Worst-Case Deterministic In-Place Comparison Sorting in n lg n + O(n) Total Operations

Primary source:
  Alex Z. Xu and Stephen J. Chick,
  "Near-Optimal In-Place Sorting",
  arXiv:2607.27040v2 [cs.DS] (October 11, 2026), Section 4 ("Concluding Remarks").
  URL: https://arxiv.org/abs/2607.27040

Verbatim open quote (arXiv:2607.27040v2, Section 4):
  "We leave as an open problem the task of retaining the bound of n\lg n + O(n) total
   operations in the worst case."

Immediately following sentence:
  "The deterministic cache line stands as the only remaining obstacle to optimality, limiting
   the deterministic approach at n\lg n + O(n\lg^{(t)}n) comparisons and O(tn) moves (where t is
   an integer parameter satisfying 2 <= t <= \lg^* n - 1), which results in a slightly looser
   total operation bound of n\lg n + O(n\lg^* n) when t \approx \lg^* n."

Formalization notes:
  - Self-contained (core Lean 4, zero external imports).
  - Preserved directly from Batch 236 `Domain6_TheoryCS.lean` (`lean_status = supplied_ok`):
    models a uniform deterministic in-place comparison-and-swap sorting machine with `O(1)`
    word-bounded auxiliary registers, charging 1 operation per array comparison (`cmpArr`) or
    array swap (`swapArr`), and asks for worst-case total operations `≤ n * Nat.log2 n + c * n`.
  - Sanity witness verifies that a 5-instruction program sorts `[1, 0]` in at most 2 operations.
-/

namespace DriveCurated.Batch236.TC1201

/-- Instructions of a deterministic in-place comparison-and-swap sorting machine with
    `auxRegs` auxiliary index/counter registers (each storing a natural number `≤ n`). -/
inductive SortInstr where
  | halt : SortInstr
  | setReg (r val : Nat) : SortInstr
  | copyReg (dst src : Nat) : SortInstr
  | addReg (dst src : Nat) : SortInstr
  | subReg (dst src : Nat) : SortInstr
  | cmpArr (r1 r2 targetLt : Nat) : SortInstr    -- costs 1 comparison
  | swapArr (r1 r2 : Nat) : SortInstr             -- costs 1 move
  | jmpLt (r1 r2 target : Nat) : SortInstr
  | jmp (target : Nat) : SortInstr

/-- State of an in-place sorting machine on an array of length `n`. -/
structure SortState (n auxRegs : Nat) where
  pc : Nat
  halted : Bool
  arr : Fin n → Nat
  regs : Fin auxRegs → Nat
  ops : Nat

/-- Update array by swapping positions `i` and `j`. -/
def swapAt {n : Nat} (arr : Fin n → Nat) (i j : Fin n) : Fin n → Nat :=
  fun k => if k = i then arr j else if k = j then arr i else arr k

/-- Update register `r` to value `v` (clamped to `0 .. n` for `O(1)` word-size fidelity). -/
def setRegAt {auxRegs : Nat} (n : Nat) (regs : Fin auxRegs → Nat)
    (r v : Nat) : Fin auxRegs → Nat :=
  fun k => if k.val = r then min v n else regs k

/-- Read register `r` (`0` if out of range). -/
def getRegAt {auxRegs : Nat} (regs : Fin auxRegs → Nat) (r : Nat) : Nat :=
  if h : r < auxRegs then regs ⟨r, h⟩ else 0

/-- Single deterministic step of an in-place sorting program. -/
def stepSort {n auxRegs : Nat} (prog : List SortInstr)
    (st : SortState n auxRegs) : SortState n auxRegs :=
  if st.halted then st
  else
    match prog[st.pc]? with
    | none => { st with halted := true }
    | some SortInstr.halt => { st with halted := true }
    | some (SortInstr.setReg r v) =>
        { st with pc := st.pc + 1, regs := setRegAt n st.regs r v }
    | some (SortInstr.copyReg d s) =>
        { st with pc := st.pc + 1, regs := setRegAt n st.regs d (getRegAt st.regs s) }
    | some (SortInstr.addReg d s) =>
        { st with pc := st.pc + 1,
                  regs := setRegAt n st.regs d (getRegAt st.regs d + getRegAt st.regs s) }
    | some (SortInstr.subReg d s) =>
        { st with pc := st.pc + 1,
                  regs := setRegAt n st.regs d (getRegAt st.regs d - getRegAt st.regs s) }
    | some (SortInstr.cmpArr r1 r2 tgt) =>
        let i := getRegAt st.regs r1
        let j := getRegAt st.regs r2
        if hi : i < n then
          if hj : j < n then
            let nextPc := if st.arr ⟨i, hi⟩ < st.arr ⟨j, hj⟩ then tgt else st.pc + 1
            { st with pc := nextPc, ops := st.ops + 1 }
          else { st with pc := st.pc + 1, ops := st.ops + 1 }
        else { st with pc := st.pc + 1, ops := st.ops + 1 }
    | some (SortInstr.swapArr r1 r2) =>
        let i := getRegAt st.regs r1
        let j := getRegAt st.regs r2
        if hi : i < n then
          if hj : j < n then
            { st with pc := st.pc + 1, arr := swapAt st.arr ⟨i, hi⟩ ⟨j, hj⟩, ops := st.ops + 1 }
          else { st with pc := st.pc + 1, ops := st.ops + 1 }
        else { st with pc := st.pc + 1, ops := st.ops + 1 }
    | some (SortInstr.jmpLt r1 r2 tgt) =>
        let nextPc := if getRegAt st.regs r1 < getRegAt st.regs r2 then tgt else st.pc + 1
        { st with pc := nextPc }
    | some (SortInstr.jmp tgt) => { st with pc := tgt }

/-- Execute `fuel` steps of an in-place sorting program. -/
def runSort {n auxRegs : Nat} (prog : List SortInstr) :
    Nat → SortState n auxRegs → SortState n auxRegs
  | 0, st => st
  | fuel + 1, st => runSort prog fuel (stepSort prog st)

/-- Initial state with register 0 holding `n` and all other auxiliary registers set to `0`. -/
def initSortState (n auxRegs : Nat) (arr : Fin n → Nat) : SortState n auxRegs :=
  { pc := 0, halted := false, arr := arr,
    regs := fun r => if r.val = 0 then n else 0, ops := 0 }

/-- `arr` is sorted in nondecreasing order. -/
def IsSortedArr {n : Nat} (arr : Fin n → Nat) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → arr i ≤ arr j

/-- `arr` is a permutation of `0 .. n-1`. -/
def IsPermOfRange {n : Nat} (arr : Fin n → Nat) : Prop :=
  (∀ i : Fin n, arr i < n) ∧ (∀ i j : Fin n, arr i = arr j → i = j)

/--
Open Problem TC1201 (Xu and Chick, `arXiv:2607.27040v2`, Section 4):
Does there exist a uniform deterministic in-place comparison-based sorting program using
`O(1)` auxiliary registers (`auxRegs`) that sorts every permutation of length `n ≥ 1` in at
most `n * Nat.log2 n + c * n` total comparison-plus-move operations in the worst case?
-/
def WorstCaseInPlaceSortingNLogNPlusLinear : Prop :=
  ∃ (auxRegs c : Nat) (prog : List SortInstr),
    auxRegs ≥ 1 ∧
    ∀ (n : Nat) (arr : Fin n → Nat),
      n ≥ 1 →
      IsPermOfRange arr →
      ∃ fuel : Nat,
        let finSt := runSort prog fuel (initSortState n auxRegs arr)
        finSt.halted = true ∧
        IsSortedArr finSt.arr ∧
        finSt.ops ≤ n * Nat.log2 n + c * n

/-- Sanity witness for TC1201: a 5-instruction in-place program sorts `[1, 0]` in 2 operations. -/
theorem tc1201_sanity_witness :
    let prog : List SortInstr :=
      [SortInstr.setReg 0 0, SortInstr.setReg 1 1,
       SortInstr.cmpArr 0 1 4, SortInstr.swapArr 0 1, SortInstr.halt]
    let arr : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 0
    let finSt := runSort prog 6 (initSortState 2 2 arr)
    finSt.halted = true ∧ IsSortedArr finSt.arr ∧ finSt.ops ≤ 2 := by
  refine ⟨by decide, ?_, by decide⟩
  exact (by decide : ∀ i j : Fin 2, i.val ≤ j.val →
    (runSort [SortInstr.setReg 0 0, SortInstr.setReg 1 1,
      SortInstr.cmpArr 0 1 4, SortInstr.swapArr 0 1, SortInstr.halt] 6
      (initSortState 2 2 (fun idx => if idx.val = 0 then 1 else 0))).arr i ≤
    (runSort [SortInstr.setReg 0 0, SortInstr.setReg 1 1,
      SortInstr.cmpArr 0 1 4, SortInstr.swapArr 0 1, SortInstr.halt] 6
      (initSortState 2 2 (fun idx => if idx.val = 0 then 1 else 0))).arr j)

end DriveCurated.Batch236.TC1201
