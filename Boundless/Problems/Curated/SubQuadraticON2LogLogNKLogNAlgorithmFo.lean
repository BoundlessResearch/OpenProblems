/-!
# TC1375: O(n^2 (log log n)^k / log n) Algorithm for Longest Common Increasing Subsequence

Source: Lech Duraj,
"A Sub-Quadratic Algorithm for the Longest Common Increasing Subsequence Problem",
37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020),
LIPIcs Vol. 154, Article 41, pp. 41:1-41:17.

Open Conjecture (Section 5, p. 41:16):
"Taking all this into account, we conjecture that there is an
O(n^2 (log log n)^k / log n) algorithm which uses the significant pairs technique."

By coordinate compression (which runs in `O(n log n)` time), any two length-`n`
sequences over an ordered alphabet can be mapped without loss of generality to
sequences taking values in `Fin (2 * n)`, which fit in `O(log n)`-bit Word-RAM words.
-/

namespace Boundless.Problems.Curated.TC1375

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

/-- Execution state of a `w`-bit Word-RAM: program counter, registers, memory, halted flag, output. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialize a `w`-bit Word-RAM with input words in `mem[0..n-1]` and length `n` in `regs[0]`. -/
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
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- A strictly increasing common subsequence of `A` and `B` witnessed by index lists `idxA, idxB`. -/
def IsCIS {n : Nat} (A B : Fin n → Fin (2 * n)) (idxA idxB : List (Fin n)) : Prop :=
  idxA.length = idxB.length ∧
  (∀ k (hk : k + 1 < idxA.length), (idxA[k]'(Nat.lt_of_succ_lt hk)).val < (idxA[k + 1]'hk).val) ∧
  (∀ k (hk : k + 1 < idxB.length), (idxB[k]'(Nat.lt_of_succ_lt hk)).val < (idxB[k + 1]'hk).val) ∧
  (∀ k (hkA : k < idxA.length) (hkB : k < idxB.length), (A (idxA[k]'hkA)).val = (B (idxB[k]'hkB)).val) ∧
  (∀ k (hk : k + 1 < idxA.length), (A (idxA[k]'(Nat.lt_of_succ_lt hk))).val < (A (idxA[k + 1]'hk)).val)

/-- `L` is the exact Longest Common Increasing Subsequence (LCIS) length of `A` and `B`. -/
def IsLCISLength {n : Nat} (A B : Fin n → Fin (2 * n)) (L : Nat) : Prop :=
  (∃ idxA idxB, IsCIS A B idxA idxB ∧ idxA.length = L) ∧
  (∀ idxA idxB, IsCIS A B idxA idxB → idxA.length ≤ L)

/-- Encode two length-`n` coordinate-compressed sequences into Word-RAM input words. -/
def encodeLCISInput {n : Nat} (A B : Fin n → Fin (2 * n)) : List Nat :=
  [n] ++ (List.finRange n).map (fun i => (A i).val) ++ (List.finRange n).map (fun i => (B i).val)

/-- TC1375 Open Conjecture (STACS 2020): There exists a constant `k` and a standard
    `Theta(log n)`-bit Word-RAM algorithm computing the exact LCIS length of two
    length-`n` sequences in time `O(n^2 * (log log n)^k / log n)`. -/
def tc1375_lcis_subquadratic_conjecture : Prop :=
  ∃ (prog : WordRAMProg) (wordBits : Nat → Nat) (cW k C : Nat),
    cW ≥ 1 ∧ C ≥ 1 ∧
    (∀ s, Nat.log2 (s + 2) + 2 ≤ wordBits s ∧ wordBits s ≤ cW * (Nat.log2 (s + 2) + 2)) ∧
    ∀ (n : Nat) (A B : Fin n → Fin (2 * n)),
      let inp := encodeLCISInput A B
      let t := C * (n * n * (Nat.log2 (Nat.log2 (n + 2) + 2) + 1) ^ k / (Nat.log2 (n + 2) + 1) + n + 1)
      let finalSt := runWordRAM (wordBits inp.length) prog t inp
      finalSt.halted = true ∧ IsLCISLength A B finalSt.output

/-- Non-vacuity witness: for length-1 sequences `[0]` and `[0]`, the exact LCIS length is `1`. -/
theorem tc1375_sanity_witness :
    let A : Fin 1 → Fin 2 := fun _ => ⟨0, by decide⟩
    let B : Fin 1 → Fin 2 := fun _ => ⟨0, by decide⟩
    IsLCISLength A B 1 := by
  dsimp only
  constructor
  · refine ⟨[⟨0, by decide⟩], [⟨0, by decide⟩], ?_, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk; simp at hk
    · intro k hk; simp at hk
    · intro k hkA hkB; simp at hkA; subst hkA; rfl
    · intro k hk; simp at hk
  · intro idxA idxB hcis
    rcases hcis with ⟨_, hincA, _, _, _⟩
    cases h : idxA with
    | nil => exact Nat.zero_le 1
    | cons a rest =>
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons b tail =>
        have hlt := hincA 0 (by simp [h])
        simp [h] at hlt

end Boundless.Problems.Curated.TC1375
