/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138db-TC813): can merge-width
be approximated efficiently (in FPT time)?

Source: Drabik, Dumas, Geniet, Nowakowski, Pilipczuk and Toruńczyk, "Variants of Merge-Width and
Applications" (arXiv:2602.23867v1, 2026): "A central open question is whether merge-width can be
efficiently approximated." Their Theorem 1.4 computes, in time `2^n · n^{O(1)}`, a merge sequence
of radius-`r` width at most `f(mw_{734r}(G))`. Dreier and Toruńczyk's FO model checking on
classes of bounded merge-width (arXiv:2502.18065) assumes the sequence is part of the input. Dreier, Mählmann, Pilipczuk and Toruńczyk (arXiv:2611.06804) compute
merge sequences of width `n^{o(1)}` on monadically dependent classes, not of width bounded by a
function of the merge-width.

What `Goal` states: for every radius `r ≥ 1` there are a radius `r'`, one word-RAM program (with
word length `stdWordBits (|x| + timeLimit)` so workspace up to `timeLimit` is addressable), a
computable (`Nat.Partrec`) function `f`, a function `g`, and a constant `c` such that for every simple graph `G` on `n ≥ 1` vertices and
every `w` with `mw_{r'}(G) ≤ w`, the program, given `(G, w)`, halts within `f(w) · (|x|+1)^c`
steps and writes (in `mem[0 .. output−1]`) a merge sequence of `G` of radius-`r` width at most
`g(w)`.

Formalisation choices:
* Merge sequences as in Sec. 1.1 of the source: pairs `(P_t, R_t)` with `P_1` the partition into
  singletons, the last partition `{V}`, ever coarser partitions, growing symmetric loopless sets
  `R_t` of resolved pairs, and for all parts `A, B ∈ P_t` (possibly equal) the unresolved pairs
  between `A` and `B` are all edges or all non-edges. Parts are given by a labelling
  `part : V → V`.
* Radius-`r` width: the maximum over `t` and `v` of the number of parts of `P_t` meeting the
  radius-`r` ball of `v` in the graph `(V, R_{t+1})` (the source notes that using `R_t` changes
  the width by at most 1).
* "Efficiently approximated" is read, following the shape of Theorem 1.4, as FPT time
  `f(w)·|x|^c` with output radius-`r` width bounded by a function of `mw_{r'}(G)` for some
  radius `r'` depending on `r`. A polynomial-time algorithm, or one with `r' = r`, is stronger
  and implies `Goal`. The promise `mw_{r'}(G) ≤ w` is given with `w` as part of the input; on
  other inputs nothing is required.
* Deterministic word-RAM with `Θ(log |x|)`-bit words (same model as other word-RAM entries).
-/
import Mathlib.Computability.Partrec
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.MergeWidthFptApproximation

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

/-! ### Merge sequences -/

/-- Adjacency matrix. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Loopless and symmetric. -/
def Simple {n : Nat} (G : Graph n) : Prop := (∀ v, G v v = false) ∧ ∀ u v, G u v = G v u

/-- One step: a partition (by labels) and the set of resolved pairs. -/
structure MergeState (n : Nat) where
  part : Fin n → Fin n
  resolved : Fin n → Fin n → Bool

/-- Resolved pairs are symmetric and loopless; unresolved pairs between any two parts are
    homogeneous. -/
def Consistent {n : Nat} (G : Graph n) (st : MergeState n) : Prop :=
  (∀ v, st.resolved v v = false) ∧ (∀ u v, st.resolved u v = st.resolved v u) ∧
  ∀ a b : Fin n,
    (∀ u v, u ≠ v → st.part u = a → st.part v = b → st.resolved u v = false → G u v = true) ∨
    (∀ u v, u ≠ v → st.part u = a → st.part v = b → st.resolved u v = false → G u v = false)

/-- Consecutive states: coarser partition, more resolved pairs. -/
def Chain {n : Nat} (G : Graph n) : List (MergeState n) → Prop
  | [] => False
  | [s] => Consistent G s
  | s₁ :: s₂ :: rest =>
    Consistent G s₁ ∧ (∀ u v, s₁.part u = s₁.part v → s₂.part u = s₂.part v) ∧
      (∀ u v, s₁.resolved u v = true → s₂.resolved u v = true) ∧ Chain G (s₂ :: rest)

/-- A merge sequence of `G`: from singletons to a single part. -/
def IsMergeSequence {n : Nat} (G : Graph n) (seq : List (MergeState n)) : Prop :=
  ∃ first last : MergeState n, seq.head? = some first ∧ seq.getLast? = some last ∧
    (∀ u v, first.part u = first.part v → u = v) ∧ (∀ u v, last.part u = last.part v) ∧
    Chain G seq

/-- `u` is within distance `r` of `v` in the graph `R`. -/
def WithinDist {n : Nat} (R : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Prop
  | 0, v, u => v = u
  | r + 1, v, u => WithinDist R r v u ∨ ∃ y, WithinDist R r v y ∧ R y u = true

/-- At most `w` parts of `st` meet each radius-`r` ball of `(V, Rnext)`. -/
def StepWidthAtMost {n : Nat} (st : MergeState n) (Rnext : Fin n → Fin n → Bool) (r w : Nat) :
    Prop :=
  ∀ v, ∃ reps : List (Fin n), reps.length ≤ w ∧ ∀ u, WithinDist Rnext r v u → st.part u ∈ reps

/-- Radius-`r` width at most `w` (balls measured in the next step's resolved graph). -/
def WidthAtMost {n : Nat} (r w : Nat) : List (MergeState n) → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest => StepWidthAtMost s₁ s₂.resolved r w ∧ WidthAtMost r w (s₂ :: rest)

/-- `mw_r(G) ≤ w`. -/
def MergeWidthAtMost {n : Nat} (G : Graph n) (r w : Nat) : Prop :=
  ∃ seq, IsMergeSequence G seq ∧ WidthAtMost r w seq

/-! ### Encodings -/

/-- Little-endian binary digits as words. -/
def bitWords : Nat → List Nat
  | 0 => []
  | n + 1 => ((n + 1) % 2) :: bitWords ((n + 1) / 2)
decreasing_by omega

/-- Prefix-free: number of bits, then the bits. -/
def encodeNatWords (k : Nat) : List Nat := (bitWords k).length :: bitWords k

/-- Input words: `n`, then `w` and the adjacency matrix. -/
def encodeInput {n : Nat} (G : Graph n) (w : Nat) : List Nat :=
  [n] ++ encodeNatWords w ++
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => if G i j then 1 else 0

/-- A state: the `n` part labels, then the resolved matrix. -/
def encodeState {n : Nat} (st : MergeState n) : List Nat :=
  (List.finRange n).map (fun v => (st.part v).val) ++
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => if st.resolved i j then 1 else 0

/-- A sequence: its length, then its states. -/
def encodeSequence {n : Nat} (seq : List (MergeState n)) : List Nat :=
  seq.length :: seq.flatMap encodeState

/-- The output: the first `output` memory words. -/
def outputWords (st : WordRAMState) : List Nat := (List.range st.output).map st.mem

/-- For each radius `r`, merge sequences of radius-`r` width bounded in `mw_{r'}(G)` can be
    computed in FPT time parameterised by `w ≥ mw_{r'}(G)`. -/
def Goal : Prop :=
  ∀ r : Nat, 1 ≤ r →
    ∃ (r' : Nat) (prog : WordRAMProg) (f g : Nat → Nat) (c : Nat),
      Nat.Partrec (fun k => Part.some (f k)) ∧
      ∀ (n : Nat) (G : Graph n) (mw : Nat), 1 ≤ n → Simple G → MergeWidthAtMost G r' mw →
        let x := encodeInput G mw
        let timeLimit := f mw * (x.length + 1) ^ c
        let wBits := stdWordBits (x.length + timeLimit)
        let st := runWordRAM wBits prog timeLimit x
        st.halted = true ∧
          ∃ seq : List (MergeState n), outputWords st = encodeSequence seq ∧
            IsMergeSequence G seq ∧ WidthAtMost r (g mw) seq

end Boundless.Problems.Curated.MergeWidthFptApproximation
