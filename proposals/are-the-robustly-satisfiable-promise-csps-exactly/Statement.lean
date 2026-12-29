/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ccf-SE814):
Are the Promise CSP templates admitting a polynomial-time robust satisfaction algorithm exactly
those for which feasibility of the canonical SDP relaxation implies exact satisfiability (assuming
P ≠ NP)?

Source: Joshua Brakensiek, Venkatesan Guruswami and Sai Sandeep, "SDPs and Robust Satisfiability of
Promise CSP" (arXiv:2211.08373, v1 Nov 2022, v5 Sep 2025; STOC 2023 / Discrete Analysis 2025),
Conjecture 1.5. A robust satisfaction algorithm for a PCSP template `(A, B)` outputs, on every
`(1 - eps)`-A-satisfiable instance, a `(1 - delta(eps))`-B-satisfying assignment in polynomial time,
with `delta(eps) -> 0` as `eps -> 0`. For ordinary CSPs the templates with such algorithms are
exactly the bounded-width ones, via rounding the canonical (basic) SDP relaxation. The paper poses
the promise analogue as Conjecture 1.5 (with hardness unless P = NP), stated verbatim: "We
conjecture that PCSPs with robust satisfaction algorithms are precisely those for which the
feasibility of the canonical SDP implies (exact) satisfiability." The SODA 2026 follow-up by
Brakensiek, Ciardo, Guruswami, Potechin and Živný (full version arXiv:2602.10368, Feb 2026) gives
further algorithms and UGC-conditional hardness; a Dec 16, 2026 unrefereed AI-generated preprint
(hexagon:2612.02839v1) claims a conditional counterexample pending independent verification.

What `Goal` states: assuming `PNeNP` (`P ≠ NP` in the Word-RAM model), for every finite-domain
single-predicate-pair PCSP template `T = (A, B)`, `T` has a (uniform, polynomial-time, total)
Word-RAM robust satisfaction algorithm iff `T` has the property that feasibility of the real
canonical SDP relaxation implies exact B-satisfiability (`SDPImpliesExactSat`).

Modelling choices:
* `PNeNP`: explicit `P ≠ NP` hypothesis in the same Word-RAM model (`WordRAMInP`, `WordRAMInNP`),
  matching BGS Conjecture 1.5 ("unless P = NP") so `Goal` does not unconditionally imply `P ≠ NP`.
* Canonical SDP feasibility (`CanonicalSDPFeasible`): formulated over the reals `ℝ` (rather than
  `Rat`, since rational spectrahedra can have only irrational feasible points) — a real symmetric
  positive-semidefinite Gram matrix `G` on `Fin n × Fin d` with per-variable probability-vector
  blocks (`unit_sum`, `orthog`), together with real per-constraint local distributions supported on
  A-satisfying tuples whose pairwise marginals match `G` (`dist_consistent`).
* Template scope caveat: `PCSPTemplate` restricts to a single `k`-ary predicate pair over a common
  finite domain (`predA ⊆ predB ⊆ (Fin k → Fin d)`) rather than general multi-relation two-domain
  PCSP templates.
* `HasRobustSatAlg T`: a single uniform Word-RAM program `prog` with faithful word width
  `wordBitsFor inst = max 64 (2 * (log2(maxEntry + length + 1) + 1))` (so no input word, including
  `n`, is truncated by `maskWord`), halting on every variable query in time polynomial in the
  number of input words.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.RobustPCSPCanonicalSDP

/-! ### Deterministic Word-RAM (copied from the shared reserve machine model). -/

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

/-- Execution state of a `w`-bit Word-RAM. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate a natural number to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Initialise a `w`-bit Word-RAM with input words in `mem[0..n-1]` and length `n` in `regs[0]`. -/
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

/-- Execute a `w`-bit Word-RAM for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-- Largest word of a word-array (0 for the empty list). -/
def inputMax (l : List Nat) : Nat := l.foldr Nat.max 0

/-- Faithful Word-RAM word width for a word-array `inp`: `Theta(log(maxEntry + length))`, at least 64. -/
def wordBitsForList (inp : List Nat) : Nat :=
  max 64 (2 * (Nat.log2 (inputMax inp + inp.length + 1) + 1))

/-- Pairing of instance `x` and certificate `w` for the NP verifier. -/
def encodePair (x w : List Nat) : List Nat := [x.length, w.length] ++ x ++ w

/-- Standard length-only logarithmic word-width schedule for binary languages in `P` and `NP`:
`Theta(log (word count))`, at least 64. Prevents unbounded witness magnitudes from inflating the
word width in `WordRAMInNP`. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-- Predicate that every word in a list is a bit (`0` or `1`). -/
def IsBinaryList (l : List Nat) : Prop := ∀ b ∈ l, b ≤ 1

/-- `L` is in `P` (Word-RAM deterministic polynomial time with length-only word width on binary inputs). -/
def WordRAMInP (L : List Nat → Prop) : Prop :=
  ∃ (prog : WordRAMProg) (c d : Nat), c ≥ 1 ∧ d ≥ 1 ∧
    ∀ x : List Nat, IsBinaryList x →
      let st := runWordRAM (stdWordWidth x.length) prog (c * (x.length + 1) ^ d) x
      st.halted = true ∧ (L x ↔ st.output = 1)

/-- `L` is in `NP` (Word-RAM polynomial-time verifier with length-only word width and binary witnesses). -/
def WordRAMInNP (L : List Nat → Prop) : Prop :=
  ∃ (ver : WordRAMProg) (c d cw dw : Nat), c ≥ 1 ∧ d ≥ 1 ∧ cw ≥ 1 ∧ dw ≥ 1 ∧
    (∀ inp : List Nat,
      (runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp).halted = true) ∧
    (∀ x : List Nat, IsBinaryList x →
      L x ↔ ∃ w : List Nat, IsBinaryList w ∧ w.length ≤ cw * (x.length + 1) ^ dw ∧
        let inp := encodePair x w
        let st := runWordRAM (stdWordWidth inp.length) ver (c * (inp.length + 1) ^ d) inp
        st.halted = true ∧ st.output = 1)

/-- Complexity-theoretic hypothesis `P ≠ NP` for binary languages in the Word-RAM model. -/
def PNeNP : Prop :=
  ¬ (∀ L : List Nat → Prop, (∀ x, L x → IsBinaryList x) → WordRAMInNP L → WordRAMInP L)

/-! ### Promise CSP templates, instances and the canonical real SDP. -/

/-- A finite-domain single-predicate-pair Promise CSP template `(A, B)` of arity `k ≥ 2` over a
common domain `Fin d`: `A ⊆ B ⊆ (Fin k → Fin d)` (strict predicate `A`, relaxed predicate `B`). -/
structure PCSPTemplate (d k : Nat) where
  d_ge_2 : d ≥ 2
  k_ge_2 : k ≥ 2
  predA : (Fin k → Fin d) → Bool
  predB : (Fin k → Fin d) → Bool
  A_sub_B : ∀ t, predA t = true → predB t = true

/-- A PCSP instance on `n` variables is a nonempty list of `k`-ary constraint scopes. -/
structure PCSPInstance (n k : Nat) where
  n_pos : n ≥ 1
  constraints : List (Fin k → Fin n)
  nonempty : constraints.length ≥ 1

/-- Number of constraints satisfied under predicate `P` by assignment `f : Fin n → Fin d`. -/
def numSatisfied {n d k : Nat} (P : (Fin k → Fin d) → Bool) (inst : PCSPInstance n k)
    (f : Fin n → Fin d) : Nat :=
  (inst.constraints.filter (fun scope => P (fun i => f (scope i)))).length

/-- Exact canonical SDP relaxation feasibility over `ℝ` for a PCSP instance `(A, B)`:
real Gram inner products `G` with per-variable probability-vector blocks, positive
semidefiniteness, and per-constraint real local distributions over A-satisfying tuples matching the
pairwise marginals of `G`. -/
structure CanonicalSDPFeasible {n d k : Nat} (T : PCSPTemplate d k) (inst : PCSPInstance n k) where
  gram : (Fin n × Fin d) → (Fin n × Fin d) → ℝ
  symm : ∀ p q, gram p q = gram q p
  psd : ∀ v : (Fin n × Fin d) → ℝ,
    (List.finRange n).foldl (fun acc x =>
      (List.finRange d).foldl (fun acc2 a =>
        (List.finRange n).foldl (fun acc3 y =>
          (List.finRange d).foldl (fun acc4 b =>
            acc4 + v (x, a) * v (y, b) * gram (x, a) (y, b)) acc3) acc2) acc) 0 ≥ 0
  unit_sum : ∀ x : Fin n,
    (List.finRange d).foldl (fun acc a => acc + gram (x, a) (x, a)) 0 = 1
  orthog : ∀ (x : Fin n) (a b : Fin d), a ≠ b → gram (x, a) (x, b) = 0
  local_dist : (c : Fin inst.constraints.length) → (Fin k → Fin d) → ℝ
  dist_nonneg : ∀ c t, 0 ≤ local_dist c t
  dist_support_A : ∀ c t, T.predA t = false → local_dist c t = 0
  dist_consistent : ∀ (c : Fin inst.constraints.length) (i j : Fin k) (a b : Fin d),
    let scope := inst.constraints.get c
    gram (scope i, a) (scope j, b) =
      (List.range (d ^ k)).foldl (fun acc idx =>
        let t : Fin k → Fin d := fun r => ⟨(idx / (d ^ r.val)) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) T.d_ge_2)⟩
        if t i = a ∧ t j = b then acc + local_dist c t else acc) 0

/-- Property: canonical real SDP feasibility implies exact `B`-satisfiability. -/
def SDPImpliesExactSat {d k : Nat} (T : PCSPTemplate d k) : Prop :=
  ∀ (n : Nat) (inst : PCSPInstance n k),
    Nonempty (CanonicalSDPFeasible T inst) →
    ∃ f : Fin n → Fin d, numSatisfied T.predB inst f = inst.constraints.length

/-! ### The robust satisfaction algorithm (word width repaired). -/

/-- Word-array encoding of a PCSP instance: `n`, `k`, the constraint count, then the scope indices. -/
def encodePCSPInst {n k : Nat} (inst : PCSPInstance n k) : List Nat :=
  n :: k :: inst.constraints.length ::
    inst.constraints.flatMap (fun sc => (List.finRange k).map (fun i => (sc i).val))

/-- Word-RAM word width for a PCSP instance: `Theta(log(maxEntry + length))`, at least 64. -/
def wordBitsFor {n k : Nat} (inst : PCSPInstance n k) : Nat :=
  wordBitsForList (encodePCSPInst inst)

/-- `T` admits a polynomial-time Word-RAM robust satisfaction algorithm: one uniform program `prog`
such that for every tolerance `delta = 1/dDenom` there is `eps = 1/eDenom` with, on every
`(1 - eps)`-A-satisfiable instance, the program halting on every variable query and the decoded
assignment being `(1 - delta)`-B-satisfying, in time polynomial in the number of input words. -/
def HasRobustSatAlg {d k : Nat} (T : PCSPTemplate d k) : Prop :=
  ∃ (prog : WordRAMProg) (c deg : Nat), c ≥ 1 ∧ deg ≥ 1 ∧
    ∀ dDenom : Nat, dDenom ≥ 2 →
      ∃ eDenom : Nat, eDenom ≥ 2 ∧
        ∀ (n : Nat) (inst : PCSPInstance n k),
          (∃ fA : Fin n → Fin d,
            numSatisfied T.predA inst fA * eDenom ≥ inst.constraints.length * (eDenom - 1)) →
          let inp := encodePCSPInst inst
          let w := wordBitsFor inst
          let steps := c * (inp.length + 1) ^ deg
          (∀ v : Fin n,
            (runWordRAM w prog steps (v.val :: inp)).halted = true) ∧
          let fOut : Fin n → Fin d := fun v =>
            let out := (runWordRAM w prog steps (v.val :: inp)).output
            ⟨out % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) T.d_ge_2)⟩
          numSatisfied T.predB inst fOut * dDenom ≥ inst.constraints.length * (dDenom - 1)

/-- **Goal** (Brakensiek, Guruswami & Sandeep, arXiv:2211.08373, Conjecture 1.5): assuming `P ≠ NP`,
the single-predicate-pair PCSP templates with a polynomial-time robust satisfaction algorithm are
exactly those for which feasibility of the canonical real SDP implies exact B-satisfiability. -/
def Goal : Prop :=
  PNeNP →
  ∀ (d k : Nat) (T : PCSPTemplate d k),
    HasRobustSatAlg T ↔ SDPImpliesExactSat T

end Boundless.Problems.Curated.RobustPCSPCanonicalSDP
