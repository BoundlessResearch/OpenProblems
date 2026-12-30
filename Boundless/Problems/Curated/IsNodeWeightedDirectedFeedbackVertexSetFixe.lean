/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B160db-TC898): is
node-weighted Directed Feedback Vertex Set fixed-parameter tractable, parameterized by k, on
T_{2k+1}-free tournaments?

Source: Mahdi Ghorbani and Matthias Mnich, "A Deterministic 9/4-Approximation for Node-Weighted
Directed Feedback Vertex Set on Quasi-Transitive Digraphs" (arXiv:2609.16723v1), Section 6 ("Open
question", verbatim): "This naturally leads to the question whether the problem is fixed-parameter
tractable parameterized by k on T_{2k+1}-free tournaments, and can thus be solved in time
f(k) * n^{O(1)} for some computable function f." The paper gives an XP algorithm running in
n^{O(2^k)} for every fixed k; whether this can be improved to FPT time f(k) * n^{O(1)} is open (the
companion arXiv:2609.15220 is only a deterministic (2+eps)-approximation, not an FPT algorithm; a
December 2026 web search found no FPT resolution).

Here, following the paper, T_{2k+1} denotes the *family* of all tournaments on 2k+1 nodes whose
minimum directed feedback vertex set has size at least k, and a tournament is "T_{2k+1}-free" when
it contains no sub-tournament (on any 2k+1 vertices) belonging to that family.

What `Goal` states: there is one fixed uniform Word-RAM program `prog`, a computable function
`f : Nat -> Nat` and a constant `c` such that on every node-weighted T_{2k+1}-free tournament the
program decides, within `f(k) * (n + log2(W+1) + 1)^c` steps, whether there is a feedback vertex
set of total weight at most the target (`W` is the largest weight or target value).

Modelling choices and the repair of the supplied statement:
* A tournament is a loopless, fully-oriented digraph (`arc u v` xor `arc v u` for `u != v`). A
  tournament is acyclic iff it has no directed triangle, so a vertex set `S` is a DFVS exactly when
  no directed triangle avoids `S` (`IsTournamentDFVS`); the minimum DFVS of a 2k+1-vertex
  sub-tournament has size at least k iff every DFVS of it has at least k vertices (`MinDFVSAtLeast`).
  The supplied statement instead forbade one single circulant tournament, which is NOT the family
  the source defines; `IsT2k1Free` is corrected to forbid every member of the family.
* Computation is on a deterministic Word-RAM with `wBits`-bit words, the machine model copied from
  the shared reserve model (as in CS-F-ALG / Weighted-Chordal-Vertex-Deletion). The supplied
  statement masked words at a width tied to the input *length*, so two instances with different
  weight budgets but equal length collided and no program could decide both — the statement was
  false. The repair sets the word width `wordBitsFor` from the input *magnitudes*
  (`n, n^2, target` and the maximum weight), so distinct weights and budgets never collide; this is
  the faithful cost-based pattern of Weighted-Chordal-Vertex-Deletion. The instance size in the
  time bound is `n + log2(W+1)`, i.e. vertices plus the bit-length of the weights.
* "Computable f" is witnessed by a fixed uniform Word-RAM program `fWitness` that, for every k and
  for some word width large enough to hold the value, halts and outputs `f k`; the width is chosen
  per input so `f k` is never masked (the supplied statement again used a length-tied width, which
  would have bounded `f`). `c` is quantified before the instance.
* The guard `1 <= k` excludes the degenerate `k = 0` case (every tournament trivially contains the
  single-vertex family T_1).
* Cross-references: the on-site DFVS entries CS-F-ALG-0086/0097/0106/0125 and the FVS-in-tournaments
  FPT-by-solution-size results (Kumar-Lokshtanov) are different problems (different parameter and
  weighting); no site entry cites arXiv:2609.16723.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.WeightedDfvsTournamentFpt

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

/-! ### Tournaments and node-weighted directed feedback vertex sets. -/

/-- A finite tournament on `Fin n` (`n >= 1`). -/
structure Tournament (n : Nat) where
  hN : 1 ≤ n
  arc : Fin n → Fin n → Bool
  hNoLoop : ∀ u, arc u u = false
  hOrient : ∀ u v, u ≠ v → (arc u v = true ↔ arc v u = false)

/-- `R` is a directed feedback vertex set of a tournament given by `arc` on `Fin m`: deleting `R`
leaves no directed triangle (a tournament is acyclic iff it has no directed triangle). -/
def IsDFVSArc {m : Nat} (arc : Fin m → Fin m → Bool) (R : Finset (Fin m)) : Prop :=
  ∀ u v w : Fin m,
    u ∉ R → v ∉ R → w ∉ R →
    ¬ (arc u v = true ∧ arc v w = true ∧ arc w u = true)

/-- The minimum DFVS of the sub-tournament `arc` has size at least `k`: every DFVS has `>= k`
vertices. -/
def MinDFVSAtLeast {m : Nat} (arc : Fin m → Fin m → Bool) (k : Nat) : Prop :=
  ∀ R : Finset (Fin m), IsDFVSArc arc R → k ≤ R.card

/-- `T` is `T_{2k+1}`-free: it contains no sub-tournament on `2k+1` vertices whose minimum directed
feedback vertex set has size at least `k` (the family the source denotes `T_{2k+1}`). -/
def IsT2k1Free {n : Nat} (T : Tournament n) (k : Nat) : Prop :=
  ¬ ∃ phi : Fin (2 * k + 1) → Fin n,
      Function.Injective phi ∧
      MinDFVSAtLeast (fun i j => T.arc (phi i) (phi j)) k

/-- A vertex set `S` is a directed feedback vertex set of `T`. -/
def IsTournamentDFVS {n : Nat} (T : Tournament n) (S : Finset (Fin n)) : Prop :=
  IsDFVSArc T.arc S

/-- Total node weight of `S` under weights `wt`. -/
def dfvsWeight {n : Nat} (wt : Fin n → Nat) (S : Finset (Fin n)) : Nat :=
  S.sum wt

/-- Maximum node weight (`0` if `n = 0`). -/
def maxWeight (n : Nat) (wt : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc v => max acc (wt v)) 0

/-- Prefix-free word-array encoding of a node-weighted tournament `(n, k, target, wt, T)`. -/
def encodeWeightedTournament {n : Nat} (T : Tournament n) (k target : Nat)
    (wt : Fin n → Nat) : List Nat :=
  [n, k, target] ++
  (List.finRange n).map wt ++
  (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => if T.arc u v then 1 else 0))

/-- Word width `w = Theta(log(n + W))`, from the input *magnitudes* (`n`, `n^2`, `target` and the
maximum weight), large enough that distinct weights and budgets never collide after masking. -/
def wordBitsFor (n target : Nat) (wt : Fin n → Nat) : Nat :=
  max 64 (2 * (Nat.log2 (1 + n + n * n + target + maxWeight n wt + 1) + 1))

/--
**Goal** (Ghorbani & Mnich, arXiv:2609.16723, Section 6): node-weighted Directed Feedback Vertex
Set is fixed-parameter tractable on `T_{2k+1}`-free tournaments — there is a fixed uniform
`WordRAMProg` `prog`, a computable function `f : Nat -> Nat` (witnessed by `fWitness`) and a
constant `c` such that on every node-weighted `T_{2k+1}`-free tournament the program halts within
`f(k) * (n + log2(W+1) + 1)^c` steps and correctly decides whether a feedback vertex set of total
weight `<= target` exists. -/
def Goal : Prop :=
  ∃ (prog fWitness : WordRAMProg) (f : Nat → Nat) (c : Nat),
    (∀ k : Nat, ∃ (wf steps : Nat),
      let st := runWordRAM wf fWitness steps [k]
      st.halted = true ∧ st.output = f k) ∧
    ∀ (n k target : Nat) (T : Tournament n) (wt : Fin n → Nat),
      1 ≤ k →
      IsT2k1Free T k →
      let input := encodeWeightedTournament T k target wt
      let W := max target (maxWeight n wt)
      let wBits := wordBitsFor n target wt
      let st := runWordRAM wBits prog (f k * ((n + Nat.log2 (W + 1) + 1) ^ c)) input
      st.halted = true ∧
      (st.output = 1 ↔ ∃ S : Finset (Fin n), IsTournamentDFVS T S ∧ dfvsWeight wt S ≤ target)

end Boundless.Problems.Curated.WeightedDfvsTournamentFpt
