/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B141fm-CG478):
Is there a strongly subquadratic exact algorithm for the continuous Fréchet distance between two
polylines in the plane?

Source: Thijs van der Horst, Marc van Kreveld, Tim Ophelders, Bettina Speckmann,
"A Subquadratic n^ε-approximation for the Continuous Fréchet Distance" (arXiv:2208.12721, 2022).
The abstract states verbatim: "It is known how to compute the continuous Fréchet distance between
two polylines with m and n vertices in R^d in O(mn (log log n)^2) time; doing so in strongly
subquadratic time is a longstanding open problem."

Status. Genuinely open, but SETH-conditional: Bringmann (arXiv:1404.1448, 2014) proved that the
continuous Fréchet distance in the plane cannot be computed (even decided within a 1.001 factor)
in strongly subquadratic time unless the Strong Exponential Time Hypothesis fails. A positive
answer to the question below would therefore refute SETH. All 2024-2026 progress is
approximation-only (Cheng-Huang-Zhang, arXiv:2503.12746; Liu-Wang, arXiv:2607.06864; van der
Horst-Ophelders (3+ε), arXiv:2607.08893; van der Horst, ESA 2026); the best exact bound remains
Θ(n^2 / log^2 n) up to loglog factors (Chan-Hair, arXiv:2610.16360, 2026). arXiv and web searches
in December 2026 found no exact strongly subquadratic algorithm.

What `Goal` states: there is a fixed uniform deterministic Word-RAM program and fixed constants
`p, q, C` with `1 ≤ p < q` such that, on every pair of `n`-vertex planar polylines `P, Q`
(`n ≥ 2`) with non-negative integer coordinates and every rational threshold `τ = tnum/tden`,
the program -- run on the binary (word-array) encoding of the instance, with the word width large
enough to hold every input value -- halts within `T` steps and outputs the bit `1` exactly when
the continuous Fréchet distance of `P, Q` is at most `τ`, where `T^q ≤ C · n^(2q−2p)`, i.e.
`T = O(n^(2−2p/q)) = O(n^(2−ε))` with the fixed `ε = 2p/q > 0`. Such a program exists iff the
continuous Fréchet decision problem has a strongly subquadratic exact algorithm.

Formalisation choices and the repair of the supplied statement:
* The supplied statement used a structure `UniformFrechetDecider` with two independent free fields
  `decide` and `steps`: `steps` was an arbitrary `Nat`-valued function decoupled from `decide`, so
  the witness could pick the classically-existing correct decider and set `steps := 0`, making the
  Prop trivially satisfiable (no machine model at all). The repair replaces the free counter with a
  genuine uniform deterministic Word-RAM (inlined from the shared reserve machine model, as in
  `Boundless.Problems.Curated.MinCostKNodeConnectedSubgraphApprox`): `steps` is now the actual
  number of execution steps of one fixed program, and the decision is the program's actual output
  bit, so the time bound and the correctness guarantee refer to the same machine.
* The algorithm (`prog`) is fixed before the instance (outside the `∀`), binary-encoded input
  (`encodeFrechetInstance`), word width `wordBitsFor` is `Θ(log(n + max value))` so no input value
  wraps around modulo `2^w`.
* Strongly subquadratic time is expressed over the naturals without real exponents, following the
  repository's streaming/time entries: `T^q ≤ C · n^(2q−2p)` with `1 ≤ p < q` encodes
  `T ≤ C^(1/q) · n^(2−2p/q)` with a fixed polynomial saving `ε = 2p/q > 0`.
* Decision version (distance `≤ τ`), the form in which both the open question and Bringmann's
  conditional lower bound are posed; equivalent to the computation version up to standard
  reductions. The canonical hard instances have `m = n`, so the statement fixes two `n`-vertex
  curves in the plane (`d = 2`), the setting of Bringmann's hardness and of the general R^d
  question (which is at least as hard). Thresholds are rational (`tnum/tden`, `tden ≥ 1`); the
  real distance is compared against the real value `tnum/tden`.
* `continuousFrechetDist` is the honest infimum, over continuous non-decreasing surjective
  reparametrisations, of the supremum Euclidean distance between the two traversals; it is
  noncomputable and only used inside the correctness `↔`, never executed.
* Related site entries are different problems: CS-F-ALG-0048 (exact discrete Fréchet in constant
  MPC rounds), CS-F-CG-0070 (work-efficient parallel Fréchet approximation), CS-H-CV-0017 (polyline
  simplification under the local Fréchet distance), CS-E-IR-0025 / CS-E-IR-0030 (edit distance / LCS
  subquadratic approximation).
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.StronglySubquadraticContinuousFrechet

/-! ### Continuous Fréchet distance (as in the source). -/

/-- Euclidean distance between two points in `ℝ^d`. -/
noncomputable def euclidDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)

/-- Piecewise-linear polyline evaluation `γ(t)` for `t ∈ [0, n-1]` on `n` vertices (`n ≥ 2`). -/
noncomputable def evalPolyline {d n : ℕ} (hn : 2 ≤ n) (P : Fin n → (Fin d → ℝ)) (t : ℝ) :
    Fin d → ℝ :=
  let idx := min (n - 2) (Nat.floor (max 0 t))
  let frac := max 0 (min 1 (t - (idx : ℝ)))
  fun r => (1 - frac) * P ⟨idx, by omega⟩ r + frac * P ⟨idx + 1, by omega⟩ r

/-- Continuous Fréchet distance between two polylines `P` (`m` vertices) and `Q` (`n` vertices) in
`ℝ^d`: the infimum over continuous non-decreasing surjections `α : [0,1] → [0, m-1]` and
`β : [0,1] → [0, n-1]` of `sup_{s ∈ [0,1]} ‖P(α(s)) - Q(β(s))‖₂`. -/
noncomputable def continuousFrechetDist {d m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (P : Fin m → (Fin d → ℝ)) (Q : Fin n → (Fin d → ℝ)) : ℝ :=
  sInf {δ : ℝ | ∃ α β : ℝ → ℝ,
    ContinuousOn α (Set.Icc 0 1) ∧ ContinuousOn β (Set.Icc 0 1) ∧
    MonotoneOn α (Set.Icc 0 1) ∧ MonotoneOn β (Set.Icc 0 1) ∧
    α 0 = 0 ∧ α 1 = (m - 1 : ℝ) ∧ β 0 = 0 ∧ β 1 = (n - 1 : ℝ) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, euclidDist (evalPolyline hm P (α s)) (evalPolyline hn Q (β s)) ≤ δ}

/-! ### Deterministic Word-RAM (inlined from the shared reserve machine model). -/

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
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) :
    WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-! ### Encoding of a planar continuous-Fréchet decision instance. -/

/-- Word-array encoding of an instance `(n, P, Q, tnum, tden)`: the header `[n, tnum, tden]`
followed by the two planar coordinates of each vertex of `P`, then of `Q`. -/
def encodeFrechetInstance (n : Nat) (P Q : Fin n → Fin 2 → Nat) (tnum tden : Nat) : List Nat :=
  [n, tnum, tden] ++
    (List.finRange n).flatMap (fun i => [P i 0, P i 1]) ++
    (List.finRange n).flatMap (fun j => [Q j 0, Q j 1])

/-- Standard transdichotomous word size `w = Θ(log(input length + maximum input value))`, large
enough that every input word is represented without wraparound (`2^w` exceeds every value). -/
def wordBitsFor (input : List Nat) : Nat :=
  max 64 (2 * (Nat.log2 (1 + input.length + input.foldl max 0 + 1) + 1))

/-- **Goal** (van der Horst, van Kreveld, Ophelders, Speckmann, arXiv:2208.12721): the continuous
Fréchet decision problem admits a strongly subquadratic exact algorithm — there are a fixed
uniform deterministic `WordRAMProg` and fixed constants `p, q, C` with `1 ≤ p < q` such that, on
every pair of `n`-vertex planar polylines (`n ≥ 2`) with non-negative integer coordinates and
every rational threshold `tnum/tden` (`tden ≥ 1`), the program halts within `T` steps and outputs
`1` exactly when the continuous Fréchet distance is at most the threshold, with
`T^q ≤ C · n^(2q−2p)` (i.e. `T = O(n^(2−2p/q))`, a fixed polynomial saving `ε = 2p/q > 0`). -/
def Goal : Prop :=
  ∃ (prog : WordRAMProg) (p q C : Nat),
    1 ≤ p ∧ p < q ∧
    ∀ (n : Nat) (P Q : Fin n → Fin 2 → Nat) (tnum tden : Nat),
      (hn : 2 ≤ n) → 1 ≤ tden →
      let input := encodeFrechetInstance n P Q tnum tden
      let w := wordBitsFor input
      ∃ T : Nat,
        T ^ q ≤ C * n ^ (2 * q - 2 * p) ∧
        let st := runWordRAM w prog T input
        st.halted = true ∧
        (st.output = 1 ↔
          continuousFrechetDist hn hn
            (fun i r => (P i r : ℝ)) (fun j r => (Q j r : ℝ)) ≤ ((tnum : ℝ) / (tden : ℝ)))

end Boundless.Problems.Curated.StronglySubquadraticContinuousFrechet
