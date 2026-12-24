/-
Boundless Curated CS-E-DB-0136 (literature; Curated Formal Open Problems (Drive), B162db-DB778):
is hole detection in superlevel sets of a continuous polynomial density in the existential theory of
the reals (∃ℝ)?

Question: the Hole Detection problem takes an integer-coefficient polynomial `P : ℝ^d → ℝ` and a
rational threshold `τ` and asks whether the superlevel set `{z : P(z) ≥ τ}` contains a topological
hole, i.e. a non-contractible closed loop. Majumdar proves this problem is ∃ℝ-HARD. Is it also a
MEMBER of ∃ℝ — equivalently, is there a polynomial-time many-one reduction from Hole Detection to
the feasibility problem `FEAS_ℝ` for the existential theory of the reals?

Source: Angshul Majumdar, "How Hard Is Continuous Clustering? Lower Bounds from the Existential
Theory of the Reals", arXiv:2604.26972 (24 Apr 2026). The paper proves that "counting connected
pieces and detecting holes are at least as hard as the existential theory of the reals, but their
exact complexity remains open", and notes that "placing them inside that class would need a major
advance in real algebraic geometry". So ∃ℝ-membership of Hole Detection is open.

What `Goal` states: there is a fixed uniform word-RAM program `redProg` and constants `K ≥ 1`, `deg`
such that, on every instance `(d, τ = tauNum/tauDen, P)` with `d ≥ 2` and `tauDen ≥ 1`, the program
halts within `K·(len+1)^deg` steps (a polynomial-time reduction) and writes to memory the encoding
of an existential-theory-of-the-reals instance `E` (a finite list of integer polynomials) that is
SATISFIABLE iff the superlevel set `{P ≥ τ}` has a hole. Existence of such a polynomial-time
reduction is exactly ∃ℝ-membership (`∃ℝ` is the closure of `FEAS_ℝ` under polynomial-time many-one
reductions).

Formalisation choices / caveats:
* This re-formalises a defective supplied statement whose homotopy carried NO continuity condition,
  making every superlevel loop vacuously "contractible" and the whole reduction trivially true. The
  fix below requires a genuinely CONTINUOUS homotopy.
* `IsSuperlevelLoop P τ L pts`: a closed polygonal loop of `L ≥ 3` vertices all of whose straight
  edges stay inside `{P ≥ τ}`. `IsContractibleInSuperlevel`: the loop contracts to a point `base`
  through a homotopy `H : ℝ → Fin L → Fin d → ℝ` that (i) is CONTINUOUS in the homotopy parameter at
  every vertex coordinate (`∀ k i, Continuous fun s => H s k i`); edges are straight lines, so this
  makes the full homotopy `(s, t) ↦ (1−t)·H s k + t·H s (k+1)` jointly continuous; (ii) starts at the
  loop (`s = 0`), ends at the constant loop `base` (`s = 1`), and (iii) remains a superlevel loop for
  all `s ∈ [0, 1]`. Without clause (i) the homotopy could jump the loop to `base` instantly.
  `HasSuperlevelHole`: some superlevel loop is NOT contractible in the superlevel set.
* The reduction target `FEAS_ℝ` is modelled by `ETRSatisfiable E`: the conjunction of the polynomial
  equations of `E` has a common real root. The word-RAM is the same bounded-word model used across
  the reserve/curated reductions (`O(log n)`-bit words, no unit-cost unbounded arithmetic); the
  `K·(len+1)^deg` step bound makes this a POLYNOMIAL-TIME reduction, so `Goal` is not vacuously true:
  solving ∃ℝ-hard Hole Detection in polynomial time would collapse `∃ℝ` into `P`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Boundless.Problems.Curated.ContinuousClusterHoleDetectionInETR

/-! ### Bounded-word word-RAM (uniform program, `O(log n)`-bit words). -/

/-- Standard word width `w = max(64, 2·(⌊log₂(len + 1)⌋ + 1))`. -/
def stdWordWidth (len : Nat) : Nat :=
  max 64 (2 * (Nat.log2 (len + 1) + 1))

/-- Truncate to a `w`-bit unsigned machine word. -/
def maskWord (w x : Nat) : Nat := x % (2 ^ w)

/-- Word-RAM instruction set (no unit-cost unbounded multiplication). -/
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

/-- A uniform word-RAM program is a finite instruction list fixed before the instance. -/
abbrev WordRAMProg := List WordRAMInstr

/-- Execution state: program counter, registers, memory, halted flag, output word. -/
structure WordRAMState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Initialize with input words in `mem[0..n-1]` and length `n` in `regs[0]`. -/
def initWordRAM (w : Nat) (inputWords : List Nat) : WordRAMState :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w inputWords.length else 0
    mem := fun a => maskWord w (inputWords.getD a 0)
    halted := false
    output := 0 }

/-- Single deterministic execution step. -/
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

/-- Iterate `stepWordRAM` for `steps` steps. -/
def runWordRAMSteps (w : Nat) (prog : WordRAMProg) : Nat → WordRAMState → WordRAMState
  | 0, st => st
  | n + 1, st => runWordRAMSteps w prog n (stepWordRAM w prog st)

/-- Execute for `steps` steps from the initial state. -/
def runWordRAM (w : Nat) (prog : WordRAMProg) (steps : Nat) (inputWords : List Nat) : WordRAMState :=
  runWordRAMSteps w prog steps (initWordRAM w inputWords)

/-! ### Polynomials, superlevel loops and holes. -/

/-- A multivariate integer-coefficient monomial in `d` variables. -/
structure IntMonomial (d : Nat) where
  coeff : Int
  exps : Fin d → Nat

/-- A multivariate integer polynomial `P : ℝ^d → ℝ` as a list of monomials. -/
abbrev IntPoly (d : Nat) := List (IntMonomial d)

/-- Evaluate `P` at `x : Fin d → ℝ`. -/
def evalIntPoly {d : Nat} (P : IntPoly d) (x : Fin d → Real) : Real :=
  (P.map (fun m =>
    (m.coeff : Real) * Finset.univ.prod (fun i : Fin d => (x i) ^ (m.exps i)))).sum

/-- A closed polygonal loop of `L ≥ 3` vertices whose straight edges lie inside `{z | P(z) ≥ τ}`. -/
def IsSuperlevelLoop {d : Nat} (P : IntPoly d) (tau : Real)
    (L : Nat) (pts : Fin L → Fin d → Real) : Prop :=
  3 ≤ L ∧
  ∀ (k : Fin L) (t : Real), 0 ≤ t → t ≤ 1 →
    let nextIdx : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩
    evalIntPoly P (fun i => (1 - t) * pts k i + t * pts nextIdx i) ≥ tau

/--
A superlevel loop is contractible inside `{z | P(z) ≥ τ}` if a CONTINUOUS homotopy contracts it to a
single point `base` while staying inside the superlevel set. Continuity in the homotopy parameter is
required at every vertex coordinate; since edges are straight lines, the induced homotopy
`(s, t) ↦ (1 − t)·H s k + t·H s (k+1)` is then jointly continuous. (The previous formalisation
omitted this condition, making every loop vacuously contractible.)
-/
def IsContractibleInSuperlevel {d : Nat} (P : IntPoly d) (tau : Real)
    (L : Nat) (pts : Fin L → Fin d → Real) : Prop :=
  ∃ (base : Fin d → Real) (H : Real → Fin L → Fin d → Real),
    (∀ (k : Fin L) (i : Fin d), Continuous fun s : Real => H s k i) ∧
    (∀ k, H 0 k = pts k) ∧
    (∀ k, H 1 k = base) ∧
    (∀ s : Real, 0 ≤ s → s ≤ 1 → IsSuperlevelLoop P tau L (H s))

/-- The superlevel set `{z ∈ ℝ^d | P(z) ≥ τ}` has a topological hole: a non-contractible loop. -/
def HasSuperlevelHole {d : Nat} (P : IntPoly d) (tau : Real) : Prop :=
  ∃ (L : Nat) (pts : Fin L → Fin d → Real),
    IsSuperlevelLoop P tau L pts ∧ ¬ IsContractibleInSuperlevel P tau L pts

/-! ### The existential theory of the reals (`FEAS_ℝ`). -/

/-- A `FEAS_ℝ` instance: a finite list of integer polynomials in `numVars` variables. -/
structure ETRInstance where
  numVars : Nat
  polys : List (IntPoly numVars)

/-- The instance is satisfiable iff its polynomials have a common real root. -/
def ETRSatisfiable (E : ETRInstance) : Prop :=
  ∃ y : Fin E.numVars → Real, ∀ F ∈ E.polys, evalIntPoly F y = 0

/-- Prefix-free word encoding of a hole-detection instance `(d, P, τ = tauNum/tauDen)`. -/
def encodeHoleInstance {d : Nat} (P : IntPoly d) (tauNum : Int) (tauDen : Nat) : List Nat :=
  let encInt (z : Int) : Nat := if z ≥ 0 then 2 * z.toNat else 2 * (-z).toNat + 1
  [d, tauDen, encInt tauNum, P.length] ++
  P.flatMap (fun m => encInt m.coeff :: (List.finRange d).map (fun i => m.exps i))

/-- Prefix-free word encoding of an `ETRInstance`. -/
def encodeETRInstance (E : ETRInstance) : List Nat :=
  let encInt (z : Int) : Nat := if z ≥ 0 then 2 * z.toNat else 2 * (-z).toNat + 1
  [E.numVars, E.polys.length] ++
  E.polys.flatMap (fun P =>
    P.length :: P.flatMap (fun m => encInt m.coeff :: (List.finRange E.numVars).map (fun i => m.exps i)))

/--
**CS-E-DB-0136 (arXiv:2604.26972, Majumdar).**
Is Hole Detection in `∃ℝ`? Equivalently: is there a fixed uniform word-RAM program and constants
`K ≥ 1`, `deg` computing, in `K·(len+1)^deg` steps on every instance `(d ≥ 2, τ = tauNum/tauDen, P)`,
the encoding of a `FEAS_ℝ` instance `E` that is satisfiable iff `{P ≥ τ}` has a hole?
-/
def Goal : Prop :=
  ∃ (redProg : WordRAMProg) (K deg : Nat), 1 ≤ K ∧
    ∀ (d tauDen : Nat) (tauNum : Int) (P : IntPoly d),
      2 ≤ d → 1 ≤ tauDen →
      let inp := encodeHoleInstance P tauNum tauDen
      let w := stdWordWidth inp.length
      ∃ steps : Nat,
        steps ≤ K * ((inp.length + 1) ^ deg) ∧
        let st := runWordRAM w redProg steps inp
        st.halted = true ∧
        ∃ E : ETRInstance,
          encodeETRInstance E = (List.range (st.regs 0)).map (fun i => st.mem i) ∧
          (HasSuperlevelHole P ((tauNum : Real) / (tauDen : Real)) ↔ ETRSatisfiable E)

end Boundless.Problems.Curated.ContinuousClusterHoleDetectionInETR
