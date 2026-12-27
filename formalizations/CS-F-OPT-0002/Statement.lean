import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# CS-F-OPT-0002: Is there a pivot rule for which the simplex method runs in polynomial time?

Primary sources:
- Alexander E. Black,
  *Exponential Lower Bounds for Many Pivot Rules for the Simplex Method*,
  arXiv:2403.04886 (2024).
- Yann Disser, Georg Loho, Nils Maat, and Max Mosis,
  *Lower bounds for ranking-based pivot rules*,
  arXiv:2512.16684 (2025).

Problem statement:
For linear programs `max { c^T x | A x ≤ b }` in `d` variables with `n` constraints, a pivot
rule chooses, at each non-optimal vertex of the feasible polyhedron, an improving neighboring
vertex (edge step). Is there a deterministic pivot rule, computable in polynomial time per
step, for which the simplex method always reaches an optimal vertex in a number of pivots
bounded by a polynomial in `n` and `d`?
-/

namespace Boundless.Curated.CS_F_OPT_0002

/-- Tape head movement direction for a single-tape deterministic Turing machine. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A single-tape deterministic Turing machine over tape alphabet `Option Bool`
(`none` = blank, `some false` = `'0'`, `some true` = `'1'`). -/
structure DetTM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Fin numStates × Option Bool × Dir

/-- Machine configuration: control state, two-way infinite tape, and head position. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tape : Int → Option Bool
  head : Int

/-- Initial tape placing `input` at cells `0, 1, ..., input.length - 1` and blank elsewhere. -/
def initTape (input : List Bool) : Int → Option Bool :=
  fun pos =>
    if h : 0 ≤ pos ∧ pos.toNat < input.length then
      some (input.get ⟨pos.toNat, h.2⟩)
    else
      none

/-- Single transition step; halting states (`state = M.accept`) remain fixed. -/
def stepConfig (M : DetTM) (cfg : Config M) : Config M :=
  if cfg.state = M.accept then
    cfg
  else
    let sym := cfg.tape cfg.head
    let (nextState, writeSym, dir) := M.step cfg.state sym
    let nextTape : Int → Option Bool := fun pos =>
      if pos = cfg.head then writeSym else cfg.tape pos
    let nextHead : Int :=
      match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    { state := nextState, tape := nextTape, head := nextHead }

/-- Run `M` on `input` for `steps` transitions. -/
def runSteps (M : DetTM) (input : List Bool) : Nat → Config M
  | 0 => { state := M.start, tape := initTape input, head := 0 }
  | t + 1 => stepConfig M (runSteps M input t)

/-- Read contiguous non-blank output bits starting from tape cell `0`, up to `bound` cells. -/
def readTapeOutputAux (tape : Int → Option Bool) (pos : Nat) : Nat → List Bool
  | 0 => []
  | fuel + 1 =>
    match tape (Int.ofNat pos) with
    | none => []
    | some b => b :: readTapeOutputAux tape (pos + 1) fuel

def readTapeOutput (tape : Int → Option Bool) (bound : Nat) : List Bool :=
  readTapeOutputAux tape 0 bound

/-- Binary representation of a natural number (least-significant bit first; `0 ↦ []`). -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
    let m := n + 1
    (m % 2 == 1) :: natToBits (m / 2)
termination_by n => n

/-- Prefix-free binary encoding of a natural number with length `2 * bitLen(n) + 1`. -/
def encodeSelfDelimNat (n : Nat) : List Bool :=
  (natToBits n).flatMap (fun b => [true, b]) ++ [false]

/-- Canonical binary encoding of a reduced rational number `q : ℚ`. -/
def encodeRat (q : ℚ) : List Bool :=
  (decide (q.num < 0)) :: (encodeSelfDelimNat q.num.natAbs ++ encodeSelfDelimNat q.den)

/-- Canonical binary encoding of a rational vector in `ℚ^d`. -/
def encodeVec {d : Nat} (v : Fin d → ℚ) : List Bool :=
  (List.ofFn v).flatMap encodeRat

/-- A rational linear program `max { c^T x | A x ≤ b }` in `d` variables and `n` constraints. -/
structure LP (d n : Nat) where
  A : Fin n → Fin d → ℚ
  b : Fin n → ℚ
  c : Fin d → ℚ

/-- Canonical binary encoding of an LP instance together with a current vertex `v`. -/
def encodeLPState {d n : Nat} (lp : LP d n) (v : Fin d → ℚ) : List Bool :=
  encodeSelfDelimNat d ++
  encodeSelfDelimNat n ++
  ((List.ofFn lp.A).flatMap encodeVec) ++
  encodeVec lp.b ++
  encodeVec lp.c ++
  encodeVec v

/-- Standard inner product on `ℚ^d`. -/
def dot {d : Nat} (u v : Fin d → ℚ) : ℚ :=
  Finset.univ.sum (fun j : Fin d => u j * v j)

/-- Feasibility: `A x ≤ b`. -/
def isFeasible {d n : Nat} (lp : LP d n) (x : Fin d → ℚ) : Prop :=
  ∀ i : Fin n, dot (lp.A i) x ≤ lp.b i

/-- Active (tight) constraint at `x`: `(A x)_i = b_i`. -/
def isActive {d n : Nat} (lp : LP d n) (x : Fin d → ℚ) (i : Fin n) : Prop :=
  dot (lp.A i) x = lp.b i

/-- A feasible point `v` is a vertex (extreme point) of `{ x | A x ≤ b }` iff its active
constraints have trivial kernel (full column rank `d`). -/
def isVertex {d n : Nat} (lp : LP d n) (v : Fin d → ℚ) : Prop :=
  isFeasible lp v ∧
    ∀ y : Fin d → ℚ, (∀ i : Fin n, isActive lp v i → dot (lp.A i) y = 0) → y = 0

/-- Two distinct vertices `u ≠ v` are neighbors (joined by a 1-dimensional edge of the
feasible polyhedron) iff the kernel of their jointly active constraints is spanned by `v - u`. -/
def isNeighborVertex {d n : Nat} (lp : LP d n) (u v : Fin d → ℚ) : Prop :=
  isVertex lp u ∧
  isVertex lp v ∧
  u ≠ v ∧
  ∀ y : Fin d → ℚ,
    (∀ i : Fin n, isActive lp u i → isActive lp v i → dot (lp.A i) y = 0) →
    ∃ t : ℚ, ∀ j : Fin d, y j = t * (v j - u j)

/-- A vertex `v` is optimal for `lp` if it maximizes `c^T x` over all feasible points. -/
def isOptimalVertex {d n : Nat} (lp : LP d n) (v : Fin d → ℚ) : Prop :=
  isVertex lp v ∧ ∀ x : Fin d → ℚ, isFeasible lp x → dot lp.c x ≤ dot lp.c v

/-- Existence of an optimal vertex (rules out infeasible and unbounded linear programs). -/
def hasOptimalVertex {d n : Nat} (lp : LP d n) : Prop :=
  ∃ v : Fin d → ℚ, isOptimalVertex lp v

/-- Iterated application of a pivot rule starting from an initial vertex `v0`. -/
def simplexIter (pivot : {d n : Nat} → LP d n → (Fin d → ℚ) → (Fin d → ℚ))
    {d n : Nat} (lp : LP d n) (v0 : Fin d → ℚ) : Nat → (Fin d → ℚ)
  | 0 => v0
  | k + 1 => pivot lp (simplexIter pivot lp v0 k)

/-- **CS-F-OPT-0002**: There exists a deterministic pivot rule, computable in polynomial time
per step, that at every non-optimal vertex of a bounded rational LP selects a strictly
improving neighboring vertex and reaches an optimal vertex from any starting vertex in at most
`poly(n, d)` pivots. -/
def OpenProblem : Prop :=
  ∃ (pivot : {d n : Nat} → LP d n → (Fin d → ℚ) → (Fin d → ℚ))
    (M : DetTM) (cTime kTime cPiv kPiv : Nat),
    (∀ (d n : Nat) (lp : LP d n) (v : Fin d → ℚ),
      1 ≤ d → hasOptimalVertex lp → isVertex lp v → ¬ isOptimalVertex lp v →
        isNeighborVertex lp v (pivot lp v) ∧
        dot lp.c v < dot lp.c (pivot lp v) ∧
        let inp := encodeLPState lp v
        let T := cTime * (inp.length + 1) ^ kTime
        let cfg := runSteps M inp T
        cfg.state = M.accept ∧ readTapeOutput cfg.tape T = encodeVec (pivot lp v)) ∧
    (∀ (d n : Nat) (lp : LP d n) (v0 : Fin d → ℚ),
      1 ≤ d → hasOptimalVertex lp → isVertex lp v0 →
        ∃ t : Nat, t ≤ cPiv * (n + d + 1) ^ kPiv ∧
          isOptimalVertex lp (simplexIter pivot lp v0 t))

end Boundless.Curated.CS_F_OPT_0002
