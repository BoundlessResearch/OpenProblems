import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Rat.Defs

/-!
# CS-F-ALGC-0001: Superquadratic lower bounds for algebraic branching programs

Primary sources:
- Prerona Chatterjee, Mrinal Kumar, Adrian She, and Ben Lee Volk,
  *A Quadratic Lower Bound for Algebraic Branching Programs and Formulas*,
  arXiv:1911.11793 (2019; CCC 2020).
- Christian Engels,
  *Lower Bounds of Algebraic Branching Programs and Layerization*,
  arXiv:2007.06819 (2020).
- Pranjal Kush,
  *An Unconditional Barrier for Proving Multilinear Algebraic Branching Program Lower Bounds*,
  arXiv:2604.00746 (2026).

Problem statement:
Is there an explicit family of polynomials `f_n` in `n` variables over `ℚ` of degree
at most `n` (with coefficients computable in deterministic polynomial time) such that every
unlayered algebraic branching program computing `f_n` has `ω(n^2)` vertices?
(Bounding degree by `n` matches the degree-`n` formulation in arXiv:1911.11793 and rules out
the trivial `x_0^{n^3}` degree-counting lower bound.)
-/

namespace Boundless.Curated.CS_F_ALGC_0001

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

/-- Canonical binary encoding of a monomial query `(n, e)` for an `n`-variate polynomial. -/
def encodeMonomialQuery (n : Nat) (e : Fin n → Nat) : List Bool :=
  encodeSelfDelimNat n ++ (List.ofFn e).flatMap encodeSelfDelimNat

/-- A polynomial family `f` in `n` variables over `ℚ` is polynomial-time explicit if it has
degree `poly(n)` and a deterministic polynomial-time Turing machine computes the exact
rational coefficient of every monomial of degree up to that bound. -/
def IsPolyTimeExplicit (f : (n : Nat) → MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ (M : DetTM) (cTime kTime : Nat),
    (∀ n : Nat, (f n).totalDegree ≤ n) ∧
    (∀ (n : Nat) (e : Fin n →₀ Nat),
      (e.sum fun _ d => d) ≤ n →
        let T := cTime * (n + 1) ^ kTime
        let cfg := runSteps M (encodeMonomialQuery n (fun i => e i)) T
        cfg.state = M.accept ∧
        readTapeOutput cfg.tape T = encodeRat ((f n).coeff e))

/-- An affine linear form `c_0 + c_1 x_1 + ... + c_n x_n` in `n` variables over `ℚ`. -/
structure AffineForm (n : Nat) where
  const : ℚ
  coeff : Fin n → ℚ

/-- The multivariate polynomial represented by an affine linear form. -/
noncomputable def AffineForm.toPoly {n : Nat} (a : AffineForm n) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.C a.const +
    Finset.univ.sum (fun i : Fin n => MvPolynomial.C (a.coeff i) * MvPolynomial.X i)

/-- An unlayered algebraic branching program (ABP) in `n` variables over `ℚ`.
Vertices are indexed in topological order `Fin size`, so directed edges go strictly from
`u` to `v` with `u.val < v.val` (non-edges carry the zero affine form). -/
structure ABP (n : Nat) where
  size : Nat
  source : Fin size
  sink : Fin size
  edgeLabel : Fin size → Fin size → AffineForm n

/-- Polynomial computed at vertex `v` of an ABP `P`: the sum over all directed paths from
`P.source` to `v` of the product of affine-linear edge labels along the path. -/
noncomputable def ABP.evalAt {n : Nat} (P : ABP n) (v : Fin P.size) : MvPolynomial (Fin n) ℚ :=
  (if v = P.source then 1 else 0) +
    Finset.univ.sum (fun u : Fin P.size =>
      if _h : u.val < v.val then
        P.evalAt u * (P.edgeLabel u v).toPoly
      else
        0)
termination_by v.val

/-- The polynomial computed by an algebraic branching program `P` (evaluated at `P.sink`). -/
noncomputable def ABP.eval {n : Nat} (P : ABP n) : MvPolynomial (Fin n) ℚ :=
  P.evalAt P.sink

/-- **CS-F-ALGC-0001**: There exists a polynomial-time explicit family of `n`-variate
polynomials `f n` over `ℚ` of degree at most `n` such that every unlayered algebraic
branching program computing `f n` has `ω(n^2)` vertices. -/
def OpenProblem : Prop :=
  ∃ f : (n : Nat) → MvPolynomial (Fin n) ℚ,
    IsPolyTimeExplicit f ∧
    ∀ C : Nat, ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∀ P : ABP n, P.eval = f n → C * n ^ 2 < P.size

end Boundless.Curated.CS_F_ALGC_0001

