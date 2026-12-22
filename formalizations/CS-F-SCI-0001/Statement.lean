import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Open Problem CS-F-SCI-0001: Smale's Seventh Problem

## Problem Statement
For `n >= 2` distinct points `y_1, ..., y_n` on the unit 2-sphere `S^2 subseteq R^3`,
their discrete logarithmic energy is
`E_log(y_1, ..., y_n) = - sum_{i != j} log ||y_i - y_j||`.
Let `E_log(n)` denote the minimum logarithmic energy over all `n`-point configurations
on `S^2`.

Smale's seventh problem asks whether there exists a universal constant `c > 0` and an
algorithm that, on input `n >= 2`, runs in time polynomial in `n` and outputs `n` points
`y_1, ..., y_n in S^2` satisfying `E_log(y_1, ..., y_n) - E_log(n) <= c * log n`.

## References
- Steve Smale,
  *Mathematical Problems for the Next Century*,
  The Mathematical Intelligencer 20(2), 7-15 (1998).
- Laurent Betermin and Etienne Sandier,
  *Renormalized Energy and Asymptotic Expansion of Optimal Logarithmic Energy on the Sphere*,
  Constructive Approximation 47, 39-74 (2018), arXiv:1404.4485.
- Kabra et al.,
  *A Linear-Time Construction on S^2 Achieving a Sublinear Energy Gap on Smale's Seventh Problem*,
  arXiv:2611.15783 (November 2026).
- *The Pearl ensemble and the logarithmic energy on the Sphere*,
  arXiv:2609.39825 (September 2026).
-/

namespace Boundless.Curated.CS_F_SCI_0001

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Self-delimiting binary encoding of a rational number `(num, den)` with sign bit. -/
def encodeRat (q : ℚ) : List Bool :=
  (q.num < 0) :: (encodeNat q.num.natAbs ++ encodeNat q.den)

/-- Canonical binary encoding of `n` rational points in `ℚ^3`. -/
def encodeRatConfig (n : ℕ) (q : Fin n → Fin 3 → ℚ) : List Bool :=
  encodeNat n ++
  (List.finRange n).flatMap fun i =>
    (List.finRange 3).flatMap fun k => encodeRat (q i k)

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, and halting state `1` (requiring `2 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  two_le : 2 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.two_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (halts once in state `1`). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 then cfg
  else
    let (q', sym', dir) := M.transition cfg.state (cfg.tape cfg.head)
    let tape' := fun i => if i = cfg.head then sym' else cfg.tape i
    let head' := match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    ⟨q', tape', head'⟩

/-- Configuration after `t` steps. -/
def DetTM.run (M : DetTM) (input : List Bool) : ℕ → TMConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Predicate stating that `M` halts on `input` within `bound` steps and leaves
the exact bitstring `out` on cells `0, ..., out.length - 1` followed by a blank cell. -/
def DetTM.haltsWithOutputWithin (M : DetTM) (input : List Bool) (bound : ℕ)
    (out : List Bool) : Prop :=
  let cfg := M.run input bound
  cfg.state.val = 1 ∧
  (∀ (i : ℕ) (h : i < out.length),
    cfg.tape (i : ℤ) = if out[i]'h then 2 else 1) ∧
  cfg.tape (out.length : ℤ) = 0

/-! ### Unit Sphere Geometry and Logarithmic Energy -/

/-- Squared Euclidean norm of a vector in `ℝ^3`. -/
def sqNorm3 (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- Squared Euclidean distance between two vectors in `ℝ^3`. -/
def sqDist3 (x y : Fin 3 → ℝ) : ℝ :=
  (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

/-- A valid configuration of `n` pairwise distinct points on the unit sphere `S^2 ⊂ ℝ^3`. -/
def isSphereConfig (n : ℕ) (y : Fin n → Fin 3 → ℝ) : Prop :=
  (∀ i : Fin n, sqNorm3 (y i) = 1) ∧
  (∀ i j : Fin n, i ≠ j → y i ≠ y j)

/-- Discrete logarithmic energy `E_log(y_1, ..., y_n) = - ∑_{i ≠ j} log ‖y_i - y_j‖`,
written equivalently via `log ‖x - y‖ = (1 / 2) * log (‖x - y‖^2)` for distinct points. -/
noncomputable def logEnergy (n : ℕ) (y : Fin n → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then -((1 / 2 : ℝ) * Real.log (sqDist3 (y i) (y j))) else 0

/-- Exact infimum characterization of the minimum logarithmic energy `E_log(n)` over all
configurations of `n` distinct points on `S^2`. -/
def isMinLogEnergy (n : ℕ) (opt : ℝ) : Prop :=
  (∀ y : Fin n → Fin 3 → ℝ, isSphereConfig n y → opt ≤ logEnergy n y) ∧
  (∀ ε : ℝ, 0 < ε → ∃ y : Fin n → Fin 3 → ℝ, isSphereConfig n y ∧ logEnergy n y < opt + ε)

/-- Embedding a rational `n`-point configuration in `ℚ^3` into `ℝ^3`. -/
def ratConfigToReal (n : ℕ) (q : Fin n → Fin 3 → ℚ) : Fin n → Fin 3 → ℝ :=
  fun i k => (q i k : ℝ)

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-SCI-0001 (Smale's Seventh Problem)**:
Does there exist a universal constant `c > 0` and a deterministic algorithm `M` running in
time polynomial in `n` (`tC * n ^ tD` steps) that, on input `n ≥ 2`, outputs `n` pairwise
distinct rational points on the unit sphere `S^2 ⊂ ℝ^3` whose logarithmic energy exceeds
the global minimum `E_log(n)` by at most `c * Real.log n`? -/
def OpenProblem : Prop :=
  ∃ (c : ℝ) (M : DetTM) (tC tD : ℕ),
    0 < c ∧
    ∀ (n : ℕ) (opt : ℝ),
      2 ≤ n →
      isMinLogEnergy n opt →
      ∃ (q : Fin n → Fin 3 → ℚ),
        let y := ratConfigToReal n q
        M.haltsWithOutputWithin (encodeNat n) (tC * n ^ tD) (encodeRatConfig n q) ∧
        isSphereConfig n y ∧
        logEnergy n y - opt ≤ c * Real.log (n : ℝ)

end Boundless.Curated.CS_F_SCI_0001
