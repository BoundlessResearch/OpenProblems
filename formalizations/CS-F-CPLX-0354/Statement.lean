import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# CS-F-CPLX-0354: Does deterministic Levin complexity Kt satisfy a coding theorem on polynomial-time samplable distributions?

Fixes an efficient universal deterministic Turing machine `U` and defines Levin's
time-bounded Kolmogorov complexity
`Kt_U(x) = min { |p| + log₂ t : U(p) outputs x within t ≥ 1 steps }`.
An ensemble `{D_n}` of distributions over `{0, 1}^n` is polynomial-time samplable if a
polynomial-time randomized algorithm, given `1^n` and uniformly random bits, outputs `x`
with probability `D_n(x)`. This problem asks whether, unconditionally, for every
polynomial-time samplable ensemble `{D_n}` there exists a constant `c` such that every
`x ∈ supp(D_n)` (for `n ≥ 2`) satisfies `Kt_U(x) ≤ log₂(1 / D_n(x)) + c · log₂ n`.

References:
- L. A. Levin, "Randomness conservation inequalities; information and independence in
  mathematical theories", Information and Control 61(1):15–37, 1984.
- M. Hu, Z. Lu, and I. C. Oliveira, "Equivalence Between Coding and Complexity Lower Bounds",
  ICALP 2026 (LIPIcs vol. 374, art. 110, pp. 110:1–110:23); ECCC TR25-211.
-/

namespace Boundless.Curated.CS_F_CPLX_0354

/-- Single-tape deterministic Turing machine over `{none, some false, some true}`
with halting state `0` and initial state `1`. -/
structure DetTM where
  numStates : Nat
  transition : Nat → Option Bool → Nat × Option Bool × Int

/-- Instantaneous configuration of a `DetTM`. -/
structure TMConfig where
  state : Nat
  head : Int
  tape : Int → Option Bool

/-- Single transition step of a `DetTM`. -/
def tmStep (M : DetTM) (cfg : TMConfig) : TMConfig :=
  if cfg.state = 0 then cfg
  else
    let (nextState, writeSym, move) := M.transition cfg.state (cfg.tape cfg.head)
    let newHead :=
      if move < 0 then cfg.head - 1
      else if move > 0 then cfg.head + 1
      else cfg.head
    { state := nextState
      head := newHead
      tape := fun pos => if pos = cfg.head then writeSym else cfg.tape pos }

/-- Run a `DetTM` for `t` steps. -/
def tmRun (M : DetTM) : Nat → TMConfig → TMConfig
  | 0, cfg => cfg
  | t + 1, cfg => tmRun M t (tmStep M cfg)

/-- Initial tape holding `input` at cells `0, ..., input.length - 1`. -/
def initConfig (input : List Bool) : TMConfig :=
  { state := 1
    head := 0
    tape := fun pos =>
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some b => some b
        | none => none
      else none }

/-- Read contiguous non-blank output bits starting from tape cell `0` up to bound `fuel`. -/
def readOutputAux (tape : Int → Option Bool) (pos : Nat) : Nat → List Bool
  | 0 => []
  | fuel + 1 =>
      match tape (pos : Int) with
      | none => []
      | some b => b :: readOutputAux tape (pos + 1) fuel

/-- Run `M` on `input` for at most `steps` steps; returns `some out` iff `M` halts. -/
def runTM (M : DetTM) (steps : Nat) (input : List Bool) : Option (List Bool) :=
  let finalCfg := tmRun M steps (initConfig input)
  if finalCfg.state = 0 then
    some (readOutputAux finalCfg.tape 0 (steps + input.length + 1))
  else
    none

/-- Prefix-free binary encoding of a bitstring: each bit is doubled and terminated by `[false, true]`. -/
def encodeBitstring (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [b, b]) ++ [false, true]

/-- Prefix-free encoding of a pair of bitstrings. -/
def encodePair (a b : List Bool) : List Bool :=
  encodeBitstring a ++ encodeBitstring b

/-- `U` is an efficient universal deterministic Turing machine (Hennie–Stearns quasilinear
simulation overhead): every `DetTM` `M` has a fixed finite description `code` and overhead
constant `c ≥ 1` such that `U` simulates any `t`-step halting run of `M` on `inp` in at most
`c * (t + 2) * (Nat.log2 (t + 2) + 1)` steps. -/
def IsEfficientUniversal (U : DetTM) : Prop :=
  ∀ M : DetTM, ∃ (code : List Bool) (c : Nat), 1 ≤ c ∧
    ∀ (inp out : List Bool) (t : Nat),
      runTM M t inp = some out →
      runTM U (c * (t + 2) * (Nat.log2 (t + 2) + 1)) (encodePair code inp) = some out

/-- Upper-bound predicate for Levin complexity: `Kt_U(x) ≤ bound` holds iff there exist a
program `p : List Bool` and a time bound `t ≥ 1` such that `U(p)` outputs `x` within `t`
steps and `|p| + log₂ t ≤ bound`. -/
def ktLe (U : DetTM) (x : List Bool) (bound : ℝ) : Prop :=
  ∃ (p : List Bool) (t : Nat),
    1 ≤ t ∧
    runTM U t p = some x ∧
    (p.length : ℝ) + Real.logb 2 (t : ℝ) ≤ bound

/-- `S` is a polynomial-time sampler for an ensemble `{D_n}` over `{0, 1}^n`: using `rFn n`
uniform random bits and at most `tFn n` steps (both bounded by `c * n^k`), on input
`(1^n, coins)` it always halts and outputs a bitstring of length `n`. -/
def IsPolyTimeSampler (S : DetTM) (rFn tFn : Nat → Nat) : Prop :=
  (∃ c k : Nat, ∀ n ≥ 1, rFn n ≤ c * n ^ k ∧ tFn n ≤ c * n ^ k) ∧
  (∀ n ≥ 1, ∀ coins : Fin (rFn n) → Bool,
    ∃ out : List Bool,
      runTM S (tFn n) (encodePair (List.replicate n true) (List.ofFn coins)) = some out ∧
      out.length = n)

/-- Exact probability `D_n(x)` assigned to `x : Fin n → Bool` by sampler `(S, rFn, tFn)`. -/
noncomputable def samplerProb (S : DetTM) (rFn tFn : Nat → Nat)
    (n : Nat) (x : Fin n → Bool) : ℝ :=
  ((Finset.univ.filter (fun coins : Fin (rFn n) → Bool =>
    runTM S (tFn n) (encodePair (List.replicate n true) (List.ofFn coins)) =
      some (List.ofFn x))).card : ℝ) / ((2 : ℝ) ^ (rFn n))

/-- **CS-F-CPLX-0354**: Does deterministic Levin complexity `Kt` satisfy a coding theorem
with `O(log n)` additive loss on every polynomial-time samplable ensemble `{D_n}` over
`{0, 1}^n`? -/
def OpenProblem : Prop :=
  ∀ U : DetTM, IsEfficientUniversal U →
    ∀ (S : DetTM) (rFn tFn : Nat → Nat), IsPolyTimeSampler S rFn tFn →
      ∃ c : Nat, ∀ n ≥ 2, ∀ x : Fin n → Bool,
        let prob := samplerProb S rFn tFn n x
        0 < prob →
          ktLe U (List.ofFn x) (Real.logb 2 (1 / prob) + (c : ℝ) * Real.logb 2 (n : ℝ))

end Boundless.Curated.CS_F_CPLX_0354
