import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

/-!
# CS-H-LT-0001: Can intersections of two halfspaces be PAC learned in polynomial time?

Asks whether there exists a distribution-free PAC learning algorithm that, for every
dimension `d ≥ 1`, bit-length parameter `b ≥ 1`, every probability distribution `D` over
`d`-dimensional rational vectors of per-coordinate bit-length at most `b`, and every target
intersection of two halfspaces `f(x) = (w₁ · x ≥ θ₁) ∧ (w₂ · x ≥ θ₂)` with `w₁, w₂ ∈ ℝ^d`
and `θ₁, θ₂ ∈ ℝ`, given i.i.d. labeled examples `(x, f(x))` with `x ~ D`, outputs with
probability at least `1 - δ` an efficiently evaluatable hypothesis `h` with
`Pr_{x ~ D}[h(x) ≠ f(x)] ≤ ε`, in time `poly(d, b, 1/ε, 1/δ)` (hence `poly(d, 1/ε, 1/δ)`
whenever example bit-length is polynomial in `d`).

References:
- I. Diakonikolas, Y. Ma, L. Ren, and C. Tzamos, "Learning Intersections of Halfspaces with
  a Margin", arXiv:2511.09832 (2025).
- J. Alman, S. Patel, and R. A. Servedio, "Distribution-Free Learning of Intersections of
  Halfspaces in Subexponential Time", arXiv:2603.08700 (2026).
-/

namespace Boundless.Curated.CS_H_LT_0001

/-- Single-tape deterministic Turing machine over the alphabet `{none, some false, some true}`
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

/-- Initial tape holding an input bitstring `input` at cells `0, ..., input.length - 1`. -/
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

/-- Little-endian binary representation of a natural number. -/
def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Prefix-free encoding of a natural number. -/
def encodeNat (k : Nat) : List Bool :=
  encodeBitstring (natToBits k)

/-- A finite-precision rational coordinate of bit-length `b`: sign bit, numerator magnitude
in `Fin (2^b + 1)`, and shifted positive denominator `denomPred : Fin (2^b)` representing
denominator `denomPred.val + 1 ∈ {1, ..., 2^b}`. -/
abbrev BitBoundedCoord (b : Nat) := Bool × Fin (2 ^ b + 1) × Fin (2 ^ b)

/-- A `d`-dimensional example vector whose coordinates each have bit-length at most `b`. -/
abbrev BitBoundedVec (d b : Nat) := Fin d → BitBoundedCoord b

/-- Real value of a `BitBoundedCoord b`: `(±num) / (denomPred + 1)`. -/
noncomputable def coordToReal {b : Nat} (c : BitBoundedCoord b) : ℝ :=
  let signVal : ℝ := if c.1 then -1 else 1
  signVal * (c.2.1.val : ℝ) / ((c.2.2.val + 1 : Nat) : ℝ)

/-- Prefix-free encoding of a single coordinate. -/
def encodeCoord {b : Nat} (c : BitBoundedCoord b) : List Bool :=
  [c.1] ++ encodeNat c.2.1.val ++ encodeNat c.2.2.val

/-- Prefix-free encoding of a `d`-dimensional bit-bounded vector. -/
def encodeVec {d b : Nat} (x : BitBoundedVec d b) : List Bool :=
  (List.finRange d).flatMap (fun i => encodeCoord (x i))

/-- Prefix-free encoding of a pair `(hyp, x)`. -/
def encodeHypQuery {d b : Nat} (hyp : List Bool) (x : BitBoundedVec d b) : List Bool :=
  encodeBitstring hyp ++ encodeBitstring (encodeVec x)

/-- Evaluate the intersection of two real halfspaces `(w1 · x ≥ θ1) ∧ (w2 · x ≥ θ2)` on `x`. -/
noncomputable def evalTwoHalfspaces {d b : Nat}
    (w1 w2 : Fin d → ℝ) (θ1 θ2 : ℝ) (x : BitBoundedVec d b) : Bool :=
  open Classical in
  decide (θ1 ≤ (∑ i : Fin d, w1 i * coordToReal (x i)) ∧
          θ2 ≤ (∑ i : Fin d, w2 i * coordToReal (x i)))

/-- Encode the learner's input `(d, b, epsInv, deltaInv, m, labeledSamples, coins)`. -/
noncomputable def encodeLearnerInput {d b m r : Nat}
    (epsInv deltaInv : Nat)
    (samples : Fin m → BitBoundedVec d b)
    (w1 w2 : Fin d → ℝ) (θ1 θ2 : ℝ)
    (coins : Fin r → Bool) : List Bool :=
  encodeNat d ++
  encodeNat b ++
  encodeNat epsInv ++
  encodeNat deltaInv ++
  encodeNat m ++
  ((List.finRange m).flatMap (fun j =>
    encodeBitstring (encodeVec (samples j)) ++
    [evalTwoHalfspaces w1 w2 θ1 θ2 (samples j)])) ++
  encodeBitstring (List.ofFn coins)

/-- Probability distribution on `BitBoundedVec d b` given by its exact probability mass function. -/
def IsDistribution {d b : Nat} (D : BitBoundedVec d b → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ (∑ x : BitBoundedVec d b, D x) = 1

/-- Exact product probability weight of `m` i.i.d. draws from `D` and `r` uniform random bits. -/
noncomputable def sampleWeight {d b m r : Nat}
    (D : BitBoundedVec d b → ℝ)
    (samples : Fin m → BitBoundedVec d b) : ℝ :=
  (∏ j : Fin m, D (samples j)) * ((2 : ℝ) ^ r)⁻¹

/-- Evaluate an encoded hypothesis `hyp` using evaluator Turing machine `E` within `steps` steps. -/
def evalHypOpt (E : DetTM) (steps : Nat) (hyp : List Bool) {d b : Nat}
    (x : BitBoundedVec d b) : Option Bool :=
  match runTM E steps (encodeHypQuery hyp x) with
  | some (bit :: _) => some bit
  | some [] => some false
  | none => none

/-- Generalization error `Pr_{x ~ D}[h(x) ≠ f(x)]` (counting non-halting evaluation as error). -/
noncomputable def hypError {d b : Nat}
    (D : BitBoundedVec d b → ℝ)
    (w1 w2 : Fin d → ℝ) (θ1 θ2 : ℝ)
    (E : DetTM) (steps : Nat) (hyp : List Bool) : ℝ :=
  ∑ x : BitBoundedVec d b,
    if evalHypOpt E steps hyp x = some (evalTwoHalfspaces w1 w2 θ1 θ2 x) then 0 else D x

/-- Outcome predicate: on `(samples, coins)`, learner `M` halts within `T` steps producing a
hypothesis `hyp` that `E` evaluates within `T` steps on every `x ∈ BitBoundedVec d b` and
achieves `D`-error at most `1 / epsInv`. -/
noncomputable def goodOutcome {d b m r : Nat}
    (M E : DetTM) (T : Nat)
    (epsInv deltaInv : Nat)
    (D : BitBoundedVec d b → ℝ)
    (w1 w2 : Fin d → ℝ) (θ1 θ2 : ℝ)
    (samples : Fin m → BitBoundedVec d b)
    (coins : Fin r → Bool) : Prop :=
  ∃ hyp : List Bool,
    runTM M T (encodeLearnerInput epsInv deltaInv samples w1 w2 θ1 θ2 coins) = some hyp ∧
    (∀ x : BitBoundedVec d b, (evalHypOpt E T hyp x).isSome) ∧
    hypError D w1 w2 θ1 θ2 E T hyp ≤ (1 : ℝ) / (epsInv : ℝ)

open Classical in
/-- **CS-H-LT-0001**: Can intersections of two halfspaces on `ℝ^d` be distribution-free PAC
learned in polynomial time `poly(d, b, 1/ε, 1/δ)` (equivalently `poly(d, 1/ε, 1/δ)` when
example bit-length `b` is polynomial in `d`)? -/
def OpenProblem : Prop :=
  ∃ (M E : DetTM) (mFn rFn T : Nat → Nat → Nat → Nat → Nat) (c k : Nat),
    (∀ d b epsInv deltaInv, mFn d b epsInv deltaInv ≤ T d b epsInv deltaInv) ∧
    (∀ d b epsInv deltaInv, rFn d b epsInv deltaInv ≤ T d b epsInv deltaInv) ∧
    (∀ d b epsInv deltaInv, 1 ≤ d → 1 ≤ b → 1 ≤ epsInv → 1 ≤ deltaInv →
      T d b epsInv deltaInv ≤ c * (d + b + epsInv + deltaInv) ^ k) ∧
    (∀ (d : Nat), 1 ≤ d →
      ∀ (b : Nat), 1 ≤ b →
      ∀ (epsInv : Nat), 1 ≤ epsInv →
      ∀ (deltaInv : Nat), 1 ≤ deltaInv →
      ∀ (D : BitBoundedVec d b → ℝ), IsDistribution D →
      ∀ (w1 w2 : Fin d → ℝ) (θ1 θ2 : ℝ),
        let m := mFn d b epsInv deltaInv
        let r := rFn d b epsInv deltaInv
        let t := T d b epsInv deltaInv
        (∑ sc : (Fin m → BitBoundedVec d b) × (Fin r → Bool),
          if @goodOutcome d b m r M E t epsInv deltaInv D w1 w2 θ1 θ2 sc.1 sc.2 then
            @sampleWeight d b m r D sc.1
          else 0) ≥ 1 - (1 : ℝ) / (deltaInv : ℝ))

end Boundless.Curated.CS_H_LT_0001
