import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

/-!
# CS-H-LT-0003: Can monotone DNF be learned in polynomial time under the uniform distribution?

Asks whether there exists a randomized algorithm that, given `ε > 0` and independent uniformly
random labeled examples `(x, F(x))` with `x ∈ {0, 1}^n` labeled by an unknown monotone DNF
formula `F` with at most `s` terms, outputs with probability at least `2/3` an efficiently
evaluatable hypothesis `h` that disagrees with `F` on at most an `ε` fraction of `{0, 1}^n`,
running in time polynomial in `n`, `s`, and `1/ε`.

References:
- K. Verbeurgt, "Learning DNF under the uniform distribution in quasi-polynomial time",
  COLT 1990.
- M.-H. Foroughmand-Araabi and S. Goliaei, "Non-Evolvability of Monotone DNF under the
  Uniform Distribution", arXiv:2611.39749 (November 2026).
-/

namespace Boundless.Curated.CS_H_LT_0003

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

/-- Convert a Boolean vector `Fin n → Bool` to a length-`n` list. -/
def vecToList {n : Nat} (x : Fin n → Bool) : List Bool :=
  List.ofFn x

/-- Prefix-free encoding of a pair of bitstrings. -/
def encodePair (a b : List Bool) : List Bool :=
  encodeBitstring a ++ encodeBitstring b

/-- A monotone DNF formula over `n` Boolean variables: a list of conjunctive terms, where each
term is a list of positive variable indices `i : Fin n` (no negated literals). -/
abbrev MonotoneDNF (n : Nat) := List (List (Fin n))

/-- Evaluate a single monotone conjunctive term on `x : Fin n → Bool`. -/
def evalMonotoneTerm {n : Nat} (term : List (Fin n)) (x : Fin n → Bool) : Bool :=
  term.all (fun i => x i)

/-- Evaluate a monotone DNF formula on `x : Fin n → Bool`. -/
def evalMonotoneDNF {n : Nat} (F : MonotoneDNF n) (x : Fin n → Bool) : Bool :=
  F.any (fun term => evalMonotoneTerm term x)

/-- Encode the learner's input `(n, s, epsInv, m, labeledSamples, coins)` as a bitstring. -/
def encodeLearnerInput {n m r : Nat}
    (s epsInv : Nat)
    (samples : Fin m → (Fin n → Bool))
    (F : MonotoneDNF n)
    (coins : Fin r → Bool) : List Bool :=
  encodeNat n ++
  encodeNat s ++
  encodeNat epsInv ++
  encodeNat m ++
  ((List.finRange m).flatMap (fun j =>
    encodeBitstring (vecToList (samples j)) ++ [evalMonotoneDNF F (samples j)])) ++
  encodeBitstring (vecToList coins)

/-- Evaluate an encoded hypothesis `hyp` using evaluator Turing machine `E` within time `steps`. -/
def evalHypOpt (E : DetTM) (steps : Nat) (hyp : List Bool) {n : Nat}
    (x : Fin n → Bool) : Option Bool :=
  match runTM E steps (encodePair hyp (vecToList x)) with
  | some (b :: _) => some b
  | some [] => some false
  | none => none

/-- Uniform-distribution disagreement fraction `Pr_{x ~ U({0,1}^n)}[h(x) ≠ F(x)]`
(counting non-halting evaluation as disagreement). -/
noncomputable def uniformError {n : Nat}
    (F : MonotoneDNF n)
    (E : DetTM)
    (steps : Nat)
    (hyp : List Bool) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → Bool =>
    evalHypOpt E steps hyp x ≠ some (evalMonotoneDNF F x))).card : ℝ) / ((2 : ℝ) ^ n)

/-- Outcome predicate: on `(samples, coins)`, learner `M` halts within `T` steps producing a
hypothesis `hyp` that `E` evaluates within `T` steps on every `x ∈ {0, 1}^n` and has
uniform-distribution error at most `1 / epsInv`. -/
noncomputable def goodOutcome {n m r : Nat}
    (M E : DetTM)
    (T : Nat)
    (s epsInv : Nat)
    (F : MonotoneDNF n)
    (samples : Fin m → (Fin n → Bool))
    (coins : Fin r → Bool) : Prop :=
  ∃ hyp : List Bool,
    runTM M T (encodeLearnerInput s epsInv samples F coins) = some hyp ∧
    (∀ x : Fin n → Bool, (evalHypOpt E T hyp x).isSome) ∧
    uniformError F E T hyp ≤ (1 : ℝ) / (epsInv : ℝ)

open Classical in
/-- **CS-H-LT-0003**: Can monotone DNF formulas with at most `s` terms over `{0, 1}^n` be
learned under the uniform distribution from random labeled examples in time
`poly(n, s, 1/ε)` with success probability at least `2/3`? -/
def OpenProblem : Prop :=
  ∃ (M E : DetTM) (mFn rFn T : Nat → Nat → Nat → Nat) (c k : Nat),
    (∀ n s epsInv, mFn n s epsInv ≤ T n s epsInv) ∧
    (∀ n s epsInv, rFn n s epsInv ≤ T n s epsInv) ∧
    (∀ n s epsInv, 1 ≤ n → 1 ≤ s → 1 ≤ epsInv →
      T n s epsInv ≤ c * (n + s + epsInv) ^ k) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∀ (s : Nat), 1 ≤ s →
      ∀ (epsInv : Nat), 1 ≤ epsInv →
      ∀ (F : MonotoneDNF n), F.length ≤ s →
        let m := mFn n s epsInv
        let r := rFn n s epsInv
        let t := T n s epsInv
        ((Finset.univ.filter (fun sc : (Fin m → (Fin n → Bool)) × (Fin r → Bool) =>
          @goodOutcome n m r M E t s epsInv F sc.1 sc.2)).card : ℝ) /
            ((2 : ℝ) ^ (m * n + r)) ≥ (2 : ℝ) / 3)

end Boundless.Curated.CS_H_LT_0003
