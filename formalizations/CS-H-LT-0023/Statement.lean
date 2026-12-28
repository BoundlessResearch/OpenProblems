import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic

/-!
# CS-H-LT-0023: Can polynomial-size DNF formulas be PAC learned in time 2^(o(n^(1/3)))?

Asks whether there exists a distribution-free PAC learning algorithm that, for every `n`,
every probability distribution `D` over `{0, 1}^n`, and every target Boolean function `f`
computed by a DNF formula with at most `n` terms, given `(n, ε, δ)` and i.i.d. labeled
examples `(x, f(x))` with `x ~ D`, outputs with probability at least `1 - δ` an efficiently
evaluatable hypothesis `h` with `Pr_{x ~ D}[h(x) ≠ f(x)] ≤ ε`, running in time
`2^(o(n^(1/3))) · poly(1/ε, log(1/δ))`.

References:
- A. R. Klivans and R. A. Servedio, "Learning DNF in time 2^(Õ(n^(1/3)))",
  J. Comput. Syst. Sci. 68(2):303–318, 2004.
- E. Malach and S. Shalev-Shwartz, "When Hardness of Approximation Meets Hardness of Learning",
  arXiv:2008.08059 (2020).
- A. Gollakota, S. Karmalkar, and A. R. Klivans, "The Polynomial Method is Universal for
  Distribution-Free Correlational SQ Learning", arXiv:2010.11925 (2020).
-/

namespace Boundless.Curated.CS_H_LT_0023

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

/-- Prefix-free unary-length-prefixed binary encoding of a bitstring:
each bit `b` is doubled (`false ↦ [false, false]`, `true ↦ [true, true]`), terminated by
`[false, true]`. -/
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

/-- A DNF formula over `n` Boolean variables: a list of terms (conjunctions of literals
`(i, polarity)` where `polarity = true` denotes `x_i` and `polarity = false` denotes `¬x_i`). -/
abbrev DNFFormula (n : Nat) := List (List (Fin n × Bool))

/-- Evaluate a single conjunctive term on `x : Fin n → Bool`. -/
def evalTerm {n : Nat} (term : List (Fin n × Bool)) (x : Fin n → Bool) : Bool :=
  term.all (fun lit => x lit.1 == lit.2)

/-- Evaluate a DNF formula on `x : Fin n → Bool`. -/
def evalDNF {n : Nat} (f : DNFFormula n) (x : Fin n → Bool) : Bool :=
  f.any (fun term => evalTerm term x)

/-- Encode the learner's input `(n, epsInv, deltaInv, labeledSamples, coins)` as a bitstring. -/
def encodeLearnerInput {n m r : Nat}
    (epsInv deltaInv : Nat)
    (samples : Fin m → (Fin n → Bool))
    (f : DNFFormula n)
    (coins : Fin r → Bool) : List Bool :=
  encodeNat n ++
  encodeNat epsInv ++
  encodeNat deltaInv ++
  encodeNat m ++
  ((List.finRange m).flatMap (fun j =>
    encodeBitstring (vecToList (samples j)) ++ [evalDNF f (samples j)])) ++
  encodeBitstring (vecToList coins)

/-- Probability distribution on `{0, 1}^n` represented by its exact probability mass function. -/
def IsDistribution {n : Nat} (D : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ (∑ x : Fin n → Bool, D x) = 1

/-- Exact product probability weight of `m` i.i.d. draws from `D` and `r` uniform random bits. -/
noncomputable def sampleWeight {n m r : Nat}
    (D : (Fin n → Bool) → ℝ)
    (samples : Fin m → (Fin n → Bool)) : ℝ :=
  (∏ j : Fin m, D (samples j)) * ((2 : ℝ) ^ r)⁻¹

/-- Evaluate an encoded hypothesis `hyp` using evaluator Turing machine `E` within time `steps`:
halts and outputs a bitstring whose head bit (`true` iff first bit is `true`) is the label. -/
def evalHypOpt (E : DetTM) (steps : Nat) (hyp : List Bool) {n : Nat}
    (x : Fin n → Bool) : Option Bool :=
  match runTM E steps (encodePair hyp (vecToList x)) with
  | some (b :: _) => some b
  | some [] => some false
  | none => none

/-- Generalization error `Pr_{x ~ D}[h(x) ≠ f(x)]` of a hypothesis `hyp` evaluated by `E`
within `steps` steps (counting non-halting evaluation as an error). -/
noncomputable def hypError {n : Nat}
    (D : (Fin n → Bool) → ℝ)
    (f : DNFFormula n)
    (E : DetTM)
    (steps : Nat)
    (hyp : List Bool) : ℝ :=
  ∑ x : Fin n → Bool,
    if evalHypOpt E steps hyp x = some (evalDNF f x) then 0 else D x

/-- Outcome predicate: on `(samples, coins)`, learner `M` halts within `T` steps producing a
hypothesis `hyp` that `E` evaluates within `T` steps on every `x ∈ {0, 1}^n` and achieves
generalization error at most `1 / epsInv`. -/
noncomputable def goodOutcome {n m r : Nat}
    (M E : DetTM)
    (T : Nat)
    (epsInv deltaInv : Nat)
    (D : (Fin n → Bool) → ℝ)
    (f : DNFFormula n)
    (samples : Fin m → (Fin n → Bool))
    (coins : Fin r → Bool) : Prop :=
  ∃ hyp : List Bool,
    runTM M T (encodeLearnerInput epsInv deltaInv samples f coins) = some hyp ∧
    (∀ x : Fin n → Bool, (evalHypOpt E T hyp x).isSome) ∧
    hypError D f E T hyp ≤ (1 : ℝ) / (epsInv : ℝ)

open Classical in
/-- **CS-H-LT-0023**: Can polynomial-size (at most `n`-term) DNF formulas over `{0, 1}^n` be
distribution-free PAC learned in time `2^(o(n^(1/3))) · poly(1/ε, log(1/δ))`?

There exist a learner Turing machine `M`, a hypothesis-evaluator Turing machine `E`, sample
complexity `m`, randomness complexity `r`, and running time `T` (with unit-cost sample and
coin-flip bounds `m ≤ T`, `r ≤ T`) such that:
1. `T(n, 1/ε, 1/δ) ≤ 2^(o(n^(1/3))) · poly(1/ε, log₂(1/δ))`;
2. for every `n ≥ 1`, accuracy parameter `epsInv ≥ 1` (`ε = 1 / epsInv`), confidence parameter
   `deltaInv ≥ 2` (`δ = 1 / deltaInv`), every distribution `D` on `{0, 1}^n`, and every DNF
   formula `f` with at most `n` terms, the probability over `m` i.i.d. examples from `D` and
   `r` uniform coin flips that `M` outputs an efficiently evaluatable hypothesis with
   `D`-error at most `ε` is at least `1 - δ`. -/
def OpenProblem : Prop :=
  ∃ (M E : DetTM) (mFn rFn T : Nat → Nat → Nat → Nat) (k : Nat),
    (∀ n epsInv deltaInv, mFn n epsInv deltaInv ≤ T n epsInv deltaInv) ∧
    (∀ n epsInv deltaInv, rFn n epsInv deltaInv ≤ T n epsInv deltaInv) ∧
    (∀ α : ℝ, 0 < α →
      ∃ N0 : Nat, ∀ n ≥ N0, ∀ epsInv ≥ 1, ∀ deltaInv ≥ 2,
        (T n epsInv deltaInv : ℝ) ≤
          (2 : ℝ) ^ (α * (n : ℝ) ^ ((1 : ℝ) / 3)) *
          ((epsInv : ℝ) * Real.logb 2 (deltaInv : ℝ)) ^ k) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∀ (epsInv : Nat), 1 ≤ epsInv →
      ∀ (deltaInv : Nat), 2 ≤ deltaInv →
      ∀ (D : (Fin n → Bool) → ℝ), IsDistribution D →
      ∀ (f : DNFFormula n), f.length ≤ n →
        let m := mFn n epsInv deltaInv
        let r := rFn n epsInv deltaInv
        let t := T n epsInv deltaInv
        (∑ sc : (Fin m → (Fin n → Bool)) × (Fin r → Bool),
          if @goodOutcome n m r M E t epsInv deltaInv D f sc.1 sc.2 then
            @sampleWeight n m r D sc.1
          else 0) ≥ 1 - (1 : ℝ) / (deltaInv : ℝ))

end Boundless.Curated.CS_H_LT_0023
