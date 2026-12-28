import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# CS-H-LT-0004: Learning k-juntas under the uniform distribution much faster than n^k

A Boolean function `f : {0, 1}^n → {0, 1}` is a `k`-junta if it depends on at most `k`
variables. This problem asks whether there exists a randomized algorithm that, given
independent uniformly random labeled examples `(x, f(x))` of an unknown `k`-junta `f`,
learns `f` exactly with probability at least `2/3` (outputting an efficiently evaluatable
hypothesis `h` agreeing with `f` on every `x ∈ {0, 1}^n`), running in time
`n^(o(k)) · poly(2^k)`.

References:
- E. Mossel, R. O'Donnell, and R. A. Servedio, "Learning functions of k relevant variables",
  J. Comput. Syst. Sci. 69(3):421–434, 2004.
- G. Valiant, "Finding correlations in subquadratic time, with applications to learning
  parities and the closest pair problem", J. ACM 62(2):13, 2015.
- R. A. Servedio, survey on learning juntas (arXiv:2511.08791, 2025).
-/

namespace Boundless.Curated.CS_H_LT_0004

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

/-- A Boolean function `f : {0, 1}^n → {0, 1}` is a `k`-junta if there exists a subset `S` of
at most `k` coordinates such that `f x = f y` whenever `x` and `y` agree on `S`. -/
def IsKJunta {n : Nat} (k : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y

/-- Encode the learner's input `(n, k, m, labeledSamples, coins)` as a bitstring. -/
def encodeLearnerInput {n m r : Nat}
    (k : Nat)
    (samples : Fin m → (Fin n → Bool))
    (f : (Fin n → Bool) → Bool)
    (coins : Fin r → Bool) : List Bool :=
  encodeNat n ++
  encodeNat k ++
  encodeNat m ++
  ((List.finRange m).flatMap (fun j =>
    encodeBitstring (vecToList (samples j)) ++ [f (samples j)])) ++
  encodeBitstring (vecToList coins)

/-- Evaluate an encoded hypothesis `hyp` using evaluator Turing machine `E` within `steps` steps. -/
def evalHypOpt (E : DetTM) (steps : Nat) (hyp : List Bool) {n : Nat}
    (x : Fin n → Bool) : Option Bool :=
  match runTM E steps (encodePair hyp (vecToList x)) with
  | some (b :: _) => some b
  | some [] => some false
  | none => none

/-- Exact learning outcome predicate: on `(samples, coins)`, learner `M` halts within `T` steps
producing a hypothesis `hyp` that `E` evaluates within `T` steps to `f x` on every `x ∈ {0, 1}^n`. -/
def exactOutcome {n m r : Nat}
    (M E : DetTM) (T k : Nat)
    (f : (Fin n → Bool) → Bool)
    (samples : Fin m → (Fin n → Bool))
    (coins : Fin r → Bool) : Prop :=
  ∃ hyp : List Bool,
    runTM M T (encodeLearnerInput k samples f coins) = some hyp ∧
    ∀ x : Fin n → Bool, evalHypOpt E T hyp x = some (f x)

open Classical in
/-- **CS-H-LT-0004**: Can `k`-juntas on `{0, 1}^n` be learned exactly with high probability
(at least `2/3`) from uniformly random labeled examples in time `n^(o(k)) · poly(2^k)`? -/
def OpenProblem : Prop :=
  ∃ (M E : DetTM) (mFn rFn T : Nat → Nat → Nat) (c d : Nat),
    (∀ n k, mFn n k ≤ T n k) ∧
    (∀ n k, rFn n k ≤ T n k) ∧
    (∀ α : ℝ, 0 < α →
      ∃ K0 : Nat, ∀ k ≥ K0, ∀ n ≥ 2,
        (T n k : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (α * (k : ℝ)) * ((2 : ℝ) ^ k) ^ d) ∧
    (∀ (n : Nat), 2 ≤ n →
      ∀ (k : Nat), 1 ≤ k → k ≤ n →
      ∀ (f : (Fin n → Bool) → Bool), IsKJunta k f →
        let m := mFn n k
        let r := rFn n k
        let t := T n k
        ((Finset.univ.filter (fun sc : (Fin m → (Fin n → Bool)) × (Fin r → Bool) =>
          @exactOutcome n m r M E t k f sc.1 sc.2)).card : ℝ) /
            ((2 : ℝ) ^ (m * n + r)) ≥ (2 : ℝ) / 3)

end Boundless.Curated.CS_H_LT_0004
