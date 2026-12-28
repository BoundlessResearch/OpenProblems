import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# CS-H-LT-0018: Can learning parity with noise be solved in time 2^(o(n / log n))?

Primary sources:
- Avrim Blum, Adam Kalai, and Hal Wasserman,
  *Noise-Tolerant Learning, the Parity Problem, and the Statistical Query Model*,
  arXiv:cs/0010022 (J. ACM 2003).
- Kothari, Lin, and Manohar,
  *Strongly Refuting Semirandom Linear Systems in Subexponential Time*,
  arXiv:2609.30052 (2026).
- *Hardness Amplification for (Sparse) LPN*,
  arXiv:2605.10056 (2026).

Problem statement:
Fix a constant noise rate `η ∈ (0, 1/2)`. In the learning parity with noise problem `LPN_η`,
an unknown secret `s ∈ F_2^n` is to be recovered with probability at least `2/3` from
independent samples `(a, ⟨a, s⟩ ⊕ e)` with `a` uniform in `F_2^n` and `e ~ Ber(η)`, where
each sample costs unit time. Is there a randomized algorithm solving `LPN_η` in time
`2^(o(n / log_2 n))` for every constant `η ∈ (0, 1/2)`?
-/

namespace Boundless.Curated.CS_H_LT_0018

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

/-- Prefix-free encoding of a bitstring via its self-delimiting length followed by its bits. -/
def encodeBitstring (bs : List Bool) : List Bool :=
  encodeSelfDelimNat bs.length ++ bs

/-- Enumeration of all `2^len` bitstrings of length `len`. -/
def allBitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBitstrings k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Inner product modulo 2 of two Boolean vectors. -/
def innerProdF2 : List Bool → List Bool → Bool
  | a :: as, b :: bs => xor (a && b) (innerProdF2 as bs)
  | _, _ => false

/-- Split the sample portion of `omega` into `m` pairs `(a_i, e_i)` where `a_i` has length `n`
and `e_i : Bool` is the Bernoulli(`η`) noise bit. -/
def splitLPNSamples (m n : Nat) (bs : List Bool) : List (List Bool × Bool) :=
  match m with
  | 0 => []
  | m' + 1 =>
    let a := bs.take n
    let rest := bs.drop n
    let e := rest.headD false
    (a, e) :: splitLPNSamples m' n rest.tail

/-- Count of noisy (`e_i = true`) samples in `omega`. -/
def noiseCount (m n : Nat) (omega : List Bool) : Nat :=
  (splitLPNSamples m n omega).countP (fun p => p.2)

/-- Exact probability weight of outcome `omega ∈ {0, 1}^{m * (n + 1) + r}` under `m`
independent uniform `a_i ∈ F_2^n`, independent `e_i ~ Ber(η)`, and `r` uniform coin flips. -/
noncomputable def lpnWeight (η : ℝ) (m n r : Nat) (omega : List Bool) : ℝ :=
  let k := noiseCount m n omega
  (1 / (2 : ℝ) ^ (m * n + r)) * η ^ k * (1 - η) ^ (m - k)

/-- Encode input `(n, m, [(a_1, ⟨a_1, s⟩ ⊕ e_1), ..., (a_m, ⟨a_m, s⟩ ⊕ e_m)], coins)` for `M`. -/
def encodeLPNInput (n m : Nat) (s omega : List Bool) : List Bool :=
  let samples := splitLPNSamples m n omega
  let coins := omega.drop (m * (n + 1))
  let encodedSamples := samples.flatMap (fun p => p.1 ++ [xor (innerProdF2 p.1 s) p.2])
  encodeSelfDelimNat n ++
  encodeSelfDelimNat m ++
  encodedSamples ++
  encodeBitstring coins

/-- Whether `M` halts within `t` steps and recovers the exact secret `s` on outcome `omega`. -/
def lpnRecovers (M : DetTM) (n m t : Nat) (s omega : List Bool) : Bool :=
  let cfg := runSteps M (encodeLPNInput n m s omega) t
  cfg.state == M.accept && (readTapeOutput cfg.tape t == s)

/-- Exact recovery probability of `M` on secret `s` under `LPN_η` with `m` samples, `r` random
coins, and time bound `t`. -/
noncomputable def recoveryProb (M : DetTM) (η : ℝ) (n m r t : Nat) (s : List Bool) : ℝ :=
  (allBitstrings (m * (n + 1) + r)).foldl
    (fun acc omega =>
      if lpnRecovers M n m t s omega then acc + lpnWeight η m n r omega else acc)
    0

/-- **CS-H-LT-0018**: For every constant noise rate `η ∈ (0, 1/2)`, there exists a randomized
algorithm `M` with running time `T(n) = 2^(o(n / log_2 n))`, sample count `m(n) ≤ T(n)`,
and randomness `r(n) ≤ T(n)` that recovers every secret `s ∈ F_2^n` with probability at
least `2/3` for all sufficiently large `n`. -/
def OpenProblem : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 →
    ∃ (M : DetTM) (T m r : Nat → Nat),
      (∀ n : Nat, m n ≤ T n ∧ r n ≤ T n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → 2 ≤ n →
        (T n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) / Real.logb 2 (n : ℝ))) ∧
      (∃ N1 : Nat, ∀ n : Nat, N1 ≤ n →
        ∀ s : List Bool, s.length = n →
          (2 : ℝ) / 3 ≤ recoveryProb M η n (m n) (r n) (T n) s)

end Boundless.Curated.CS_H_LT_0018
