/-!
# CS-H-LT-0020: Can polynomial-size DNF formulas be learned from uniform random examples in polynomial time?

Primary sources:
- Vitaly Feldman,
  *Learning DNF Expressions from Fourier Spectrum*,
  arXiv:1203.0594 (COLT 2012).
- Amit Daniely and Gal Vardi,
  *From Local Pseudorandom Generators to Hardness of Learning*,
  arXiv:2101.08303 (COLT 2021).
- Gal Vardi,
  *Hardness of Learning Juntas and Decision Trees from Subexponential LWE*,
  arXiv:2611.41514 (2026).

Problem statement:
Is there a randomized algorithm that, given `n`, `s`, `ε = 1 / invEps` and independent
labelled examples `(x, f(x))` with `x` uniform on `{0, 1}^n`, where `f` is an unknown DNF
formula with at most `s` terms, outputs with probability at least `2/3` a hypothesis `h`
(evaluable in `poly(n, s, invEps)` time) with `Pr_x[h(x) ≠ f(x)] ≤ 1 / invEps`, in time
`poly(n, s, invEps)`?
-/

namespace Boundless.Curated.CS_H_LT_0020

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

/-- A literal over `n` Boolean variables. -/
structure Literal (n : Nat) where
  var : Fin n
  negated : Bool

/-- Evaluate a literal on an `n`-bit input represented as `List Bool`. -/
def evalLiteral {n : Nat} (l : Literal n) (x : List Bool) : Bool :=
  let bit := x.getD l.var.val false
  if l.negated then !bit else bit

/-- A DNF term is a conjunction of literals; the empty conjunction evaluates to `true`. -/
def evalTerm {n : Nat} (t : List (Literal n)) (x : List Bool) : Bool :=
  t.all (fun l => evalLiteral l x)

/-- A DNF formula is a disjunction of terms; the empty disjunction evaluates to `false`. -/
def evalDNF {n : Nat} (f : List (List (Literal n))) (x : List Bool) : Bool :=
  f.any (fun t => evalTerm t x)

/-- Enumeration of all `2^len` bitstrings of length `len` (uniform sample space `{0, 1}^len`). -/
def allBitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBitstrings k
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Split `bs` into `m` consecutive chunks of length `n` (the `m` random examples). -/
def splitExamples (m n : Nat) (bs : List Bool) : List (List Bool) :=
  match m with
  | 0 => []
  | m' + 1 => bs.take n :: splitExamples m' n (bs.drop n)

/-- Encode learner input `(n, s, invEps, [(x_1, f(x_1)), ..., (x_m, f(x_m))], coins)`. -/
def encodeLearnerInput {n : Nat} (s invEps m : Nat)
    (f : List (List (Literal n))) (omega : List Bool) : List Bool :=
  let xs := splitExamples m n omega
  let coins := omega.drop (m * n)
  let labelled := xs.flatMap (fun x => x ++ [evalDNF f x])
  encodeSelfDelimNat n ++
  encodeSelfDelimNat s ++
  encodeSelfDelimNat invEps ++
  encodeSelfDelimNat m ++
  labelled ++
  encodeBitstring coins

/-- Encode hypothesis-evaluator input `(n, hBits, x)`. -/
def encodeEvalInput (n : Nat) (hBits x : List Bool) : List Bool :=
  encodeSelfDelimNat n ++ encodeBitstring hBits ++ x

/-- Whether evaluator `E` halts within `tEval` steps on every `x ∈ {0, 1}^n` and achieves
uniform-distribution error `Pr_x[h(x) ≠ f(x)] ≤ 1 / invEps` (`errCount * invEps ≤ 2^n`). -/
def isGoodHypothesis {n : Nat} (E : DetTM) (tEval invEps : Nat)
    (f : List (List (Literal n))) (hBits : List Bool) : Bool :=
  let domain := allBitstrings n
  let allHalt := domain.all (fun x =>
    let cfg := runSteps E (encodeEvalInput n hBits x) tEval
    cfg.state == E.accept)
  let errCount := domain.countP (fun x =>
    let cfg := runSteps E (encodeEvalInput n hBits x) tEval
    let outBit := (readTapeOutput cfg.tape tEval).headD false
    outBit != evalDNF f x)
  allHalt && decide (errCount * invEps ≤ 2 ^ n)

/-- Whether learner `L` succeeds on sample-and-coin outcome `omega ∈ {0, 1}^{m * n + r}`. -/
def learnerSucceeds {n : Nat} (L E : DetTM) (s invEps m tLearn tEval : Nat)
    (f : List (List (Literal n))) (omega : List Bool) : Bool :=
  let cfg := runSteps L (encodeLearnerInput s invEps m f omega) tLearn
  if cfg.state == L.accept then
    let hBits := readTapeOutput cfg.tape tLearn
    isGoodHypothesis E tEval invEps f hBits
  else
    false

/-- **CS-H-LT-0020**: There exist polynomial-time learner and hypothesis-evaluator Turing
machines `(L, E)` that, for every `n ≥ 1`, `s ≥ 1`, `invEps ≥ 1` (`ε = 1 / invEps`), and
every DNF formula `f` on `n` variables with at most `s` terms, use `m = poly(n, s, invEps)`
independent uniform labelled examples and `r = poly(n, s, invEps)` random coin flips to
output with probability at least `2/3` a hypothesis `h` with `Pr_x[h(x) ≠ f(x)] ≤ 1 / invEps`. -/
def OpenProblem : Prop :=
  ∃ (L E : DetTM) (cM kM cR kR cLearn kLearn cEval kEval : Nat),
    ∀ (n s invEps : Nat), 1 ≤ n → 1 ≤ s → 1 ≤ invEps →
      let base := n + s + invEps + 1
      let m := cM * base ^ kM
      let r := cR * base ^ kR
      let tLearn := cLearn * base ^ kLearn
      let tEval := cEval * base ^ kEval
      ∀ f : List (List (Literal n)), f.length ≤ s →
        let goodCount :=
          (allBitstrings (m * n + r)).countP
            (fun omega => learnerSucceeds L E s invEps m tLearn tEval f omega)
        2 * 2 ^ (m * n + r) ≤ 3 * goodCount

end Boundless.Curated.CS_H_LT_0020
