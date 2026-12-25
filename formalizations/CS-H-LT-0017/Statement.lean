/-!
# CS-H-LT-0017: Can polynomial-size decision trees be learned from uniform random examples in polynomial time?

Primary sources:
- Adam Tauman Kalai and Shang-Hua Teng,
  *Decision trees are PAC-learnable from most product distributions: a smoothed analysis*,
  arXiv:0812.0933 (2008).
- Guy Blanc, Jane Lange, Mingda Qiao, and Li-Yang Tan,
  *Properly learning decision trees in almost polynomial time*,
  arXiv:2109.00637 (FOCS 2021).
- Guy Blanc, Jane Lange, Mingda Qiao, and Li-Yang Tan,
  *Open Problem: Properly learning decision trees in polynomial time?*,
  arXiv:2206.14431 (COLT 2022).
- Pranjal Awasthi, Vitaly Feldman, and Varun Kanade,
  *Learning using Local Membership Queries*,
  arXiv:1211.0996 (COLT 2013).

Problem statement:
Is there a randomized algorithm that, given `ε, δ > 0` (`ε = 1 / invEps`, `δ = 2^(-kDelta)`)
and independent examples `(x, f(x))` with `x` uniform on `{0, 1}^n` and `f` computed by an
unknown decision tree of size at most `s`, outputs with probability at least `1 - δ` a
(not necessarily decision-tree) hypothesis `h` with `Pr_x[h(x) ≠ f(x)] ≤ ε`, in time
`poly(n, s, 1/ε, log(1/δ))`?
-/

namespace Boundless.Curated.CS_H_LT_0017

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

/-- A Boolean decision tree over `n` variables. -/
inductive DecisionTree (n : Nat) where
  | leaf (val : Bool) : DecisionTree n
  | node (var : Fin n) (left right : DecisionTree n) : DecisionTree n

/-- Size (total number of nodes) of a decision tree. -/
def DecisionTree.size {n : Nat} : DecisionTree n → Nat
  | .leaf _ => 1
  | .node _ l r => 1 + l.size + r.size

/-- Evaluate a decision tree on an `n`-bit input represented as `List Bool`. -/
def DecisionTree.eval {n : Nat} : DecisionTree n → List Bool → Bool
  | .leaf b, _ => b
  | .node v l r, x => if x.getD v.val false then r.eval x else l.eval x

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

/-- Encode learner input `(n, s, invEps, kDelta, [(x_1, f(x_1)), ..., (x_m, f(x_m))], coins)`. -/
def encodeLearnerInput {n : Nat} (s invEps kDelta m : Nat)
    (dt : DecisionTree n) (omega : List Bool) : List Bool :=
  let xs := splitExamples m n omega
  let coins := omega.drop (m * n)
  let labelled := xs.flatMap (fun x => x ++ [dt.eval x])
  encodeSelfDelimNat n ++
  encodeSelfDelimNat s ++
  encodeSelfDelimNat invEps ++
  encodeSelfDelimNat kDelta ++
  encodeSelfDelimNat m ++
  labelled ++
  encodeBitstring coins

/-- Encode hypothesis-evaluator input `(n, hBits, x)`. -/
def encodeEvalInput (n : Nat) (hBits x : List Bool) : List Bool :=
  encodeSelfDelimNat n ++ encodeBitstring hBits ++ x

/-- Whether evaluator `E` halts within `tEval` steps on every `x ∈ {0, 1}^n` and achieves
uniform-distribution error `Pr_x[h(x) ≠ dt.eval x] ≤ 1 / invEps` (`errCount * invEps ≤ 2^n`). -/
def isGoodHypothesis {n : Nat} (E : DetTM) (tEval invEps : Nat)
    (dt : DecisionTree n) (hBits : List Bool) : Bool :=
  let domain := allBitstrings n
  let allHalt := domain.all (fun x =>
    let cfg := runSteps E (encodeEvalInput n hBits x) tEval
    cfg.state == E.accept)
  let errCount := domain.countP (fun x =>
    let cfg := runSteps E (encodeEvalInput n hBits x) tEval
    let outBit := (readTapeOutput cfg.tape tEval).headD false
    outBit != dt.eval x)
  allHalt && decide (errCount * invEps ≤ 2 ^ n)

/-- Whether learner `L` fails on sample-and-coin outcome `omega ∈ {0, 1}^{m * n + r}`. -/
def learnerFails {n : Nat} (L E : DetTM) (s invEps kDelta m tLearn tEval : Nat)
    (dt : DecisionTree n) (omega : List Bool) : Bool :=
  let cfg := runSteps L (encodeLearnerInput s invEps kDelta m dt omega) tLearn
  if cfg.state == L.accept then
    let hBits := readTapeOutput cfg.tape tLearn
    !(isGoodHypothesis E tEval invEps dt hBits)
  else
    true

/-- **CS-H-LT-0017**: There exist polynomial-time learner and improper hypothesis-evaluator
Turing machines `(L, E)` that, for every `n ≥ 1`, `s ≥ 1`, `invEps ≥ 1` (`ε = 1 / invEps`),
`kDelta ≥ 1` (`δ = 2^(-kDelta)`, so `log_2(1/δ) = kDelta`), and every decision tree `dt` on
`n` variables of size at most `s`, use `m = poly(n, s, invEps, kDelta)` independent uniform
labelled examples and `r = poly(n, s, invEps, kDelta)` random coins to output with failure
probability at most `δ = 2^(-kDelta)` a hypothesis `h` with `Pr_x[h(x) ≠ dt.eval x] ≤ ε`. -/
def OpenProblem : Prop :=
  ∃ (L E : DetTM) (cM kM cR kR cLearn kLearn cEval kEval : Nat),
    ∀ (n s invEps kDelta : Nat), 1 ≤ n → 1 ≤ s → 1 ≤ invEps → 1 ≤ kDelta →
      let base := n + s + invEps + kDelta + 1
      let m := cM * base ^ kM
      let r := cR * base ^ kR
      let tLearn := cLearn * base ^ kLearn
      let tEval := cEval * base ^ kEval
      ∀ dt : DecisionTree n, dt.size ≤ s →
        let failCount :=
          (allBitstrings (m * n + r)).countP
            (fun omega => learnerFails L E s invEps kDelta m tLearn tEval dt omega)
        failCount * 2 ^ kDelta ≤ 2 ^ (m * n + r)

end Boundless.Curated.CS_H_LT_0017
