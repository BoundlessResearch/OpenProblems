import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Open Problem CS-F-CPLX-0003:
The Hartmanis-Stearns conjecture: is every irrational real-time computable
number transcendental?

Primary sources:
- Juris Hartmanis and Richard E. Stearns,
  "On the computational complexity of algorithms",
  Transactions of the American Mathematical Society 117 (1965), 285-306.
- Xiang Huang, Titus H. Klinge, James I. Lathrop, Xiaoyuan Li, and Jack H. Lutz,
  "Real-Time Computability of Real Numbers by Chemical Reaction Networks",
  arXiv:1803.10267 (Natural Computing 18, 2019, 63-73).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_CPLX_0003

/-- Head movement of a Turing machine tape head in a single step. -/
inductive TapeMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset associated with a single tape-head movement. -/
def moveDelta : TapeMove → ℤ
  | TapeMove.left => -1
  | TapeMove.stay => 0
  | TapeMove.right => 1

/-- A deterministic multitape real-time generator Turing machine outputting one
base-`b` digit at every computation step.
- `numTapes` is the number of bi-infinite work tapes (all initialized to blank `0`).
- `numStates > 0` is the number of control states (initial state `0`).
- `alphabetSize > 0` is the finite tape alphabet size (blank symbol `0`).
- `transition` maps the current control state and the tuple of symbols read under
  the `numTapes` heads to the next state, the symbol written and head move on each
  tape, and the base-`b` digit emitted at the current step. -/
structure RealTimeTM (b : ℕ) where
  numTapes : ℕ
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlphabet : 0 < alphabetSize
  transition :
    Fin numStates →
    (Fin numTapes → Fin alphabetSize) →
    Fin numStates × (Fin numTapes → Fin alphabetSize × TapeMove) × Fin b

/-- Full instantaneous configuration of a multitape real-time Turing machine. -/
structure Config {b : ℕ} (M : RealTimeTM b) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → Fin M.alphabetSize
  heads : Fin M.numTapes → ℤ

/-- Initial configuration: state `0`, all work tapes blank (`0`), all heads at `0`. -/
def initConfig {b : ℕ} (M : RealTimeTM b) : Config M where
  state := ⟨0, M.hStates⟩
  tapes := fun _ _ => ⟨0, M.hAlphabet⟩
  heads := fun _ => 0

/-- Single deterministic step of `M`, returning the next configuration and the
emitted base-`b` digit. -/
def stepConfig {b : ℕ} (M : RealTimeTM b) (c : Config M) : Config M × Fin b :=
  let read : Fin M.numTapes → Fin M.alphabetSize := fun i => c.tapes i (c.heads i)
  let res := M.transition c.state read
  let nextState := res.1
  let actions := res.2.1
  let outDigit := res.2.2
  let nextTapes : Fin M.numTapes → ℤ → Fin M.alphabetSize := fun i pos =>
    if pos = c.heads i then (actions i).1 else c.tapes i pos
  let nextHeads : Fin M.numTapes → ℤ := fun i =>
    c.heads i + moveDelta (actions i).2
  (⟨nextState, nextTapes, nextHeads⟩, outDigit)

/-- Configuration of `M` after `n` steps. -/
def runConfig {b : ℕ} (M : RealTimeTM b) : ℕ → Config M
  | 0 => initConfig M
  | n + 1 => (stepConfig M (runConfig M n)).1

/-- The `n`-th base-`b` digit (0-indexed, corresponding to place value `b^{-(n+1)}`)
emitted by `M` at step `n`. -/
def outputDigit {b : ℕ} (M : RealTimeTM b) (n : ℕ) : Fin b :=
  (stepConfig M (runConfig M n)).2

/-- Real number in `[0, 1]` represented by a base-`b` digit sequence
`∑' n, d_n / b^(n + 1)`. For `b ≥ 2`, the series is unconditionally summable. -/
noncomputable def baseExpansion (b : ℕ) (d : ℕ → Fin b) : ℝ :=
  ∑' n : ℕ, ((d n).val : ℝ) / (b : ℝ) ^ (n + 1)

/-- A real number `x ∈ [0, 1)` is real-time computable in base `b` if there exists
a deterministic multitape Turing machine `M` whose emitted base-`b` digit stream
has value `x`. -/
def IsRealTimeComputable (b : ℕ) (x : ℝ) : Prop :=
  ∃ M : RealTimeTM b, baseExpansion b (outputDigit M) = x

/-- Open Problem CS-F-CPLX-0003 (Hartmanis-Stearns conjecture):
For every base `b ≥ 2`, every irrational real-time computable number `x ∈ [0, 1)`
is transcendental over `ℚ`. -/
def OpenProblem : Prop :=
  ∀ b : ℕ, 2 ≤ b →
  ∀ x : ℝ, 0 ≤ x → x < 1 →
  Irrational x →
  IsRealTimeComputable b x →
  Transcendental ℚ x

end Boundless.Curated.CS_F_CPLX_0003
