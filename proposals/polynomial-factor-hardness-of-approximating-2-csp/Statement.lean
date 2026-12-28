import Mathlib.Data.Nat.Notation

/-!
# TC1096: Polynomial-Factor Hardness of Approximating 2-CSPs in |Sigma| * |V|

Primary source:
  Irit Dinur and Pasin Manurangsi,
  "ETH-Hardness of Approximating 2-CSPs and Directed Steiner Network",
  arXiv:1805.03867v1 [cs.CC] (ITCS 2018).
  URL: https://arxiv.org/abs/1805.03867

Verbatim open quote:
  "One such problem is whether it is hard to approximate 2-CSPs to within a polynomial factor
  of |\Sigma| |V|."

Formalization notes:
  - Self-contained complexity-theoretic machine prefix (`Language`, deterministic/nondeterministic
    one-tape Turing machines, `P`, `NP`, `FP`) matching `Common/MachineModel.lean`.
  - `TwoCSPInstance` models a 2-CSP over `numVars` variables (`Fin numVars`), alphabet size
    `alphabetSize` (`Fin alphabetSize`), and binary constraints `(u, v, rel)`.
  - `encodeTwoCSP` canonically serializes `numVars`, `alphabetSize`, `constraints.length`, and
    the full `(u, v, alphabetSize × alphabetSize truth table)` of every constraint as a
    prefix-free Boolean string.
  - `decodeTwoCSPAssignment` deterministically decodes an `FP` algorithm's output bitstring into
    an assignment `Fin numVars → Fin alphabetSize` via `splitUnaryNat` modulo `alphabetSize`.
  - `TwoCSPPolyFactorHardnessConjecture` states that for some integer exponent `d ≥ 1`, any
    polynomial-time `FP` algorithm approximating 2-CSP within factor `O((|V| * |Σ|)^(1 / d))`
    collapses `NP` to `P`. (This is the `q = 2` arity specialization of the Sliding Scale
    Conjecture `CS-F-CPLX-0004`.)
  - Sanity theorems `satisfiedCount_le_length`, `satisfiedCount_nil`, `encodeTwoCSP_length_ge`,
    and `splitUnaryNat_encodeNat` verify structural correctness and encoding injectivity basics.
-/

namespace DriveCurated.Batch209.TC1096

/-! ### Standalone Turing-Machine Complexity Prefix -/

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state, and move. -/
inductive Instruction (q : ℕ) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : ℕ} (m : Table q) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ x,
    L x ↔ ∃ choices : ℕ → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free natural encoding `1^k 0`. -/
def encodeNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding without trailing zeros. -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Language `{⟨x, i⟩ : i < |f x|}`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- Language `{⟨x, i⟩ : bit i of f x is true}`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ### 2-CSP Instances, Canonical Encoding, and Polynomial-Factor Approximation -/

/-- A binary 2-CSP constraint on variables `u, v : Fin numVars` with Boolean relation matrix
`rel : Fin alphabetSize → Fin alphabetSize → Bool`. -/
structure TwoCSPConstraint (numVars alphabetSize : ℕ) where
  u : Fin numVars
  v : Fin numVars
  rel : Fin alphabetSize → Fin alphabetSize → Bool

/-- A 2-ary Constraint Satisfaction Problem instance over `numVars` variables and alphabet size
`alphabetSize`. -/
structure TwoCSPInstance where
  numVars : ℕ
  alphabetSize : ℕ
  constraints : List (TwoCSPConstraint numVars alphabetSize)

/-- Number of constraints in `inst` satisfied by assignment `σ`. -/
def satisfiedCount (inst : TwoCSPInstance)
    (σ : Fin inst.numVars → Fin inst.alphabetSize) : ℕ :=
  (inst.constraints.filter (fun c => c.rel (σ c.u) (σ c.v))).length

/-- Canonical prefix-free encoding of a single binary constraint `(u, v, rel)` including its full
`alphabetSize × alphabetSize` truth table. -/
def encodeConstraint {numVars alphabetSize : ℕ}
    (c : TwoCSPConstraint numVars alphabetSize) : List Bool :=
  encodeNat c.u.val ++
  encodeNat c.v.val ++
  (List.finRange alphabetSize).flatMap fun a =>
    (List.finRange alphabetSize).map fun b => c.rel a b

/-- Canonical Boolean string encoding of a `TwoCSPInstance`, serializing `numVars`,
`alphabetSize`, `constraints.length`, and every constraint with its full relation table. -/
def encodeTwoCSP (inst : TwoCSPInstance) : List Bool :=
  encodeNat inst.numVars ++
  encodeNat inst.alphabetSize ++
  encodeNat inst.constraints.length ++
  inst.constraints.flatMap encodeConstraint

/-- Tail-recursive splitter parsing a prefix unary natural `1^k 0` from a bitstring. -/
def splitUnaryNatAux (acc : ℕ) : List Bool → ℕ × List Bool
  | [] => (acc, [])
  | true :: rest => splitUnaryNatAux (acc + 1) rest
  | false :: rest => (acc, rest)

/-- Split the leading unary-encoded natural number and return the remaining bits. -/
def splitUnaryNat (bits : List Bool) : ℕ × List Bool :=
  splitUnaryNatAux 0 bits

/-- Parse up to `n` unary-encoded natural numbers from a bitstring. -/
def decodeUnaryList : ℕ → List Bool → List ℕ
  | 0, _ => []
  | n + 1, bits =>
      let p := splitUnaryNat bits
      p.1 :: decodeUnaryList n p.2

/-- Total computable decoder extracting a variable assignment `Fin numVars → Fin alphabetSize`
from an `FP` output bitstring. -/
def decodeTwoCSPAssignment (numVars alphabetSize : ℕ) (hα : 1 ≤ alphabetSize)
    (bits : List Bool) : Fin numVars → Fin alphabetSize :=
  let vals := decodeUnaryList numVars bits
  fun i => ⟨vals.getD i.val 0 % alphabetSize, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hα)⟩

/-- Polynomial-time (`FP`) approximation of 2-CSP within factor `(C * |V| * |Σ|)^(1 / d)`
(written division-free as `opt ^ d ≤ C * (|V| * |Σ|) * alg ^ d`). -/
def HasFPPolyFactorTwoCSPApprox (d : ℕ) : Prop :=
  ∃ (C : ℕ) (alg : List Bool → List Bool),
    1 ≤ C ∧ FP alg ∧
    ∀ (inst : TwoCSPInstance) (_hV : 1 ≤ inst.numVars) (hAlpha : 1 ≤ inst.alphabetSize),
      let σ_alg :=
        decodeTwoCSPAssignment inst.numVars inst.alphabetSize hAlpha (alg (encodeTwoCSP inst))
      ∀ σ_opt : Fin inst.numVars → Fin inst.alphabetSize,
        (satisfiedCount inst σ_opt) ^ d ≤
          C * (inst.numVars * inst.alphabetSize) * (satisfiedCount inst σ_alg) ^ d

/--
**Dinur–Manurangsi 2-CSP Polynomial-Factor Hardness Conjecture** (`arXiv:1805.03867`, ITCS 2018;
`q = 2` special case of the Sliding Scale Conjecture):
There exists a constant exponent `d ≥ 1` such that approximating 2-CSPs in polynomial time
(`FP`) within factor `O((|V| * |Σ|)^(1 / d))` collapses `NP` to `P`.
-/
def TwoCSPPolyFactorHardnessConjecture : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ (HasFPPolyFactorTwoCSPApprox d → ∀ L : Language, NP L → P L)

/-! ### Sanity Theorems -/

/-- Sanity check 1: the satisfied constraint count never exceeds the number of constraints. -/
theorem satisfiedCount_le_length (inst : TwoCSPInstance)
    (σ : Fin inst.numVars → Fin inst.alphabetSize) :
    satisfiedCount inst σ ≤ inst.constraints.length :=
  List.length_filter_le _ _

/-- Sanity check 2: an empty constraint list has zero satisfied constraints. -/
theorem satisfiedCount_nil (n α : ℕ) (σ : Fin n → Fin α) :
    satisfiedCount ⟨n, α, []⟩ σ = 0 :=
  rfl

/-- Sanity check 3: `encodeTwoCSP` encodes at least `numVars + alphabetSize + constraints.length + 3` bits. -/
theorem encodeTwoCSP_length_ge (inst : TwoCSPInstance) :
    inst.numVars + inst.alphabetSize + inst.constraints.length + 3 ≤
      (encodeTwoCSP inst).length := by
  simp only [encodeTwoCSP, encodeNat, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem splitUnaryNatAux_append (a k : ℕ) (rest : List Bool) :
    splitUnaryNatAux a (List.replicate k true ++ false :: rest) = (a + k, rest) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      change splitUnaryNatAux (a + 1) (List.replicate k true ++ false :: rest) = (a + (k + 1), rest)
      rw [ih (a + 1), Nat.add_assoc, Nat.add_comm 1 k]

/-- Sanity check 4: `splitUnaryNat` exactly inverts prefix-free unary encoding `encodeNat`. -/
theorem splitUnaryNat_encodeNat (k : ℕ) (rest : List Bool) :
    splitUnaryNat (encodeNat k ++ rest) = (k, rest) := by
  change splitUnaryNatAux 0 ((List.replicate k true ++ [false]) ++ rest) = (k, rest)
  rw [List.append_assoc]
  change splitUnaryNatAux 0 (List.replicate k true ++ false :: rest) = (k, rest)
  rw [splitUnaryNatAux_append, Nat.zero_add]

end DriveCurated.Batch209.TC1096
