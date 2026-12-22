import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-CPLX-0004: The Sliding Scale Conjecture

## Problem Statement
Bellare, Goldwasser, Lund, and Russell (1993) conjectured that NP has probabilistically
checkable proof (PCP) systems with `O(log n)` randomness, a constant number `q` of queries
to a proof over a polynomial-size alphabet, perfect completeness, and inverse-polynomial
soundness error `n^{-c}` for every constant `c > 0`.

Equivalently (in the standard constraint satisfaction problem formulation of PCPs), there
exists a constant arity `q >= 1` such that for every integer `c >= 1`, there is a
deterministic polynomial-time Karp reduction from 3-SAT to `q`-ary CSPs over polynomial-size
alphabets with perfect completeness (`val = 1`) and soundness error at most `(N + 1)^{-c}`
(where `N` is the input bit-length).

## References
- Mihir Bellare, Shafi Goldwasser, Carsten Lund, and Alexander Russell,
  *Efficient Probabilistically Checkable Proofs and Applications to Approximations*,
  Proceedings of the 25th ACM Symposium on Theory of Computing (STOC 1993), pp. 294-304.
- Irit Dinur, Prahladh Harsha, and Guy Kindler,
  *Polynomially Low Error PCPs with polyloglog n Queries via Modular Composition*,
  Proceedings of the 47th ACM Symposium on Theory of Computing (STOC 2015), arXiv:1505.06362.
- Vahid R. Asadi, Atsuya Hasegawa, and François Le Gall,
  *Multi-Prover Interactive Proof Systems with Leakage*,
  MFCS 2026 (LIPIcs, 10.4230/LIPIcs.MFCS.2026.60), arXiv:2605.09872 (2026; treats the
  Sliding Scale Conjecture as open).
-/

namespace Boundless.Curated.CS_F_CPLX_0004

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-! ### 3-SAT Instances and Encoding -/

/-- A literal over variables indexed by `ℕ`: `(var, isNegated)`. -/
structure Literal where
  var : ℕ
  neg : Bool

/-- A 3-CNF clause consisting of three literals. -/
structure Clause3 where
  l1 : Literal
  l2 : Literal
  l3 : Literal

/-- A 3-CNF formula with `numVars` variables (`0, ..., numVars - 1`) and a list of clauses. -/
structure CNF3 where
  numVars : ℕ
  clauses : List Clause3

/-- Well-formedness: every literal variable index is strictly less than `numVars`. -/
def CNF3.wellFormed (φ : CNF3) : Prop :=
  ∀ cl ∈ φ.clauses,
    cl.l1.var < φ.numVars ∧ cl.l2.var < φ.numVars ∧ cl.l3.var < φ.numVars

/-- Evaluation of a literal under a Boolean assignment. -/
def evalLiteral (a : ℕ → Bool) (l : Literal) : Bool :=
  if l.neg then !(a l.var) else a l.var

/-- Evaluation of a 3-CNF clause under a Boolean assignment. -/
def evalClause3 (a : ℕ → Bool) (cl : Clause3) : Bool :=
  evalLiteral a cl.l1 || evalLiteral a cl.l2 || evalLiteral a cl.l3

/-- Satisfiability of a 3-CNF formula. -/
def isSat3CNF (φ : CNF3) : Prop :=
  ∃ a : ℕ → Bool, ∀ cl ∈ φ.clauses, evalClause3 a cl = true

/-- Canonical self-delimiting binary encoding of a literal. -/
def encodeLiteral (l : Literal) : List Bool :=
  l.neg :: encodeNat l.var

/-- Canonical self-delimiting binary encoding of a 3-CNF clause. -/
def encodeClause3 (cl : Clause3) : List Bool :=
  encodeLiteral cl.l1 ++ encodeLiteral cl.l2 ++ encodeLiteral cl.l3

/-- Canonical self-delimiting binary encoding of a 3-CNF formula. -/
def encodeCNF3 (φ : CNF3) : List Bool :=
  encodeNat φ.numVars ++ encodeNat φ.clauses.length ++ φ.clauses.flatMap encodeClause3

/-! ### Constant-Arity CSP Instances (Equivalent to O(log n)-Randomness q-Query PCPs) -/

/-- A `q`-ary constraint over `numVars` variables taking values in `Fin alphabetSize`,
specified by a `q`-tuple of queried variable indices and the explicit list of accepted
`q`-tuples of alphabet symbols. -/
structure Constraint (q numVars alphabetSize : ℕ) where
  vars : Fin q → Fin numVars
  accepted : List (Fin q → Fin alphabetSize)

/-- A `q`-ary CSP instance over `Fin alphabetSize`. -/
structure CSPInstance (q : ℕ) where
  numVars : ℕ
  alphabetSize : ℕ
  constraints : List (Constraint q numVars alphabetSize)

/-- Evaluates whether assignment `σ` satisfies constraint `C`. -/
def evalConstraint (q numVars alphabetSize : ℕ)
    (σ : Fin numVars → Fin alphabetSize)
    (C : Constraint q numVars alphabetSize) : Bool :=
  C.accepted.any fun t =>
    (List.finRange q).all fun j => decide (σ (C.vars j) = t j)

/-- Number of constraints satisfied by assignment `σ` in CSP instance `I`. -/
def satisfiedCount (q : ℕ) (I : CSPInstance q)
    (σ : Fin I.numVars → Fin I.alphabetSize) : ℕ :=
  (I.constraints.filter fun C => evalConstraint q I.numVars I.alphabetSize σ C).length

/-- Canonical self-delimiting binary encoding of a `q`-tuple of natural numbers. -/
def encodeFinTuple (q m : ℕ) (f : Fin q → Fin m) : List Bool :=
  (List.finRange q).flatMap fun j => encodeNat (f j).val

/-- Canonical self-delimiting binary encoding of a `q`-ary constraint. -/
def encodeConstraint (q numVars alphabetSize : ℕ)
    (C : Constraint q numVars alphabetSize) : List Bool :=
  encodeFinTuple q numVars C.vars ++
  encodeNat C.accepted.length ++
  C.accepted.flatMap (encodeFinTuple q alphabetSize)

/-- Canonical self-delimiting binary encoding of a `q`-ary CSP instance. -/
def encodeCSPInstance (q : ℕ) (I : CSPInstance q) : List Bool :=
  encodeNat I.numVars ++
  encodeNat I.alphabetSize ++
  encodeNat I.constraints.length ++
  I.constraints.flatMap (encodeConstraint q I.numVars I.alphabetSize)

/-! ### Deterministic Single-Tape Turing Machine Model -/

/-- Head movement direction for a single-tape Turing machine. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic single-tape Turing machine over the ternary tape alphabet
`Fin 3` (`0` = blank, `1` = `false`, `2` = `true`), with `numStates` states,
initial state `0`, and halting state `1` (requiring `2 ≤ numStates`). -/
structure DetTM where
  numStates : ℕ
  two_le : 2 ≤ numStates
  transition : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Dir

/-- Machine configuration: control state, tape function `ℤ → Fin 3`, and head position. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  tape : ℤ → Fin 3
  head : ℤ

/-- Initial configuration with input bits written on cells `0, 1, ..., input.length - 1`. -/
def DetTM.initConfig (M : DetTM) (input : List Bool) : TMConfig M where
  state := ⟨0, lt_of_lt_of_le (by decide) M.two_le⟩
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < input.length then
      if input[i.toNat]'h.2 then 2 else 1
    else 0
  head := 0

/-- Single transition step (halts once in state `1`). -/
def DetTM.step (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.val = 1 then cfg
  else
    let (q', sym', dir) := M.transition cfg.state (cfg.tape cfg.head)
    let tape' := fun i => if i = cfg.head then sym' else cfg.tape i
    let head' := match dir with
      | Dir.left => cfg.head - 1
      | Dir.stay => cfg.head
      | Dir.right => cfg.head + 1
    ⟨q', tape', head'⟩

/-- Configuration after `t` steps. -/
def DetTM.run (M : DetTM) (input : List Bool) : ℕ → TMConfig M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Predicate stating that `M` halts on `input` within `bound` steps and leaves
the exact bitstring `out` on cells `0, ..., out.length - 1` followed by a blank cell. -/
def DetTM.haltsWithOutputWithin (M : DetTM) (input : List Bool) (bound : ℕ)
    (out : List Bool) : Prop :=
  let cfg := M.run input bound
  cfg.state.val = 1 ∧
  (∀ (i : ℕ) (h : i < out.length),
    cfg.tape (i : ℤ) = if out[i]'h then 2 else 1) ∧
  cfg.tape (out.length : ℤ) = 0

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-CPLX-0004 (The Sliding Scale Conjecture)**:
There exists a constant query arity `q ≥ 1` such that for every integer exponent `c ≥ 1`,
there is a deterministic polynomial-time Karp reduction mapping every well-formed 3-CNF
formula `φ` (of encoded bit-length `N - 1`) to a non-empty `q`-ary CSP instance `I` with
polynomially many variables (`1 ≤ I.numVars ≤ vC * N ^ vD`) and a polynomial-size alphabet
(`1 ≤ I.alphabetSize ≤ aC * N ^ aD`) with:
- **Perfect completeness**: if `φ` is satisfiable, some assignment satisfies all constraints;
- **Inverse-polynomial soundness**: if `φ` is unsatisfiable, every assignment satisfies at
  most a `1 / N ^ c` fraction of the constraints. -/
def OpenProblem : Prop :=
  ∃ (q : ℕ), 1 ≤ q ∧
    ∀ (c : ℕ), 1 ≤ c →
      ∃ (M : DetTM) (tC tD vC vD aC aD : ℕ),
        ∀ (φ : CNF3), φ.wellFormed →
          let input := encodeCNF3 φ
          let N := input.length + 1
          ∃ (I : CSPInstance q),
            1 ≤ I.numVars ∧
            I.numVars ≤ vC * N ^ vD ∧
            1 ≤ I.alphabetSize ∧
            I.alphabetSize ≤ aC * N ^ aD ∧
            1 ≤ I.constraints.length ∧
            M.haltsWithOutputWithin input (tC * N ^ tD) (encodeCSPInstance q I) ∧
            (isSat3CNF φ →
              ∃ (σ : Fin I.numVars → Fin I.alphabetSize),
                satisfiedCount q I σ = I.constraints.length) ∧
            (¬ isSat3CNF φ →
              ∀ (σ : Fin I.numVars → Fin I.alphabetSize),
                (satisfiedCount q I σ : ℝ) * ((N : ℝ) ^ c) ≤ (I.constraints.length : ℝ))

end Boundless.Curated.CS_F_CPLX_0004
