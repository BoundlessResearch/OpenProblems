import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Open Problem CS-F-CPLX-0193: The Small Set Expansion Hypothesis (SSEH)

## Problem Statement
For a finite `d`-regular undirected graph `G = (V, E)` (`d >= 1`) and a non-empty vertex
subset `S subseteq V`, the normalized edge expansion of `S` is
`Phi(S) = |E(S, V \ S)| / (d * |S|)`.
For parameters `eta > 0` and `delta in (0, 1)`, the promise problem `SSE(eta, delta)` asks
to distinguish between:
- (YES) there exists `S subseteq V` with `|S| = delta * |V|` and `Phi(S) <= eta`, and
- (NO) every `S subseteq V` with `|S| = delta * |V|` satisfies `Phi(S) >= 1 - eta`.

The Small Set Expansion Hypothesis (Raghavendra and Steurer, STOC 2010) asks whether for
every `eta in (0, 1/2)` (equivalently every `eta > 0`) there exists `delta in (0, 1)` such
that `SSE(eta, delta)` is NP-hard (under deterministic polynomial-time Karp reductions from
3-SAT).

## References
- Prasad Raghavendra and David Steurer,
  *Graph Expansion and the Unique Games Conjecture*,
  Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), pp. 755-764.
- Sanjeev Arora, Boaz Barak, and David Steurer,
  *Subexponential Algorithms for Unique Games and Related Problems*,
  Proceedings of the 51st IEEE Symposium on Foundations of Computer Science (FOCS 2010),
  pp. 563-572.
- 2026 status references treating SSEH as open:
  arXiv:2605.25303 (2 -> q norm approximation) and
  arXiv:2611.22531 (inapproximability of L1 -> L2 subspace distortion).
-/

namespace Boundless.Curated.CS_F_CPLX_0193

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

/-- Canonical self-delimiting binary encoding of a `d`-regular graph `(n, d, adj)`. -/
def encodeRegGraph (n d : ℕ) (adj : Fin n → Fin n → Bool) : List Bool :=
  let vertices := List.finRange n
  let adjBits := vertices.flatMap fun u => vertices.map fun v => adj u v
  encodeNat n ++ encodeNat d ++ delimitBits adjBits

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

/-! ### Regular Graphs and Small-Set Expansion -/

/-- `adj` defines a finite loopless undirected `d`-regular graph on `Fin n` with `1 ≤ d`. -/
def isRegularGraph (n d : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  1 ≤ d ∧
  (∀ u : Fin n, adj u u = false) ∧
  (∀ u v : Fin n, adj u v = adj v u) ∧
  (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card = d)

/-- Number of undirected edges crossing the cut `(S, V \ S)` in `(Fin n, adj)`. -/
def cutEdges (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  ∑ u ∈ S, (Finset.univ.filter (fun v => v ∉ S ∧ adj u v = true)).card

/-- `SSE(η, δ)` is NP-hard: there exists a deterministic polynomial-time Karp reduction `M`
mapping every well-formed 3-CNF formula `φ` to a `d`-regular graph `G = (Fin n, adj)` such that:
1. `δ * n` is an exact integer `k` with `1 ≤ k < n` (ensuring non-trivial subsets of measure `δ`
   exist and preventing vacuous soundness),
2. (Completeness) if `φ` is satisfiable, some subset `S` with `|S| = δ * n` has
   normalized edge expansion `Φ(S) = |E(S, V \ S)| / (d * |S|) ≤ η`, and
3. (Soundness) if `φ` is unsatisfiable, every subset `S` with `|S| = δ * n` has
   normalized edge expansion `Φ(S) ≥ 1 - η`. -/
def isNPHardSSE (η δ : ℝ) : Prop :=
  ∃ (M : DetTM) (c p : ℕ),
    ∀ (φ : CNF3), φ.wellFormed →
      let input := encodeCNF3 φ
      ∃ (n d : ℕ) (adj : Fin n → Fin n → Bool),
        1 ≤ n ∧
        isRegularGraph n d adj ∧
        (∃ k : ℕ, 1 ≤ k ∧ k < n ∧ (k : ℝ) = δ * (n : ℝ)) ∧
        M.haltsWithOutputWithin input (c * (input.length + 1) ^ p) (encodeRegGraph n d adj) ∧
        (isSat3CNF φ →
          ∃ S : Finset (Fin n),
            (S.card : ℝ) = δ * (n : ℝ) ∧
            (cutEdges n adj S : ℝ) ≤ η * (d : ℝ) * (S.card : ℝ)) ∧
        (¬ isSat3CNF φ →
          ∀ S : Finset (Fin n),
            (S.card : ℝ) = δ * (n : ℝ) →
            (1 - η) * (d : ℝ) * (S.card : ℝ) ≤ (cutEdges n adj S : ℝ))

/-! ### Open Problem Statement -/

/-- **Open Problem CS-F-CPLX-0193 (Small Set Expansion Hypothesis)**:
For every `η ∈ (0, 1/2)` (the non-overlapping promise regime, mathematically equivalent to
all `η > 0`), there exists `δ ∈ (0, 1)` such that the promise problem `SSE(η, δ)` is NP-hard. -/
def OpenProblem : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 / 2 →
    ∃ (δ : ℝ), 0 < δ ∧ δ < 1 ∧ isNPHardSSE η δ

end Boundless.Curated.CS_F_CPLX_0193
