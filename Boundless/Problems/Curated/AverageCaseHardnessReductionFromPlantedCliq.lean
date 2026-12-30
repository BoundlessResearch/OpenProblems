import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# TC1084: Average-Case Hardness Reduction from Planted Clique to Hypergraphic Planted Clique Detection

Primary sources:
  1. Yuetian Luo and Anru R. Zhang,
     "Open Problem: Average-Case Hardness of Hypergraphic Planted Clique Detection",
     arXiv:2009.05870 (2020; COLT 2020 / *J. Mach. Learn. Res.* / Open Problem).
     URL: https://arxiv.org/abs/2009.05870
  2. "High-Dimensional Statistics: Reflections on Progress and Open Problems" (2026),
     arXiv:2605.05076 (confirming average-case PC-to-HPC equivalence remains open).
     URL: https://arxiv.org/abs/2605.05076

Problem summary:
  For uniformity `d ≥ 3`, `d`-uniform Hypergraphic Planted Clique detection (`HPC`) asks to
  distinguish a uniform Erdős–Rényi `d`-hypergraph `H_d(N, 1/2)` (`nullHyperPMF N d`) from a
  planted-clique `d`-hypergraph `H_d(N, 1/2, κ)` (`plantedHyperPMF N d κ`) where a random
  `κ`-subset `K` has all of its `d`-subsets forced into the edge set. Luo and Zhang (2020)
  pose the open problem of establishing a polynomial-time randomized average-case reduction
  from standard graph Planted Clique (`d = 2`, `k = ⌊n^{1/2 - τ}⌋`) to `d`-uniform HPC
  (`κ = ⌊N^{1/2 - τ'}⌋`) with vanishing total-variation error under both the null and planted
  distributions.
-/

namespace DriveCurated.Batch206.TC1084

/-! ### Standalone One-Tape Deterministic TM and FP Prefix -/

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

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within the time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1)^k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Deterministic polynomial time. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free encoding `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding, no trailing zero (`binary 0 = []`). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- `{⟨x, i⟩ : i < |f x|}`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- `{⟨x, i⟩ : bit i of f x is 1}`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ### Uniform Hypergraph Distributions, Canonical Coding, and TV-Distance Reduction -/

/-- All `d`-element hyperedges over vertex set `Fin N`. -/
def allUEdges (N d : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard d

/-- Probability mass function of the null Erdős–Rényi `d`-uniform hypergraph `H_d(N, 1/2)`. -/
noncomputable def nullHyperPMF (N d : ℕ) (H : Finset (Finset (Fin N))) : ℝ :=
  if H ∈ (allUEdges N d).powerset then (1 / 2 : ℝ) ^ (Nat.choose N d) else 0

/-- Probability mass function of the planted-clique `d`-uniform hypergraph `H_d(N, 1/2, κ)`. -/
noncomputable def plantedHyperPMF (N d κ : ℕ) (H : Finset (Finset (Fin N))) : ℝ :=
  if H ∈ (allUEdges N d).powerset ∧ d ≤ κ ∧ κ ≤ N then
    (1 / (Nat.choose N κ : ℝ)) *
      ∑ K ∈ (Finset.univ : Finset (Fin N)).powersetCard κ,
        if K.powersetCard d ⊆ H then (1 / 2 : ℝ) ^ (Nat.choose N d - Nat.choose κ d) else 0
  else 0

/-- Canonical list of all strictly increasing `k`-tuples over `Fin n`. -/
def allIncTuples : ℕ → (n : ℕ) → List (List (Fin n))
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | k + 1, n + 1 =>
      (allIncTuples (k + 1) n).map (fun l => l.map Fin.castSucc) ++
        (allIncTuples k n).map (fun l => l.map Fin.castSucc ++ [Fin.last n])

/-- Canonical bitstring encoding of a `d`-uniform hypergraph on `Fin N` indexed by
`allIncTuples d N`. -/
def encodeUHyper (N d : ℕ) (H : Finset (Finset (Fin N))) : List Bool :=
  (allIncTuples d N).map fun tup => decide (tup.toFinset ∈ H)

/-- Total decoder from bitstrings back into `(allUEdges N d).powerset`, zipping `bits` against
`allIncTuples d N`. -/
def decodeUHyper (N d : ℕ) (bits : List Bool) : Finset (Finset (Fin N)) :=
  (((allIncTuples d N).zip bits).filterMap fun p =>
    if p.2 then some p.1.toFinset else none).toFinset ∩ allUEdges N d

/-- Pushforward distribution on `d`-uniform `N`-vertex hypergraphs induced by running a
deterministic polynomial-time reduction `red` on a graph `G` paired with `F` uniform coin bits. -/
noncomputable def pushforwardGraphToHyper (red : List Bool → List Bool) (n F N d : ℕ)
    (P : Finset (Finset (Fin n)) → ℝ) (H' : Finset (Finset (Fin N))) : ℝ :=
  ∑ G ∈ (allUEdges n 2).powerset, ∑ coins : Fin F → Bool,
    P G * ((1 / 2 : ℝ) ^ F) *
      (if decodeUHyper N d (red (pair (encodeUHyper n 2 G) ((List.finRange F).map coins))) = H'
       then (1 : ℝ) else 0)

/-- Total variation distance `(1/2) ∑ |P(H) - Q(H)|` between distributions on `d`-uniform
hypergraphs on `Fin N`. -/
noncomputable def tvDistHyper (N d : ℕ) (P Q : Finset (Finset (Fin N)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ H ∈ (allUEdges N d).powerset, |P H - Q H|

/--
**Open Problem (Luo and Zhang, 2020, arXiv:2009.05870; 2026 survey arXiv:2605.05076)**:
For every uniformity `d ≥ 3` and target exponent slack `τ' ∈ (0, 1/2)`, there exist `τ ∈ (0, 1/2)`,
polynomially bounded target size `N(n) ≥ n` and coin count `F(n)`, and a polynomial-time
reduction `red ∈ FP` mapping `n`-vertex graphs with planted clique size `k = ⌊n^{1/2 - τ}⌋`
to `N(n)`-vertex `d`-uniform hypergraphs with planted clique size `κ = ⌊N(n)^{1/2 - τ'}⌋`
such that the pushforwards of both the null and planted distributions converge in total variation
distance to `nullHyperPMF (N n) d` and `plantedHyperPMF (N n) d κ`.
-/
def PlantedCliqueToHypergraphAverageCaseReduction : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∀ τ' : ℝ, 0 < τ' → τ' < 1 / 2 →
      ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
        ∃ (N F : ℕ → ℕ) (cN kN cF kF : ℕ) (red : List Bool → List Bool),
          FP red ∧
          (∀ n, n ≤ N n ∧ N n ≤ polyBound cN kN n ∧ F n ≤ polyBound cF kF n) ∧
          ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
            let k := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2 - τ))
            let κ := Nat.floor ((N n : ℝ) ^ ((1 : ℝ) / 2 - τ'))
            d ≤ κ ∧ 2 ≤ k ∧
            tvDistHyper (N n) d
              (pushforwardGraphToHyper red n (F n) (N n) d (nullHyperPMF n 2))
              (nullHyperPMF (N n) d) < ε ∧
            tvDistHyper (N n) d
              (pushforwardGraphToHyper red n (F n) (N n) d (plantedHyperPMF n 2 k))
              (plantedHyperPMF (N n) d κ) < ε

/-! ### Sanity Theorems -/

/-- Sanity check 1: total variation distance from a distribution to itself is `0`. -/
theorem tvDistHyper_self (N d : ℕ) (P : Finset (Finset (Fin N)) → ℝ) :
    tvDistHyper N d P P = 0 := by
  unfold tvDistHyper
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]

/-- Sanity check 2: total variation distance is always nonnegative. -/
theorem tvDistHyper_nonneg (N d : ℕ) (P Q : Finset (Finset (Fin N)) → ℝ) :
    0 ≤ tvDistHyper N d P Q := by
  unfold tvDistHyper
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Sanity check 3: total variation distance is symmetric. -/
theorem tvDistHyper_symm (N d : ℕ) (P Q : Finset (Finset (Fin N)) → ℝ) :
    tvDistHyper N d P Q = tvDistHyper N d Q P := by
  unfold tvDistHyper
  congr 1
  exact Finset.sum_congr rfl fun H _ => abs_sub_comm (P H) (Q H)

/-- Sanity check 4: the null hypergraph PMF is everywhere nonnegative. -/
theorem nullHyperPMF_nonneg (N d : ℕ) (H : Finset (Finset (Fin N))) :
    0 ≤ nullHyperPMF N d H := by
  unfold nullHyperPMF
  split_ifs
  · exact pow_nonneg (by norm_num) _
  · exact le_rfl

end DriveCurated.Batch206.TC1084
