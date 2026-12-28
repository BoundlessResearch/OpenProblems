import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# TC1083: Linear-Vertex Kernel for Packing r-Stars into Arbitrary Graphs (r ≥ 2)

Primary source:
  Florian Barbero, Gregory Gutin, Mark Jones, Bin Sheng, and Anders Yeo,
  "Linear-Vertex Kernel for the Problem of Packing r-Stars into a Graph without Long Induced Paths",
  arXiv:1510.03564 (2015), Section 1 & Section 5.
  URL: https://arxiv.org/abs/1510.03564

Problem summary:
  For fixed `r ≥ 2`, the `r`-star packing problem asks, given a finite simple graph `G` and
  an integer `k ≥ 1`, whether `G` contains `k` pairwise vertex-disjoint copies of `K_{1, r}`
  (an `(r + 1)`-element vertex subset with a center adjacent to all `r` leaves).
  Barbero et al. (2015) construct an `O(k)`-vertex polynomial-time kernel when `G` has no long
  induced paths (and note that an `O(k)`-vertex kernel is already known on arbitrary graphs for
  `r = 2`), and conjecture that a linear-vertex kernel of size `C_r * k` exists for arbitrary
  graphs for every fixed `r ≥ 2`.
-/

namespace DriveCurated.Batch206.TC1083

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

/-! ### Graph Representation, r-Star Packing, and Linear-Vertex Kernel -/

/-- Decidable symmetric loopless adjacency-matrix graph on `Fin n`. -/
structure BoolGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

/-- Coerce a `BoolGraph n` to a Mathlib `SimpleGraph (Fin n)`. -/
def BoolGraph.toSimpleGraph {n : ℕ} (G : BoolGraph n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun v h => by rw [G.loopless] at h; cases h⟩

/-- Canonical binary encoding of an `r`-star packing instance `(n, G, k)`. -/
def encodeStarPackingInst (n : ℕ) (G : BoolGraph n) (k : ℕ) : List Bool :=
  pair (encodeNat n)
    (pair (binary k)
      ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => G.adj i j))

/-- A vertex subset `U` of cardinality `r + 1` induces a spanning `r`-star `K_{1, r}` in `G`
when some center `c ∈ U` is adjacent in `G` to every other vertex `v ∈ U \ {c}`. -/
def IsRStarSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (U : Finset (Fin n)) : Prop :=
  U.card = r + 1 ∧ ∃ c ∈ U, ∀ v ∈ U, v ≠ c → G.Adj c v

/-- `G` contains `k` pairwise vertex-disjoint copies of `K_{1, r}`. -/
def HasRStarPacking {n : ℕ} (G : SimpleGraph (Fin n)) (r k : ℕ) : Prop :=
  ∃ S : Fin k → Finset (Fin n),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ ∀ i, IsRStarSubgraph G r (S i)

/--
**Open Problem (Barbero, Gutin, Jones, Sheng, and Yeo, 2015, arXiv:1510.03564)**:
For every fixed `r ≥ 2`, there exists a constant `C ≥ 1` and a polynomial-time function
`K ∈ FP` mapping every graph instance `(G, k)` (`k ≥ 1`) to an equivalent instance `(G', k')`
with `n' ≤ C * k` vertices and `k' ≤ C * k`.
-/
def LinearVertexKernelForRStarPacking : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∃ (C : ℕ) (K : List Bool → List Bool),
      1 ≤ C ∧ FP K ∧
      ∀ (n : ℕ) (G : BoolGraph n) (k : ℕ), 1 ≤ k →
        ∃ (n' : ℕ) (G' : BoolGraph n') (k' : ℕ),
          K (encodeStarPackingInst n G k) = encodeStarPackingInst n' G' k' ∧
          n' ≤ C * k ∧ k' ≤ C * k ∧
          (HasRStarPacking G.toSimpleGraph r k ↔ HasRStarPacking G'.toSimpleGraph r k')

/-! ### Sanity Theorems -/

/-- Sanity check 1: every graph trivially has a `0`-packing of `r`-stars. -/
theorem hasRStarPacking_zero {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    HasRStarPacking G r 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Sanity check 2: a packing of `k` vertex-disjoint `r`-stars uses `k * (r + 1) ≤ n` vertices. -/
theorem hasRStarPacking_card_le {n r k : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasRStarPacking G r k) : k * (r + 1) ≤ n := by
  rcases h with ⟨S, hdisj, hstar⟩
  have hpair : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S :=
    fun i _ j _ hij => hdisj i j hij
  have hunion : ((Finset.univ : Finset (Fin k)).biUnion S).card =
      ∑ i : Fin k, (S i).card :=
    Finset.card_biUnion hpair
  have hsum : ∑ i : Fin k, (S i).card = k * (r + 1) := by
    calc
      ∑ i : Fin k, (S i).card = (Finset.univ : Finset (Fin k)).card * (r + 1) :=
        Finset.sum_const_nat fun i _ => (hstar i).1
      _ = k * (r + 1) := by rw [Finset.card_univ, Fintype.card_fin]
  calc
    k * (r + 1) = ((Finset.univ : Finset (Fin k)).biUnion S).card :=
      (hunion.trans hsum).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- Sanity check 3: the canonical instance encoding is always nonempty (`0 < length`). -/
theorem encodeStarPackingInst_length_nonneg (n : ℕ) (G : BoolGraph n) (k : ℕ) :
    0 < (encodeStarPackingInst n G k).length := by
  unfold encodeStarPackingInst pair encodeNat
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Sanity check 4: the empty vertex set never induces an `r`-star subgraph. -/
theorem isRStarSubgraph_empty {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    ¬ IsRStarSubgraph G r ∅ := by
  rintro ⟨hc, _⟩
  simp at hc

end DriveCurated.Batch206.TC1083
