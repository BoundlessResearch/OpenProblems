import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators

/-!
# AS1573: Single-Exponential Succinctness of Translating Rational Max-AC-GNNs to Modal Logic

Primary source:
Antti Kuusisto and Carsten Lutz,
"Where Modal Logic Meets Machine Learning: Graph Neural Networks",
arXiv:2612.02011v1 (December 1, 2026; to appear in Contemporary Modal Logic, 2027),
https://arxiv.org/html/2612.02011v1
Section 2 (GNN and AC-GNN definitions), Section 3.2 (Modal Logic ML),
Section 4.1 (Theorem 8: ML = Max-AC-GNN with (t)ReLU activation),
and Section 6.1 (Lemma 39, Theorem 41, and the single-exponential succinctness conjecture).

## Mathematical Context and Open Gap
By Theorem 8 of Kuusisto and Lutz (2026), vertex classifiers definable by rational-weight
max-aggregation aggregate-combine graph neural networks (`max-AC-GNN`s) with ReLU activation
have the exact same uniform expressive power on finite labeled directed graphs as basic
modal logic `ML`. While the forward translation `ML -> max-AC-GNN` in Theorem 8 is polynomial
in formula size, the reverse translation `max-AC-GNN -> ML` via characteristic formulas of
depth-`L` bisimulation classes incurs a non-elementary blowup.

On the other hand, Lemma 39 proves that every rational coordinate computed by a `max-AC-GNN`
`N` of binary encoding size `||N||` across all finite input graphs has binary bit-length
`O(||N||^2)`, yielding a PSpace-complete emptiness procedure (Theorem 41). In Section 6.1,
Kuusisto and Lutz conjecture that:
1. Every rational `max-AC-GNN` `N` with ReLU activation admits an equivalent `ML` formula
   `phi` whose number of distinct subformulas is at most single-exponential in `||N||`, i.e.
   `|sub(phi)| <= 2^(c_1 * ||N||)`.
2. A single-exponential blowup cannot be avoided even when formula size is measured by the
   number of distinct subformulas `|sub(phi)|` (DAG size), i.e., there exists `c_2 >= 1` and
   arbitrarily large `max-AC-GNN`s `N` such that every equivalent `ML` formula `phi` satisfies
   `2^(||N||) <= |sub(phi)|^(c_2)` (equivalently `|sub(phi)| >= 2^(||N|| / c_2)`).
-/

namespace AS1573

open scoped BigOperators

/-- A finite `Pi`-labeled directed graph (Kripke structure) over `p` propositional labels
`Fin p`, with vertex set `Fin numVerts`. -/
structure LabeledGraph (p : ℕ) where
  numVerts : ℕ
  edge : Fin numVerts → Fin numVerts → Bool
  label : Fin numVerts → Fin p → Bool

/-- Syntax of basic modal logic `ML` over `p` propositional letters `Fin p`. -/
inductive MLFormula (p : ℕ) where
  | atom (i : Fin p)
  | neg (φ : MLFormula p)
  | and (φ ψ : MLFormula p)
  | diamond (φ : MLFormula p)
  deriving DecidableEq

/-- Semantics of `ML` on a pointed `Pi`-labeled directed graph `(G, v)`. -/
def evalML {p : ℕ} : MLFormula p → (G : LabeledGraph p) → Fin G.numVerts → Bool
  | .atom i, G, v => G.label v i
  | .neg φ, G, v => !(evalML φ G v)
  | .and φ ψ, G, v => evalML φ G v && evalML ψ G v
  | .diamond φ, G, v =>
      decide ((Finset.univ.filter (fun u : Fin G.numVerts =>
        G.edge v u = true ∧ evalML φ G u = true)).Nonempty)

/-- The finite set of all distinct subformulas of an `ML` formula. -/
def subformulas {p : ℕ} : MLFormula p → Finset (MLFormula p)
  | .atom i => {.atom i}
  | .neg φ => insert (.neg φ) (subformulas φ)
  | .and φ ψ => insert (.and φ ψ) (subformulas φ ∪ subformulas ψ)
  | .diamond φ => insert (.diamond φ) (subformulas φ)

/-- Formula size measured as the number of distinct subformulas (DAG size). -/
def subformulaCount {p : ℕ} (φ : MLFormula p) : ℕ :=
  (subformulas φ).card

/-- Comparison operator for the GNN threshold classifier `x_i ~ c` (`<, <=, >, >=`). -/
inductive ThreshOp where
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq

/-- Evaluation of a rational threshold comparison. -/
def evalThreshOp : ThreshOp → ℚ → ℚ → Bool
  | .lt, x, c => decide (x < c)
  | .le, x, c => decide (x ≤ c)
  | .gt, x, c => decide (x > c)
  | .ge, x, c => decide (x ≥ c)

/-- Rational ReLU activation `ReLU(x) = max(0, x)`. -/
def reluQ (x : ℚ) : ℚ :=
  max 0 x

/-- Component-wise max aggregation over out-neighbors of `v`, defined to be `0` when `v`
has no out-neighbors (Kuusisto and Lutz 2026, Section 2). -/
def maxAgg {V d : ℕ} (edge : Fin V → Fin V → Bool)
    (emb : Fin V → Fin d → ℚ) (v : Fin V) (c : Fin d) : ℚ :=
  let outs := Finset.univ.filter (fun u : Fin V => edge v u = true)
  if h : outs.Nonempty then
    outs.sup' h (fun u => emb u c)
  else
    0

/-- A rational-weight `max-AC-GNN` with ReLU activation and threshold vertex classification
(Section 2 and Section 6.1). Combination functions have the canonical single-layer affine
form `com_l(x, y) = ReLU(x * C_l + y * A_l + b_l)`. -/
structure MaxACGNN (p : ℕ) where
  numLayers : ℕ
  dims : Fin (numLayers + 1) → ℕ
  hInput : dims 0 = p
  hOutputPos : 0 < dims (Fin.last numLayers)
  weightC : ∀ (l : Fin numLayers), Fin (dims l.castSucc) → Fin (dims l.succ) → ℚ
  weightA : ∀ (l : Fin numLayers), Fin (dims l.castSucc) → Fin (dims l.succ) → ℚ
  bias : ∀ (l : Fin numLayers), Fin (dims l.succ) → ℚ
  clsIdx : Fin (dims (Fin.last numLayers))
  clsOp : ThreshOp
  clsThresh : ℚ

/-- Layer-by-layer forward pass computing the rational embedding of every vertex at layer `k`. -/
def evalEmbeddings {p : ℕ} (N : MaxACGNN p) (G : LabeledGraph p) :
    ∀ (k : ℕ) (hk : k ≤ N.numLayers),
      Fin G.numVerts → Fin (N.dims ⟨k, Nat.lt_succ_of_le hk⟩) → ℚ
  | 0, _, v, c =>
      if G.label v (Fin.cast N.hInput c) then 1 else 0
  | k + 1, hk, v, j =>
      let prev := evalEmbeddings N G k (Nat.le_of_succ_le hk)
      let l : Fin N.numLayers := ⟨k, hk⟩
      let selfPart : ℚ := ∑ i : Fin (N.dims l.castSucc), prev v i * N.weightC l i j
      let aggPart : ℚ := ∑ i : Fin (N.dims l.castSucc),
        maxAgg G.edge prev v i * N.weightA l i j
      reluQ (selfPart + aggPart + N.bias l j)

/-- Vertex acceptance predicate of a `max-AC-GNN` on a pointed labeled graph `(G, v)`. -/
def acceptsGNN {p : ℕ} (N : MaxACGNN p) (G : LabeledGraph p) (v : Fin G.numVerts) : Bool :=
  evalThreshOp N.clsOp
    (evalEmbeddings N G N.numLayers le_rfl v N.clsIdx)
    N.clsThresh

/-- Binary bit-length of a natural number (`floor(log2 n) + 1`, with `0` taking 1 bit). -/
def natBitLen (n : ℕ) : ℕ :=
  Nat.log2 n + 1

/-- Binary bit-length of a rational number (sign bit plus binary numerator and denominator). -/
def ratBitLen (q : ℚ) : ℕ :=
  natBitLen q.num.natAbs + natBitLen q.den + 1

/-- Total binary encoding size `||N||` of a rational `max-AC-GNN` `N` (Section 6.1). -/
def gnnBitSize {p : ℕ} (N : MaxACGNN p) : ℕ :=
  (∑ l : Fin N.numLayers,
    ((∑ i : Fin (N.dims l.castSucc), ∑ j : Fin (N.dims l.succ),
      (ratBitLen (N.weightC l i j) + ratBitLen (N.weightA l i j))) +
    (∑ j : Fin (N.dims l.succ), ratBitLen (N.bias l j)))) +
  ratBitLen N.clsThresh +
  (∑ l : Fin (N.numLayers + 1), (N.dims l + 1)) + 1

/-- Semantic equivalence between a `max-AC-GNN` `N` and an `ML` formula `φ` across all
finite pointed `Pi`-labeled directed graphs `(G, v)`. -/
def EquivGNNML {p : ℕ} (N : MaxACGNN p) (φ : MLFormula p) : Prop :=
  ∀ (G : LabeledGraph p) (v : Fin G.numVerts), acceptsGNN N G v = evalML φ G v

/-- Every formula belongs to its own set of subformulas. -/
theorem mem_subformulas_self {p : ℕ} (φ : MLFormula p) : φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- Every `ML` formula has at least one subformula. -/
theorem subformulaCount_pos {p : ℕ} (φ : MLFormula p) : 1 ≤ subformulaCount φ := by
  unfold subformulaCount
  exact Finset.card_pos.mpr ⟨φ, mem_subformulas_self φ⟩

/-- Every `max-AC-GNN` has positive binary encoding size. -/
theorem gnnBitSize_pos {p : ℕ} (N : MaxACGNN p) : 1 ≤ gnnBitSize N := by
  unfold gnnBitSize
  omega

/-- ReLU outputs on `ℚ` are always nonnegative. -/
theorem reluQ_nonneg (x : ℚ) : 0 ≤ reluQ x :=
  le_max_left 0 x

/-- Empty-neighborhood convention check: if `v` has no out-neighbors, `maxAgg` returns `0`. -/
theorem maxAgg_empty {V d : ℕ} (edge : Fin V → Fin V → Bool)
    (emb : Fin V → Fin d → ℚ) (v : Fin V) (c : Fin d)
    (h : ∀ u : Fin V, edge v u = false) :
    maxAgg edge emb v c = 0 := by
  unfold maxAgg
  have hempty : (Finset.univ.filter (fun u : Fin V => edge v u = true)) = ∅ := by
    ext u
    simp [h u]
  simp [hempty]

/-- Conjecture (Kuusisto and Lutz, arXiv:2612.02011v1, Section 6.1):
Translating rational-weight ReLU `max-AC-GNN`s to equivalent `ML` formulas can be done
with at most a single-exponential blowup in the binary GNN size `||N||`, and a
single-exponential blowup cannot be avoided even when formula size is measured by the
number of distinct subformulas `|sub(φ)|`. -/
def MaxACGNNToMLSingleExponentialSuccinctness : Prop :=
  (∃ c₁ : ℕ, 1 ≤ c₁ ∧
    ∀ (p : ℕ), 1 ≤ p → ∀ (N : MaxACGNN p), 1 ≤ N.numLayers →
      ∃ φ : MLFormula p, EquivGNNML N φ ∧ subformulaCount φ ≤ 2 ^ (c₁ * gnnBitSize N)) ∧
  (∃ c₂ : ℕ, 1 ≤ c₂ ∧
    ∀ (B : ℕ), ∃ (p : ℕ), 1 ≤ p ∧ ∃ (N : MaxACGNN p),
      B ≤ gnnBitSize N ∧ 1 ≤ N.numLayers ∧
      ∀ φ : MLFormula p, EquivGNNML N φ →
        2 ^ (gnnBitSize N) ≤ (subformulaCount φ) ^ c₂)

end AS1573
