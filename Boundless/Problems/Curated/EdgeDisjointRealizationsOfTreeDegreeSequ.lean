/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B149fm-FM494): edge-disjoint
realizations of tree degree sequences in which no vertex is a leaf of two trees.

Source: A. Gollakota, W. Hardt, I. Miklós, "Packing tree degree sequences", arXiv:1704.03148
(Conjecture 1, tree version), restated in the abstract of I. Miklós, G. Schlafly, Y. Wang, Z. Wei,
"Edge Disjoint Caterpillar Realizations", arXiv:1905.05986: an arbitrary number of tree degree
sequences have edge-disjoint realizations if every vertex is a leaf in at most one tree.

`Goal` states exactly this TREE version: given `k ≥ 2` tree degree sequences on `n` vertices with no
vertex of degree 1 in two of them, there are pairwise edge-disjoint spanning trees realizing them.
It does NOT state the stronger CATERPILLAR version (Conjecture 1 of arXiv:1905.05986: the trees
can be chosen to be caterpillars, i.e. non-leaf vertices forming a path), which implies it. The
caterpillar version is proved there for `k ≤ 4` and for `n ≥ max{22k - 11, 396}`, hence the tree
version holds in those ranges (arXiv:1704.03148 also gives `k = 4` and a computer-aided `k = 5`).

Formalisation choices:
* A tree degree sequence is a list of positive degrees summing to `2(n - 1)`.
* A realization is a simple graph on `Fin n` that is connected with `n - 1` edges (a spanning
  tree) and has the prescribed degrees.
* The extra hypothesis `∑_r D r v ≤ n - 1` for every vertex `v` is a necessary condition (the
  trees are edge-disjoint, so the total degree of `v` is at most `n - 1`), so it removes only
  instances with no solution and does not weaken the conjecture.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Boundless.Problems.Curated.EdgeDisjointTreeRealizations

/-- `deg` is a tree degree sequence: all degrees positive and total `2 (n - 1)`. -/
def IsTreeDegSeq {n : ℕ} (deg : Fin n → ℕ) : Prop :=
  (∀ v, 1 ≤ deg v) ∧ (∑ v : Fin n, deg v = 2 * (n - 1))

/-- `T` is a spanning tree on `Fin n` with degree sequence `deg`. -/
def IsTreeRealization {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (deg : Fin n → ℕ) : Prop :=
  T.Connected ∧ T.edgeFinset.card = n - 1 ∧
  ∀ v : Fin n, (Finset.univ.filter (fun u => T.Adj v u)).card = deg v

/-- For `n ≥ 4`, `k ≥ 2` tree degree sequences `D r` in which no vertex has degree 1 in two
sequences (and with each vertex's total degree at most `n - 1`) have pairwise edge-disjoint
spanning-tree realizations. -/
def Goal : Prop :=
  ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (D : Fin k → Fin n → ℕ),
      (∀ r, IsTreeDegSeq (D r)) →
      (∀ v : Fin n, (Finset.univ.filter (fun r : Fin k => D r v = 1)).card ≤ 1) →
      (∀ v : Fin n, ∑ r : Fin k, D r v ≤ n - 1) →
      ∃ (T : Fin k → SimpleGraph (Fin n)) (dec : ∀ r, DecidableRel (T r).Adj),
        (∀ r, @IsTreeRealization n (T r) (dec r) (D r)) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ u v : Fin n, ¬ ((T r₁).Adj u v ∧ (T r₂).Adj u v))

end Boundless.Problems.Curated.EdgeDisjointTreeRealizations
