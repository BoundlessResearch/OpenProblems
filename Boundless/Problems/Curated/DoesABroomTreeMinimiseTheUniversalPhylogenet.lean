/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1466): the broom-tree
minimisation conjecture for the universal phylogenetic tree-balance index `J^1`, Conjecture 5.

Source: Manojlović, Ahmed, Viossat and Noble, "The universal tree balance index `J^1`"
(arXiv:2507.08615, July 2025), Conjecture 5: "Among leafy trees with a given number of equally
sized leaves and no nodes of outdegree 1, the tree that minimizes `J^1` is a broom tree." For
bifurcating trees the caterpillar minimises `J^1`, but once multifurcations are allowed the
caterpillar fails at 6 leaves and a broom tree takes over. The conjecture has been verified
exhaustively for up to 12 leaves and is open in general; no 2026 proof is known.

What `Goal` states: for every number of leaves `n ≥ 2` there is a broom shape `broomTree (n-k) k`
(with `2 ≤ k ≤ n`) whose index `J^1` is at most that of every leafy tree with `n` leaves and no
unary nodes.

Modelling choices and caveats:
* `J^1(T) = j1Num(T) / j1Den(T)`, with `j1Num` summing `S_i · W_i` over internal nodes `i` where
  `W_i = ∑_{j ∈ C(i)} -(S_j/S_i)·log(S_j/S_i)/log(d_i)` and `j1Den = ∑_i S_i`. This reconstructs the
  normalised-Shannon-entropy balance index; the formula was reconstructed and NOT symbol-checked
  against the paper's exact definition.
* `2 ≤ n` guarantees an internal node of outdegree `≥ 2`, so `log d ≥ log 2 > 0` and `j1Den > 0`;
  the `log` terms are guarded on `S_j > 0`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Boundless.Problems.Curated.BroomTreeMinJ1

/-- Rooted finite tree with arbitrary outdegree. -/
inductive RootedTree : Type
  | leaf : RootedTree
  | node : List RootedTree → RootedTree

/-- Number of leaves `S_i` in the subtree rooted at `T`. -/
def RootedTree.leafCount : RootedTree → ℕ
  | .leaf => 1
  | .node cs => (cs.map leafCount).sum

/-- Every internal node has outdegree at least 2 (proper leafy tree, no unary nodes). -/
def RootedTree.noUnary : RootedTree → Prop
  | .leaf => True
  | .node cs => 2 ≤ cs.length ∧ ∀ c ∈ cs, c.noUnary

/-- Numerator `∑_i S_i · W_i` of the `J^1` index. -/
noncomputable def RootedTree.j1Num : RootedTree → ℝ
  | .leaf => 0
  | .node cs =>
      let S : ℝ := (RootedTree.leafCount (.node cs) : ℝ)
      let d : ℝ := (cs.length : ℝ)
      let localTerm : ℝ :=
        if 2 ≤ cs.length ∧ 0 < S then
          (cs.map fun c =>
            let Sj : ℝ := (c.leafCount : ℝ)
            if 0 < Sj then - Sj * (Real.log (Sj / S) / Real.log d) else 0).sum
        else 0
      localTerm + (cs.map j1Num).sum

/-- Denominator `∑_i S_i` over internal nodes. -/
noncomputable def RootedTree.j1Den : RootedTree → ℝ
  | .leaf => 0
  | .node cs => (RootedTree.leafCount (.node cs) : ℝ) + (cs.map j1Den).sum

/-- Universal tree-balance index `J^1(T) = j1Num(T)/j1Den(T)`. -/
noncomputable def RootedTree.j1Index (T : RootedTree) : ℝ :=
  T.j1Num / T.j1Den

/-- Star tree with `k` leaf children. -/
def starTree (k : ℕ) : RootedTree :=
  .node (List.replicate k .leaf)

/-- Broom tree `B(stem, k)`: a binary caterpillar stem of length `stem` ending in a `k`-leaf star. -/
def broomTree : ℕ → ℕ → RootedTree
  | 0, k => starTree k
  | stem + 1, k => .node [.leaf, broomTree stem k]

/-- Conjecture 5: a broom tree minimises `J^1` among leafy `n`-leaf trees with no unary nodes. -/
def Goal : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ T : RootedTree, T.noUnary → T.leafCount = n →
        (broomTree (n - k) k).j1Index ≤ T.j1Index

end Boundless.Problems.Curated.BroomTreeMinJ1
