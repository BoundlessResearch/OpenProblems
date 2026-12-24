/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B152db-TC865): is there a
graph `H` such that the first player cannot win the strong Ramsey game `R(K_n, H)` within a
bounded number of moves as `n → ∞`?

Source: Ai, Gao, Xu and Yan, "Strong Ramsey game on two boards" (arXiv:2501.06830v2), abstract:
"A fundamental open question, persisting for over three decades, asks whether there exists a
graph H such that in the game R(K_n, H), P_1 does not have a winning strategy in a bounded number
of moves as n → ∞." The question is Beck's. In `R(K_n, H)` two players alternately claim
unclaimed edges of `K_n`, the first player `P₁` starting; whoever first owns a copy of `H` wins.
By Ramsey's theorem and strategy stealing `P₁` wins for all large `n`; the question is whether
the number of moves can be forced to grow with `n`. Solved variants: the two-board game
`R(K_n ⊔ K_n, H)` (David–Hartarsky–Tiba, arXiv:1710.09955, one graph; Ai–Gao–Xu–Yan, infinitely
many graphs), and hypergraph versions on infinite boards (Hefetz et al., 5-uniform; David–
Hartarsky–Tiba, 4-uniform; Bowler–Ortmüller, arXiv:2512.16722, 3-uniform).

What `Goal` states: there is a finite graph `H` with at least one edge such that for every bound
`M` there are arbitrarily large `n` for which `P₁` has no strategy guaranteeing a win in
`R(K_n, H)` by its `M`-th move.

Formalisation choices:
* `H` is a `SimpleGraph (Fin m)`; positions are the finite sets of edges (`Sym2 (Fin n)`,
  non-diagonal) claimed by each player; `P₁` owns a copy of `H` when some injective
  `f : Fin m → Fin n` maps every edge of `H` into its set.
* `P1WinsIn H M E₁ E₂`: with `P₁` to move and `P₂` not yet owning a copy, `P₁` can complete a
  copy of `H` within `M` more of its own moves before `P₂` completes one. If the board fills up
  this counts as a `P₁` win, which is irrelevant here: within `M` rounds at most `2M` edges are
  claimed, fewer than the `n(n-1)/2` edges of `K_n` once `n` is large.
* "Not bounded as `n → ∞`" is the literal negation of "there is `M` with `P₁` winning within `M`
  moves for all large `n`": for every `M`, `P₁` fails to win within `M` moves for infinitely many
  `n`. If winning within `M` moves is monotone in `n` (expected, not formalised) this is the same
  as failing for all large `n`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Sym.Sym2

namespace Boundless.Problems.Curated.StrongRamseyGameUnboundedMoves

/-- The edge set `E` of `K_n` contains a copy of `H`. -/
def ContainsCopy {m n : Nat} (H : SimpleGraph (Fin m)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ u v, H.Adj u v → s(f u, f v) ∈ E

/-- `P₁`, to move in position `(E₁, E₂)`, can force a copy of `H` within `M` own moves before
`P₂` completes one. -/
def P1WinsIn {m n : Nat} (H : SimpleGraph (Fin m)) :
    Nat → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, E₁, E₂ => ContainsCopy H E₁ ∧ ¬ ContainsCopy H E₂
  | M + 1, E₁, E₂ =>
      (ContainsCopy H E₁ ∧ ¬ ContainsCopy H E₂) ∨
      (¬ ContainsCopy H E₂ ∧
        ∃ e₁ : Sym2 (Fin n), ¬ e₁.IsDiag ∧ e₁ ∉ E₁ ∧ e₁ ∉ E₂ ∧
          (ContainsCopy H (insert e₁ E₁) ∨
            ∀ e₂ : Sym2 (Fin n), ¬ e₂.IsDiag → e₂ ∉ insert e₁ E₁ → e₂ ∉ E₂ →
              ¬ ContainsCopy H (insert e₂ E₂) ∧ P1WinsIn H M (insert e₁ E₁) (insert e₂ E₂)))

/-- Some graph `H` admits no bound on the number of moves `P₁` needs in `R(K_n, H)`. -/
def Goal : Prop :=
  ∃ (m : Nat) (H : SimpleGraph (Fin m)), H.edgeSet.Nonempty ∧
    ∀ M n₀ : Nat, ∃ n ≥ n₀, ¬ P1WinsIn (n := n) H M ∅ ∅

end Boundless.Problems.Curated.StrongRamseyGameUnboundedMoves
