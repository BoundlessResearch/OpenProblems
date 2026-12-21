/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124ccf-NW944): are the lower bounds
for `β`-hop hopsets on sparse graphs tight for hopbound `β ≥ 3`?

Source: A. Kadria and L. Roditty, "A Tight Space Lower Bound for Pivot-Based Distance Oracles",
arXiv:2610.29624v3 (2026), Section 7 ("Open problems"), Problem 1: "For integers β ≥ 3 and ℓ > β, is
there a ((2ℓ−β−1)/(β−1), β)-hopset of size Õ(m^{1+1/ℓ}) for every graph with m = O(n)?" By their
Theorem 4, under the Erdős girth conjecture every such hopset has size Ω(m^{1+1/ℓ}) on some sparse
graphs; for β = 2 a matching `(2ℓ−3, 2)`-hopset of size `O(m^{1+1/ℓ})` exists (their Section A), and
no matching upper bound is known for `β ≥ 3`.

Definitions (paper, Definition 1): a `(k, β)`-hopset of an undirected unweighted graph `G` is a set `F`
of edges on `V`, each edge `(x, y)` weighted `δ_G(x, y)`, such that for all `u, v` the minimum weight
of a `u`-`v` path in `G ∪ F` using at most `β` edges is at most `k · δ_G(u, v)`; its size is `|F|`.
Here `k = (2ℓ−β−1)/(β−1)` is the multiplicative stretch and `β` the hopbound; `Õ` hides factors
polylogarithmic in `n`.

What `Goal` states: for all integers `β ≥ 3`, `ℓ > β` and every density bound `D ≥ 1` there are
constants `C > 0` and `c` (natural) such that for every `n` and every graph `G` on `Fin n` with
`m ≤ D · n` edges there is a hopset `F` with `|F| ≤ C · m^{1+1/ℓ} · (log(n+2))^c` and stretch
`(2ℓ−β−1)/(β−1)` with hopbound `β`.

Modelling choices:
* Graphs are undirected and unweighted (`SimpleGraph (Fin n)`); `δ_G = G.dist`. Pairs in different
  components have `δ_G = ∞` and impose no condition; hopset edges must join vertices that are
  reachable in `G` (an edge between components would need weight `∞`; without this restriction the
  junk value `dist = 0` would allow zero-weight shortcuts).
* The hopset is a graph `F` on the same vertices (an edge set); `G ∪ F` is `G ⊔ F`. A path of at most `β`
  edges is a `Walk` of length at most `β` in `G ⊔ F` (walks suffice since minimum weight walks are
  paths), each edge `(x, y)` carrying the weight `G.dist x y` (which is `1` on edges of `G`). The stretch
  inequality `weight ≤ ((2ℓ−β−1)/(β−1)) · δ_G(u, v)` is stated over `ℕ` as
  `(β−1) · weight ≤ (2ℓ−β−1) · δ_G(u, v)`.
* `Õ` is a factor `(log(n+2))^c`; sparsity `m = O(n)` is `m ≤ D n` for an arbitrary fixed `D`; all
  constants may depend on `β`, `ℓ`, `D` but not on `n` or `G`.
* The answer is unknown; `Goal` is the positive answer for all `β ≥ 3`, `ℓ > β` simultaneously.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card

namespace Boundless.Problems.Curated.SparseHopsetHopboundThreeSize

open SimpleGraph

/-- `F` is a `((a)/(b), β)`-hopset of `G`, with `a = 2ℓ−β−1` and `b = β−1` natural numbers: its edges
join `G`-reachable vertices, and every pair that is connected in `G` is joined in `G ⊔ F` by a walk with
at most `β` edges whose weight (the sum of the `G`-distances of its edges) is at most `(a/b) · δ_G`. -/
def IsHopset {n : ℕ} (G F : SimpleGraph (Fin n)) (a b β : ℕ) : Prop :=
  (∀ x y, F.Adj x y → G.Reachable x y) ∧
  ∀ u v : Fin n, G.Reachable u v →
    ∃ p : (G ⊔ F).Walk u v, p.length ≤ β ∧
      b * (p.darts.map fun d => G.dist d.fst d.snd).sum ≤ a * G.dist u v

/-- Kadria–Roditty Problem 1: `((2ℓ−β−1)/(β−1), β)`-hopsets of size `Õ(m^{1+1/ℓ})` exist on sparse graphs
for all `β ≥ 3` and `ℓ > β`. -/
def Goal : Prop :=
  ∀ β ℓ : ℕ, 3 ≤ β → β < ℓ → ∀ D : ℝ, 1 ≤ D →
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ,
      ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), (G.edgeSet.ncard : ℝ) ≤ D * n →
        ∃ F : SimpleGraph (Fin n),
          IsHopset G F (2 * ℓ - β - 1) (β - 1) β ∧
          (F.edgeSet.ncard : ℝ) ≤
            C * (G.edgeSet.ncard : ℝ) ^ ((1 : ℝ) + 1 / ℓ) * (Real.log (n + 2)) ^ c

end Boundless.Problems.Curated.SparseHopsetHopboundThreeSize
