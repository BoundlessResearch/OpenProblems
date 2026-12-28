/-
Curated Formal Open Problems (Drive), B178ai-AS1503: the Aravind–Gupta–Mathew conjecture on
induced rainbow paths in triangle-free graphs.

Question (N. R. Aravind, Shiwali Gupta and Rogers Mathew, "Towards a conjecture on long induced
rainbow paths in triangle-free graphs", arXiv:2601.00602v1, 2 January 2026, Conjecture 1): let `G`
be a finite simple triangle-free graph with chromatic number `χ(G) = k`, and let `φ` be any proper
vertex colouring of `G`. Must `G` contain an induced rainbow path on `k` vertices — a sequence of
`k` distinct vertices, adjacent exactly when consecutive, all of distinct colour under `φ`? The
best known lower bound on the length is only `(log k)^(1/2 - o(1))` (Scott–Seymour gave
`(log log log k)^(1/3 - o(1))`); the full conjecture is open.

What `Goal` states: for every `n`, every `k ≥ 1`, every triangle-free `G : SimpleGraph (Fin n)`
with exact chromatic number `k`, and every proper colouring `φ : Fin n → ℕ`, there is an induced
rainbow path on `k` vertices.

Modelling choices and caveats:
* `IsTriangleFree`: no three vertices are pairwise adjacent.
* Exact chromatic number is pinned by `HasProperColoring G k ∧ ¬ HasProperColoring G (k - 1)`,
  i.e. `G` is `k`-colourable but not `(k-1)`-colourable.
* `IsInducedRainbowPath`: the map `p : Fin k → Fin n` is injective, two of its vertices are
  adjacent iff they are consecutive on the path (the path is induced), and the colours along `p`
  are pairwise distinct (the path is rainbow).
* Every object is built from Mathlib `SimpleGraph` primitives; there are no free structure fields.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.AravindRainbowPathTriangleFree

/-- `G` is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v w : Fin n, G.Adj u v → G.Adj v w → ¬ G.Adj u w

/-- `G` has a proper vertex colouring with `c` colours. -/
def HasProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∃ ψ : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → ψ u ≠ ψ v

/-- `p` is an induced rainbow path of order `k` in `(G, φ)`: `p` is injective, two vertices
along `p` are adjacent in `G` if and only if they are consecutive on `p`, and all vertices
on `p` receive distinct colours under `φ`. -/
def IsInducedRainbowPath {n k : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → ℕ)
    (p : Fin k → Fin n) : Prop :=
  Function.Injective p ∧
  (∀ i j : Fin k, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
  Function.Injective (fun i => φ (p i))

/-- Aravind–Gupta–Mathew conjecture: for every finite triangle-free simple graph `G` with exact
chromatic number `k ≥ 1` and every proper vertex colouring `φ : Fin n → ℕ` of `G`, there exists an
induced rainbow path on `k` vertices. -/
def Goal : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (φ : Fin n → ℕ),
    1 ≤ k →
    IsTriangleFree G →
    HasProperColoring G k →
    ¬ HasProperColoring G (k - 1) →
    (∀ u v : Fin n, G.Adj u v → φ u ≠ φ v) →
    ∃ p : Fin k → Fin n, IsInducedRainbowPath G φ p

end Boundless.Problems.Curated.AravindRainbowPathTriangleFree
