/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B173ai-AS1454): the
DeLaViña–Waller maximal Wiener index conjecture — among all connected graphs on `2d + 1` vertices
with diameter exactly `d ≥ 3`, does the odd cycle `C_{2d+1}` maximise the Wiener index?

Source: A. Pandey and D. Ravi, "On a conjecture of DeLaViña and Waller" (arXiv:2605.24855v1,
2026-05-24). The conjecture (DeLaViña and Waller, 2008) states that every connected graph `G` on
`n = 2d + 1` vertices with diameter `d ≥ 3` has `W(G) ≤ W(C_{2d+1})`. The paper notes it "has
remained open for the last 18 years" and proves it only for graphs with `0, 1, 2, 3` or `n - 4`
cut vertices; the general case is open.

What `Goal` states: for every `d ≥ 3` and every connected simple graph `G` on `Fin (2d+1)` of
diameter exactly `d`, twice the Wiener index is at most `(2d+1)·d·(d+1) = 2·W(C_{2d+1})`.

Formalisation choices:
* `doubleWienerIndex G = ∑_{u} ∑_{v} d_G(u, v)` is `2·W(G)` (the ordered double sum counts each pair
  twice); multiplying by `2` keeps everything in `ℕ` and avoids division. For `C_{2d+1}`,
  `2·W(C_{2d+1}) = (2d+1)·d·(d+1)`, the right-hand bound.
* `G.dist u v` is Mathlib's graph distance (a natural number for a connected graph; no `∞` junk).
* `HasExactDiameter G d` fixes the diameter to exactly `d`: `G` is connected, every distance is
  `≤ d`, and some pair realises distance `d`. The exact-diameter constraint is essential — dropping
  it admits the path `P_{2d+1}` (diameter `2d`), whose Wiener index far exceeds `W(C_{2d+1})`.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Boundless.Problems.Curated.DeLaVinaWallerWienerIndex

/-- Exact-diameter-`d` predicate for a connected simple graph `G` on `Fin n`. -/
def HasExactDiameter {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  G.Connected ∧
  (∀ u v : Fin n, G.dist u v ≤ d) ∧
  (∃ u v : Fin n, G.dist u v = d)

/-- Twice the Wiener index `2·W(G) = ∑_{u} ∑_{v} d_G(u, v) ∈ ℕ`. -/
noncomputable def doubleWienerIndex {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, G.dist u v

/-- **DeLaViña–Waller maximal Wiener index conjecture**: for every `d ≥ 3` and every connected
    simple graph `G` on `2d + 1` vertices of diameter exactly `d`,
    `2·W(G) ≤ (2d+1)·d·(d+1) = 2·W(C_{2d+1})`. -/
def Goal : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
  ∀ (G : SimpleGraph (Fin (2 * d + 1))),
    HasExactDiameter G d →
    doubleWienerIndex G ≤ (2 * d + 1) * d * (d + 1)

end Boundless.Problems.Curated.DeLaVinaWallerWienerIndex
