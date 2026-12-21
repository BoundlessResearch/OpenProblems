/-
Boundless Curated: the ℓ/(ℓ+1) characterization of betweenness-uniform graphs whose betweenness
centrality is below 1.

Source: B. Ghanbari, D. Hartman, V. Jelínek, A. Pokorná, R. Šámal, P. Valtr, "Structure of
betweenness uniform graphs with low values of betweenness centrality" (arXiv:2401.00347, December
2023). Verbatim conjecture (abstract): "We conjecture that this characterization extends to all the
BUGs with betweenness centrality smaller than 1."

Background. The betweenness centrality of a vertex `u` is
  `B(u) = ∑_{ {x,y} ⊆ V } σ_xy(u) / σ_xy`,
summed over unordered pairs of vertices, where `σ_xy` is the number of shortest `x`–`y` paths and
`σ_xy(u)` is the number of those paths having `u` as an internal vertex (paper §2; no extra
normalization). A graph is betweenness uniform (a BUG) when `B(u) = B(v)` for all vertices, so the
common value is the betweenness of the graph. Ghanbari et al. disprove the earlier
Gago–Coroničová-Hurajová–Madaras conjecture (that every rational `α ≥ 3/4` is a BUG value) and prove
(Theorem 3) that every BUG with betweenness `α ≤ 9/10` has `α = ℓ/(ℓ+1)` for some integer `ℓ ≥ 0`
(in fact `ℓ ≤ 9`), its complement a disjoint union of stars `K_{1,ℓ}`; they conjecture the same
`ℓ/(ℓ+1)` characterization for every BUG with betweenness `< 1`.

What `Goal` states: for every finite connected simple graph `G` on `Fin n` that is betweenness
uniform, if the (common) betweenness centrality of its vertices is `< 1`, then it equals `ℓ/(ℓ+1)`
for some `ℓ : ℕ`.

Modelling choices.
* Shortest paths are counted as minimum-length walks: a walk of length `G.dist x y` is a geodesic
  (it has no repeated vertex), so `σ_xy` is the cardinality of `G.finsetWalkLength (G.dist x y) x y`
  and `σ_xy(u)` is the cardinality of the subset of those walks whose support contains `u` as an
  internal vertex (`u ∈ p.support`, `u ≠ x`, `u ≠ y`).
* The sum over unordered pairs is realised as ordered pairs `(x, y)` with `x < y` in `Fin n`.
* Betweenness is a real number; `G.Connected` makes every `σ_xy ≥ 1`, so every denominator is
  positive. Adjacent pairs contribute `0`, and `ℓ = 0` gives the value `0` (e.g. complete graphs,
  which are BUGs), so the statement has genuine content and is not vacuously true.
* `DecidableRel G.Adj` is carried so that walks of a given length can be enumerated; every finite
  graph admits such an instance, so quantifying over it excludes no graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.BetweennessUniformGraphs

open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- `σ_xy`: the number of shortest `x`–`y` paths, i.e. walks of minimum length `G.dist x y`. -/
noncomputable def numGeodesics (x y : Fin n) : ℕ :=
  (G.finsetWalkLength (G.dist x y) x y).card

/-- `σ_xy(u)`: the number of shortest `x`–`y` paths having `u` as an internal vertex. -/
noncomputable def numGeodesicsThrough (x y u : Fin n) : ℕ :=
  ((G.finsetWalkLength (G.dist x y) x y).filter
    (fun p => u ∈ p.support ∧ u ≠ x ∧ u ≠ y)).card

/-- The betweenness centrality `B(u) = ∑_{ {x,y} } σ_xy(u)/σ_xy`, over unordered pairs. -/
noncomputable def betweenness (u : Fin n) : ℝ :=
  ∑ q ∈ (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
    (numGeodesicsThrough G q.1 q.2 u : ℝ) / (numGeodesics G q.1 q.2 : ℝ)

/-- `G` is betweenness uniform (a BUG): all vertices share the same betweenness. -/
def IsBetweennessUniform : Prop :=
  ∀ u v : Fin n, betweenness G u = betweenness G v

/-- The Ghanbari–Hartman–Jelínek–Pokorná–Šámal–Valtr conjecture: a betweenness-uniform graph whose
betweenness centrality is below `1` has betweenness `ℓ/(ℓ+1)` for some `ℓ : ℕ`. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsBetweennessUniform G → ∀ u : Fin n,
      betweenness G u < 1 → ∃ ℓ : ℕ, betweenness G u = (ℓ : ℝ) / ((ℓ : ℝ) + 1)

end Boundless.Problems.Curated.BetweennessUniformGraphs
