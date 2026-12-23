import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Open Problem CS-F-GRPH-0476: Vizing's Planar Graph Conjecture (Delta = 6)

## Problem Statement
By Vizing's theorem, the chromatic index (edge-chromatic number) of any finite simple graph
of maximum degree `Delta` is either `Delta` (Class 1) or `Delta + 1` (Class 2). Vizing
proved in 1965 that every simple planar graph with `Delta >= 8` is Class 1 and conjectured
the same for `Delta in {6, 7}`. The case `Delta = 7` was settled independently by Grunewald,
Sanders and Zhao, and Zhang, leaving the case `Delta = 6` open:

Is every finite simple planar graph of maximum degree at most `6` properly `6`-edge-colorable?

## References
- Vadim G. Vizing,
  *Critical graphs with a given chromatic class* (Russian),
  Diskretnyi Analiz 5 (1965), 9-17.
- Ligang Jin, Yingli Kang, and Eckhard Steffen,
  *Remarks on planar edge-chromatic critical graphs*,
  arXiv:1702.07559 (February 2017).
-/

namespace Boundless.Curated.CS_F_GRPH_0476

/-! ### Finite Simple Graphs and Planar Straight-Line Embeddings (Fary's Theorem) -/

/-- `adj` defines a finite simple (loopless, undirected) graph on `Fin n`. -/
def isSimpleGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u : Fin n, adj u u = false) ∧
  (∀ u v : Fin n, adj u v = adj v u)

/-- Every vertex of `(Fin n, adj)` has degree at most `Δ`. -/
def hasMaxDegreeLe (n Δ : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj u v = true).card ≤ Δ

/-- Point on the open line segment between `p` and `q` in `ℝ²` at parameter `t ∈ (0, 1)`. -/
def segPoint (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- By Fary's theorem (1948), a finite simple graph is planar if and only if it admits a
straight-line planar embedding `pos : Fin n → ℝ × ℝ`:
1. `pos` is injective (distinct vertices map to distinct points);
2. no vertex `w ∉ {u, v}` lies on the open segment between adjacent vertices `u, v`;
3. for any two distinct edges `{u, v}` and `{a, b}`, their open line segments are disjoint. -/
def isPlanar (n : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ,
    (∀ u v : Fin n, pos u = pos v → u = v) ∧
    (∀ u v w : Fin n, adj u v = true → w ≠ u → w ≠ v →
      ∀ t : ℝ, 0 < t → t < 1 → segPoint (pos u) (pos v) t ≠ pos w) ∧
    (∀ u v a b : Fin n, adj u v = true → adj a b = true →
      ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
      ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
        segPoint (pos u) (pos v) s ≠ segPoint (pos a) (pos b) t)

/-! ### Proper Edge-Coloring -/

/-- `c` is a proper `k`-edge-coloring of `(Fin n, adj)`: it assigns the same color in `Fin k`
to both orientations of every edge, and any two distinct edges incident to a common vertex
receive distinct colors. -/
def isProperEdgeColoring (n k : ℕ) (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ u v : Fin n, adj u v = true → c u v = c v u) ∧
  (∀ u v w : Fin n, adj u v = true → adj u w = true → v ≠ w → c u v ≠ c u w)

/-! ### Open Problem Statement -/

/-- **Vizing's Planar Graph Conjecture (`Δ = 6`)**:
Every finite simple planar graph of maximum degree at most `6` admits a proper
`6`-edge-coloring. -/
def OpenProblem : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    isSimpleGraph n adj →
    hasMaxDegreeLe n 6 adj →
    isPlanar n adj →
    ∃ c : Fin n → Fin n → Fin 6, isProperEdgeColoring n 6 adj c

end Boundless.Curated.CS_F_GRPH_0476
