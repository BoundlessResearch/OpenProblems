/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124fm-FM444):
is the k-rainbow Turán density of every finite graph (in the graph-system sense) an algebraic number?

Source: Seonghyuk Im, Jaehoon Kim, Hyunwoo Lee, Haesong Seo, "On rainbow Turán Densities of
Trees", arXiv:2312.15956 (Dec 2023; Random Structures & Algorithms 66(3), 2025). For a graph
system `G = (G_1, ..., G_k)` of `k` simple graphs on `n` vertices, `ex*_k(n, H)` is the maximum
of `min_{i} |E(G_i)|` over all `n`-vertex graph systems containing no rainbow copy of `H` (an
injective vertex embedding `φ` together with an injective colour assignment `ψ : E(H) → Fin k`
such that `e.map φ ∈ G (ψ e)` for all `e ∈ E(H)`). They prove that the limit
`π*_k(H) = lim_{n → ∞} ex*_k(n, H) / (n choose 2)` exists for every `H`, prove algebraicity for
all trees, and conjecture (verbatim): "Nevertheless, we conjecture that the rainbow Turán density
is always an algebraic number." The conjecture remains open in general (see arXiv:2412.01121v2).

Formalisation choices:
* A finite graph `H` is given by `Fin h` and a non-loop edge set `F : Finset (Sym2 (Fin h))`.
* A `k`-graph system on `Fin n` is `G : Fin k → Finset (Sym2 (Fin n))` where each `G i` is
  loopless.
* `exStar k F n` is the `sSup` over `ℕ` of natural numbers `m` achieved as a lower bound on
  `(G i).card` for all `i : Fin k` by some rainbow-`H`-free loopless graph system `G`; since the
  set is nonempty (achieved at `m = 0` by the empty graph system) and bounded above by
  `n.choose 2`, `exStar k F n` equals the maximum of `min_{i} |E(G_i)|`.
* `Goal` quantifies over any `L : ℝ` to which `densitySeq k F` converges and asserts
  `IsAlgebraic ℚ L`.
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Algebra.Rat

namespace Boundless.Problems.Curated.RainbowTuranAlgebraic

open Filter Topology

/-- An edge set has no loops: every edge is a pair of distinct vertices. -/
def NoLoops {V : Type*} (E : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

/-- `φ : Fin h → Fin n` and `ψ : {e // e ∈ F} → Fin k` form a rainbow copy of `(Fin h, F)` in the
graph system `G : Fin k → Finset (Sym2 (Fin n))`: `φ` is injective on vertices, `ψ` is injective on
edges of `F`, and each mapped edge `e.map φ` belongs to `G (ψ e)`. -/
def IsRainbowCopy {h n k : ℕ} (F : Finset (Sym2 (Fin h)))
    (G : Fin k → Finset (Sym2 (Fin n))) (φ : Fin h → Fin n)
    (ψ : {e // e ∈ F} → Fin k) : Prop :=
  Function.Injective φ ∧
    Function.Injective ψ ∧
    ∀ e : {e // e ∈ F}, (e.1.map φ) ∈ G (ψ e)

/-- The graph system `G` contains no rainbow copy of `(Fin h, F)`. -/
def RainbowHFree {h n k : ℕ} (F : Finset (Sym2 (Fin h)))
    (G : Fin k → Finset (Sym2 (Fin n))) : Prop :=
  ¬ ∃ (φ : Fin h → Fin n) (ψ : {e // e ∈ F} → Fin k), IsRainbowCopy F G φ ψ

/-- The `k`-rainbow Turán number `ex*_k(n, H)`: the maximum of `min_i |E(G_i)|` over all
`n`-vertex graph systems `G = (G_1, ..., G_k)` of loopless graphs with no rainbow copy of `H`. -/
noncomputable def exStar {h : ℕ} (k : ℕ) (F : Finset (Sym2 (Fin h))) (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (G : Fin k → Finset (Sym2 (Fin n))),
    (∀ i, NoLoops (G i)) ∧ RainbowHFree F G ∧ ∀ i, m ≤ (G i).card }

/-- The density sequence `ex*_k(n, H) / (n choose 2)`, whose limit is `π*_k(H)`. -/
noncomputable def densitySeq {h : ℕ} (k : ℕ) (F : Finset (Sym2 (Fin h))) (n : ℕ) : ℝ :=
  (exStar k F n : ℝ) / (n.choose 2 : ℝ)

/-- **Algebraicity of graph-system rainbow Turán densities** (Im–Kim–Lee–Seo, arXiv:2312.15956).

For every finite graph `H` with at least one edge and every `k ≥ |E(H)|`, if its `k`-rainbow
Turán density sequence `ex*_k(n, H) / (n choose 2)` converges to `L`, then `L` is algebraic
over `ℚ`. -/
def Goal : Prop :=
  ∀ (h : ℕ) (F : Finset (Sym2 (Fin h))) (k : ℕ), NoLoops F → F.Nonempty → F.card ≤ k →
    ∀ L : ℝ, Tendsto (densitySeq k F) atTop (𝓝 L) → IsAlgebraic ℚ L

end Boundless.Problems.Curated.RainbowTuranAlgebraic
