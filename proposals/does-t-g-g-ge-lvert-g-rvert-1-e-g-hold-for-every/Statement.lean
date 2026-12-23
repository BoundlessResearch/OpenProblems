/-
Boundless Curated CS-F-GRPH-0620: does the homomorphism-density inequality
`t(G, g) ≥ ‖g‖₁^{|E(G)|}` hold for every graph `G` and every doubly nonnegative kernel `g`?

Question: Sidorenko (arXiv:1905.08210, "Inequalities for doubly nonnegative functions", EJC 2021)
conjectures that the Sidorenko-type homomorphism-density inequality holds for ALL graphs `G` (not
only bipartite) once the kernel `g` is doubly nonnegative: entrywise nonnegative AND positive
semidefinite (nonnegative spectrum). Source (abstract): "We conjecture that t(G,g) ≥ ‖g‖^{|E(G)|}
holds for any graph G and any function g with nonnegative spectrum." Proven only for complete,
unicyclic, bicyclic and ≤ 5-vertex graphs.

Status note (keep open): the September-2026 counterexample to the CLASSIC Sidorenko conjecture uses
a graph adjacency matrix, which is entrywise nonnegative but NOT positive semidefinite, so it is not
a doubly nonnegative kernel and does NOT bear on this PSD/doubly-nonnegative variant, which remains
open.

What `Goal` states: for every finite simple graph `G` on `v ≥ 2` vertices and every finite doubly
nonnegative symmetric kernel `g ∈ ℝ^{N×N}` with `N ≥ 1`, `t(G, g) ≥ ‖g‖₁^{|E(G)|}`, where `‖g‖₁` is
the normalized `L₁` norm `(∑ᵢⱼ gᵢⱼ)/N²` and `t(G, g)` is the homomorphism density
`(∑_{φ : V → Fin N} ∏_{uv ∈ E(G)} g(φu, φv)) / N^{|V|}`.

Modelling choices:
* A doubly nonnegative kernel is modelled as a symmetric matrix on `Fin N` that is entrywise
  nonnegative and PSD (`∀ x, 0 ≤ ∑ᵢⱼ xᵢ gᵢⱼ xⱼ`).
* Edges are taken once per unordered pair via the filter `p.1 < p.2 ∧ G.Adj p.1 p.2`.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.SidorenkoDoublyNonnegativeDensity

/-- A finite doubly nonnegative symmetric matrix `g ∈ ℝ^{N×N}` (`N ≥ 1`): entrywise nonnegative
(`gᵢⱼ ≥ 0`) and positive semidefinite (`xᵀ g x ≥ 0`). -/
structure DoublyNonnegKernel (N : ℕ) where
  g : Fin N → Fin N → ℝ
  symm : ∀ i j, g i j = g j i
  nonneg : ∀ i j, 0 ≤ g i j
  psd : ∀ x : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, x i * g i j * x j

/-- Normalized `L₁` norm `‖g‖₁ = (1/N²) ∑ᵢⱼ gᵢⱼ` of a finite kernel `g`. -/
noncomputable def kernelL1Norm {N : ℕ} (K : DoublyNonnegKernel N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, K.g i j) / ((N : ℝ) ^ 2)

/-- Graph homomorphism density
`t(G, g) = (1/N^{|V(G)|}) ∑_{φ : V → Fin N} ∏_{uv ∈ E(G)} g(φ u, φ v)`. -/
noncomputable def homDensity {v N : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (K : DoublyNonnegKernel N) : ℝ :=
  (∑ φ : Fin v → Fin N,
    ∏ p ∈ Finset.univ.filter (fun p : Fin v × Fin v => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2),
      K.g (φ p.1) (φ p.2)) / ((N : ℝ) ^ v)

/-- For every finite simple graph `G` on `v ≥ 2` vertices and every finite doubly nonnegative
symmetric kernel `g ∈ ℝ^{N×N}` (`N ≥ 1`), `t(G, g) ≥ ‖g‖₁^{|E(G)|}` (Sidorenko, 2019). -/
def Goal : Prop :=
  ∀ (v N : ℕ) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (K : DoublyNonnegKernel N),
    2 ≤ v → 1 ≤ N →
    (kernelL1Norm K) ^ G.edgeFinset.card ≤ homDensity G K

end Boundless.Problems.Curated.SidorenkoDoublyNonnegativeDensity
