/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B185ai-AS1535): Hong's
almost-regularity problem for connected graphs minimizing `λ₁ - d̄`.

Source: Lele Liu and Bo Ning, "Unsolved Problems in Spectral Graph Theory", arXiv:2305.10290v3,
Problem 5 (Hong, 1993): for `G ∈ ℋ(n,m)` connected and minimizing `λ(G) - d̄(G)`, is
`Δ(G) - δ(G) ≤ 1`?

`Goal`: for every `n ≥ 1`, `m` and connected `G` on `Fin n` with `m` edges that minimizes
`λ₁(G) - 2m/n` among all connected graphs on `Fin n` with `m` edges, every two degrees differ
by at most 1 (stated without truncated subtraction as `deg u ≤ deg v + 1`).

Modelling: if `m < n - 1` no connected graph exists and the statement is vacuous. Since `2m/n` is
constant on `ℋ(n,m)`, minimizing `λ₁ - d̄` is minimizing the spectral radius `λ₁`, the largest
eigenvalue from `Matrix.IsHermitian.eigenvalues` of the real adjacency matrix.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.Spectrum

open scoped Classical

namespace Boundless.Problems.Curated.HongAlmostRegularMinSpectralRadius

/-- Real symmetric adjacency matrix of a finite simple graph on `Fin n`. -/
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- The adjacency matrix of a simple graph is Hermitian (symmetric over `ℝ`). -/
lemma adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMatrix G).IsHermitian := by
  ext i j
  simp [adjMatrix, G.adj_comm]

/-- Largest adjacency eigenvalue (spectral radius) of a nonempty finite simple graph `G`. -/
noncomputable def spectralRadius {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (adjMatrix_isHermitian G).eigenvalues

/-- Number of undirected edges `m = |E(G)|`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

/-- Average vertex degree `d_bar(G) = 2 * |E(G)| / n`. -/
noncomputable def averageDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (2 * (edgeCount G : ℝ)) / (n : ℝ)

/-- **Goal** (Hong's Almost-Regularity Problem):
Every connected graph `G` on `n >= 1` vertices and `m` edges minimizing
`lambda_1(G) - d_bar(G)` over all connected `(n, m)`-graphs satisfies `Delta(G) - delta(G) <= 1`. -/
def Goal : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (m : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    edgeCount G = m →
    (∀ H : SimpleGraph (Fin n), H.Connected → edgeCount H = m →
      spectralRadius hn G - averageDegree G ≤ spectralRadius hn H - averageDegree H) →
    ∀ u v : Fin n, G.degree u ≤ G.degree v + 1

end Boundless.Problems.Curated.HongAlmostRegularMinSpectralRadius
