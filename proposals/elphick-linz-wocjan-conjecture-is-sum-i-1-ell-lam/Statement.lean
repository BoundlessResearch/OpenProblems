/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B185ai-AS1533): the
Elphick–Linz–Wocjan spectral Turán conjecture (sum over up to `ω` eigenvalues).

Source: Lele Liu and Bo Ning, "Unsolved Problems in Spectral Graph Theory", arXiv:2305.10290v3,
Conjecture 4 (Elphick–Linz–Wocjan, arXiv:2101.05229).

`Goal`: for every finite simple graph `G` with `m` edges and clique number `ω = ω(G)`, with
`n⁺(G)` the number of positive adjacency eigenvalues and `ℓ = min {n⁺(G), ω(G)}`,
`∑_{i=1}^{ℓ} λ_i(G)² ≤ 2 (1 - 1/ω(G)) m`.

Modelling: graphs are `SimpleGraph (Fin n)` with `n ≥ 1` (so `ω ≥ 1`); eigenvalues come from
`Matrix.IsHermitian.eigenvalues` of the real adjacency matrix, sorted non-increasingly;
`ω` and `m` are defined directly from the graph.

Status note: the Bollobás–Nikiforov two-eigenvalue case (`λ₁² + λ₂² ≤ 2(1-1/ω)m`) has a CLAIMED
resolution (Coutinho–Liu–Spier–Tang–Zhang, September 2026, a preliminary research note with a
Lean proof; not on arXiv and not peer reviewed; record PALOMAR-2026-09-07-000002), which is
unverified and unrefereed. That concerns only the two-eigenvalue case; this up-to-`ω` conjecture
stays open (the authors' own code README says the Elphick–Linz–Wocjan up-to-`ω` bound "is not
addressed").
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.Spectrum

open scoped Classical

namespace Boundless.Problems.Curated.ElphickLinzWocjanSpectralTuran

/-- Real symmetric adjacency matrix of a finite simple graph on `Fin n`. -/
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- The adjacency matrix of a simple graph is Hermitian (symmetric over `ℝ`). -/
lemma adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMatrix G).IsHermitian := by
  ext i j
  simp [adjMatrix, G.adj_comm]

/-- Adjacency eigenvalues of `G` sorted in non-increasing order. -/
noncomputable def sortedAdjEigenvalues {n : ℕ} (G : SimpleGraph (Fin n)) : List ℝ :=
  ((Finset.univ : Finset (Fin n)).val.map (adjMatrix_isHermitian G).eigenvalues).sort (· ≥ ·)

/-- Number of strictly positive adjacency eigenvalues of `G`, counted with multiplicity. -/
noncomputable def posEigCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun i => (adjMatrix_isHermitian G).eigenvalues i > 0)).card

/-- Clique number `omega(G)`: maximum cardinality of a clique in `G`. -/
noncomputable def cliqueNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun (s : Finset (Fin n)) => G.IsClique (s : Set (Fin n)))).sup (fun (s : Finset (Fin n)) => s.card)

/-- Number of undirected edges `m = |E(G)|`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card

/-- Sum of squares of the top `min(n^+(G), omega(G))` adjacency eigenvalues of `G`. -/
noncomputable def topSquareSum {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (((sortedAdjEigenvalues G).take (min (posEigCount G) (cliqueNum G))).map (fun x => x ^ 2)).sum

/-- **Goal** (Elphick-Linz-Wocjan Conjecture 4):
For every finite simple graph `G` on `n >= 1` vertices with `m` edges and clique number `omega`,
the sum of squares of the top `min(n^+(G), omega(G))` adjacency eigenvalues is at most
`2 * (1 - 1 / omega(G)) * m`. -/
def Goal : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
    topSquareSum G ≤ 2 * (1 - 1 / (cliqueNum G : ℝ)) * (edgeCount G : ℝ)

end Boundless.Problems.Curated.ElphickLinzWocjanSpectralTuran
