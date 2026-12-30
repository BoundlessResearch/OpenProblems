import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Is every connected Laplacian {-1, 1}-diagonalizable graph regular?

Primary source: Nathaniel Johnston and Sarah Plosker,
"Laplacian {-1,0,1}- and {-1,1}-diagonalizable graphs",
arXiv:2308.15611v2 (26 Oct 2024), Section 6 (Conclusion and future work).

Statement: A finite simple graph `G` on `n` vertices is Laplacian `{-1, 1}`-diagonalizable
if there exists an invertible `n × n` matrix `P` with entries in `{-1, 1}` whose columns are
eigenvectors of the combinatorial Laplacian `L(G)` (equivalently `L(G) * P = P * diag(d)`
with `det(P) ≠ 0`). Without connectedness the unconstrained question is false due to `(K_4 □ K_4) ⊔ K_{4,4}`
(24 vertices, degrees 6 and 4). Restricted to connected graphs (`G.Connected`), the question
remains open (see also Linear Algebra Appl. 704 (2025), 309–339).

Modelling: graphs are `SimpleGraph (Fin n)` for every `n` (the empty graph on `0` vertices is
trivially regular, so harmless); `P` and the eigenvalues `d` are real. `Goal` states that all
degrees agree.
-/

namespace Boundless.Problems.Curated.PmOneLaplacianRegular

open Classical

/-- Vertex degree of `v` in `G : SimpleGraph (Fin n)`. -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun u => G.Adj v u)).card

/-- The combinatorial Laplacian matrix `L(G)` over `ℝ`. -/
noncomputable def laplacian {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then (deg G i : ℝ)
    else if G.Adj i j then -1
    else 0

/-- `G` is Laplacian `{-1, 1}`-diagonalizable: there exists an invertible `{-1, 1}`-matrix `P`
and real eigenvalues `d` such that `L(G) * P = P * diag(d)`. -/
def IsPmOneLaplacianDiag {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
    (∀ i j : Fin n, P i j = -1 ∨ P i j = 1) ∧
    P.det ≠ 0 ∧
    laplacian G * P = P * Matrix.diagonal d

/-- Open Question: is every connected Laplacian `{-1, 1}`-diagonalizable finite simple graph regular? -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    IsPmOneLaplacianDiag G →
    ∀ u v : Fin n, deg G u = deg G v

end Boundless.Problems.Curated.PmOneLaplacianRegular
