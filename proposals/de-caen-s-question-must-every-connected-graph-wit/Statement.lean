/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B185ai-AS1536): de Caen's
question on graphs with three distinct eigenvalues.

Source: Gary Greaves and Jose Yip (author names as listed on arXiv), "The coherent rank of a graph with three eigenvalues",
arXiv:2406.17395v1, Question 1.1 (de Caen; also van Dam, "The combinatorics of Dom de Caen",
Des. Codes Cryptogr. 34 (2005), Problem 9). Question: "Must each graph in `𝒢₃` have at most
three distinct degrees?", where `𝒢₃` is the set of connected graphs with precisely three
distinct adjacency eigenvalues.

`Goal`: every connected `G : SimpleGraph (Fin n)` whose real adjacency matrix has exactly three
distinct eigenvalues has at most three distinct vertex degrees. Eigenvalues are taken from
`Matrix.IsHermitian.eigenvalues`; distinct values are counted via `Finset.image`.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.Spectrum

open scoped Classical

namespace Boundless.Problems.Curated.DeCaenThreeEigenvaluesDegrees

/-- Real symmetric adjacency matrix of a finite simple graph on `Fin n`. -/
noncomputable def adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- The adjacency matrix of a simple graph is Hermitian (symmetric over `ℝ`). -/
lemma adjMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMatrix G).IsHermitian := by
  ext i j
  simp [adjMatrix, G.adj_comm]

/-- Number of distinct real eigenvalues of the adjacency matrix of `G`. -/
noncomputable def distinctEigenvalueCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).image (adjMatrix_isHermitian G).eigenvalues).card

/-- Number of distinct vertex degrees occurring in `G`. -/
noncomputable def distinctDegreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).image (fun v => G.degree v)).card

/-- **Goal** (De Caen-Van Dam Three-Distinct-Eigenvalues Problem):
Every finite connected simple graph whose adjacency matrix has precisely three distinct
eigenvalues has at most three distinct vertex degrees. -/
def Goal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    distinctEigenvalueCount G = 3 →
    distinctDegreeCount G ≤ 3

end Boundless.Problems.Curated.DeCaenThreeEigenvaluesDegrees
