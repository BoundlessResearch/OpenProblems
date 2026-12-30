import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# FM576: Star Graph Minimality for Combinatorial Laplacian Von Neumann Entropy

Primary source:
  Michael Dairyko, Leslie Hogben, Jephian C.-H. Lin, Joshua Lockhart, David Roberson,
  Simone Severini, and Michael Young,
  "Note on von Neumann and Rényi entropies of a Graph",
  Linear Algebra and its Applications 521 (2017), 240–253 / arXiv:1609.00420v1,
  Abstract & Section 1 (Conjecture 1.2).
  URL: https://arxiv.org/abs/1609.00420

Verbatim open quote (arXiv:1609.00420v1, Section 1, Conjecture 1.2):
  "In [8] it was asked whether the star minimizes von Neumann entropy among connected graphs
  of fixed order, and we conjecture this. Conjecture 1.2. For all connected graphs on n
  vertices, the minimum von Neumann entropy is attained by K_{1,n-1}."

Formalization notes:
  - Uses Mathlib's combinatorial Laplacian `SimpleGraph.lapMatrix ℝ` (`L(G) = D(G) - A(G)`),
    normalized by its trace to form the graph density matrix `ρ(G) = (1 / tr L(G)) • L(G)`.
  - `isHermitian_densityMatrix` proves `(densityMatrix G).IsHermitian` using
    `SimpleGraph.isHermitian_lapMatrix` and `Matrix.IsHermitian.smul`.
  - `vonNeumannEntropy G` computes `∑ i, Real.negMulLog (eigenvalues ρ(G) i) / Real.log 2`,
    using Mathlib's `Real.negMulLog` (so `0 * log 0 = 0`, matching `-∑ λ_i log_2 λ_i`).
  - `starGraphFin n hn` constructs `K_{1, n-1}` on `Fin n` via `SimpleGraph.starGraph`.
  - `StarMinimizesVonNeumannEntropy` states Conjecture 1.2 for all connected simple graphs on
    `n ≥ 2` vertices.
  - Sanity theorems verify `isHermitian_densityMatrix`, `starGraphFin_connected`, and
    `starGraphFin_deg_center`.
-/

namespace DriveCurated.Batch190.FM576

/-- Combinatorial Laplacian density matrix `ρ(G) = (tr L(G))⁻¹ • L(G)` over `ℝ`. -/
noncomputable def densityMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  letI := Classical.decRel G.Adj
  ((G.lapMatrix ℝ).trace)⁻¹ • G.lapMatrix ℝ

/-- `densityMatrix G` is real Hermitian (symmetric). -/
theorem isHermitian_densityMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    (densityMatrix G).IsHermitian := by
  let := Classical.decRel G.Adj
  unfold densityMatrix
  exact (G.isHermitian_lapMatrix ℝ).smul (star_trivial _)

/-- Von Neumann entropy `S(G) = -∑ᵢ λᵢ log₂ λᵢ` of the normalized combinatorial Laplacian `ρ(G)`
(with `0 log₂ 0 = 0` handled natively by `Real.negMulLog`). -/
noncomputable def vonNeumannEntropy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.negMulLog ((isHermitian_densityMatrix G).eigenvalues i) / Real.log 2

/-- The star graph `K_{1, n-1}` on `n ≥ 2` vertices with center `0 : Fin n`. -/
abbrev starGraphFin (n : ℕ) (hn : 2 ≤ n) : SimpleGraph (Fin n) :=
  SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)

/--
**Open Conjecture (`arXiv:1609.00420v1`, Section 1, Conjecture 1.2):**
Among all connected simple graphs on `n ≥ 2` vertices, the star graph `K_{1, n-1}` minimizes the
combinatorial Laplacian von Neumann entropy `S(G)`.
-/
def StarMinimizesVonNeumannEntropy : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)),
    G.Connected → vonNeumannEntropy (starGraphFin n hn) ≤ vonNeumannEntropy G

/-! ### Sanity Theorems -/

/-- The star graph `K_{1, n-1}` on `n ≥ 2` vertices is connected. -/
theorem starGraphFin_connected (n : ℕ) (hn : 2 ≤ n) :
    (starGraphFin n hn).Connected :=
  SimpleGraph.connected_starGraph (⟨0, by omega⟩ : Fin n)

/-- The center vertex of `K_{1, n-1}` has degree `n - 1`. -/
theorem starGraphFin_deg_center (n : ℕ) (hn : 2 ≤ n) :
    (starGraphFin n hn).degree ⟨0, by omega⟩ = n - 1 := by
  rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]

/-- Peripheral vertices of `K_{1, n-1}` have degree `1`. -/
theorem starGraphFin_deg_leaf (n : ℕ) (hn : 2 ≤ n) (v : Fin n) (hv : v ≠ ⟨0, by omega⟩) :
    (starGraphFin n hn).degree v = 1 :=
  SimpleGraph.degree_starGraph_of_ne_center hv

end DriveCurated.Batch190.FM576
