/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B173ai-AS1457): for
`k ≥ 3` and `k ≤ m ≤ 2k - 2`, does every `n = k·m`-vertex graph with no `K_k`-factor have
adjacency spectral radius at most that of `H_{n,k} = K_{k-2} ∨ (K_{n-k+1} ∪ K_1)`, with equality
only for `G ≅ H_{n,k}`?

Source: C. Duan, T. Han and L.-P. Zhang, "Spectral Extremal Graphs without a K_k-Factor"
(arXiv:2609.21529v1, 2026-09-18), Problem 1.2. Theorem 1.1 proves `ρ(G) ≤ ρ(H_{n,k})` (with
equality iff `G ≅ H_{n,k}`) for all `k ≥ 3` and `m ≥ 2k - 1`; Problem 1.2 leaves the smaller-order
regime `k ≤ m ≤ 2k - 2` open.

What `Goal` states: for all `k ≥ 3` and all `m` with `k ≤ m ≤ 2k - 2`, every simple graph `G` on
`Fin (k * m)` with no `K_k`-factor satisfies `spectralRadius G ≤ spectralRadius (extremalH (k*m) k)`
and attains equality only when `G` is isomorphic to `extremalH (k * m) k`.

Formalisation choices:
* `spectralRadius G` is the adjacency spectral radius `ρ(G) = sup { ⟨v, A(G) v⟩ : ‖v‖₂ = 1 }`
  written as the supremum of the Rayleigh quotient over unit vectors (`∑ i, v i ^ 2 = 1`). This set
  is nonempty (any standard basis vector gives a value, `0`, since `A(G)` has zero diagonal) and
  bounded above (by the maximum degree), so the `sSup` is the genuine largest eigenvalue of the real
  symmetric matrix `A(G)` by the spectral theorem — not a junk default value.
* `HasKkFactor k m G` holds iff the `k*m` vertices split into `m` disjoint `K_k`'s: there is an
  equivalence `Fin m × Fin k ≃ Fin (k*m)` making every block `{(b, ·)}` a clique.
* `extremalH n k = K_{k-2} ∨ (K_{n-k+1} ∪ K_1)`: vertices `0, …, n-2` form a clique and vertex `n-1`
  is joined only to `0, …, k-3`; this is the conjectured extremal graph (vertex `n-1` has degree
  `k-2 < k-1`, so it lies in no `K_k` and `H_{n,k}` has no `K_k`-factor).
* Regime fix: the open regime of Problem 1.2 is `k ≤ m ≤ 2k - 2` (the lower bound is `m ≥ k`, not
  `m ≥ 2`); the range `2 ≤ m < k` lies outside the conjecture and is not asserted here.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Boundless.Problems.Curated.SpectralExtremalNoKkFactor

/-- Adjacency matrix `A(G) ∈ ℝ^{n×n}` of a simple graph `G` on `Fin n`. -/
noncomputable def adjMat {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

/-- Adjacency spectral radius `ρ(G) = sup { ⟨v, A(G) v⟩ : ∑ i, v i ^ 2 = 1 }`. -/
noncomputable def spectralRadius {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin n → ℝ, (∑ i, v i ^ 2) = 1 ∧
    r = ∑ i : Fin n, ∑ j : Fin n, v i * adjMat G i j * v j }

/-- `G` on `k*m` vertices has a `K_k`-factor: its vertices partition into `m` cliques of size `k`. -/
def HasKkFactor (k m : ℕ) (G : SimpleGraph (Fin (k * m))) : Prop :=
  ∃ e : Fin m × Fin k ≃ Fin (k * m),
    ∀ (b : Fin m) (i j : Fin k), i ≠ j → G.Adj (e (b, i)) (e (b, j))

/-- The conjectured extremal graph `H_{n,k} = K_{k-2} ∨ (K_{n-k+1} ∪ K_1)` on `Fin n`, realised here
    as: `{0, …, n-2}` form a clique (of size `n-1`) and vertex `n-1` is adjacent only to `{0, …, k-3}`
    (the `k-2` apex vertices). -/
def extremalH (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((u.val < n - 1 ∧ v.val < n - 1) ∨
     (u.val = n - 1 ∧ v.val + 2 < k) ∨
     (v.val = n - 1 ∧ u.val + 2 < k))
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- **Spectral Extremal `K_k`-Factor Conjecture, open regime `k ≤ m ≤ 2k - 2` (Problem 1.2)**:
    for all `k ≥ 3` and `k ≤ m ≤ 2k - 2`, every simple graph `G` on `n = k·m` vertices with no
    `K_k`-factor satisfies `ρ(G) ≤ ρ(H_{k·m, k})`, with equality only for `G ≅ H_{k·m, k}`. -/
def Goal : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → k ≤ m → m ≤ 2 * k - 2 →
  ∀ (G : SimpleGraph (Fin (k * m))),
    ¬ HasKkFactor k m G →
    spectralRadius G ≤ spectralRadius (extremalH (k * m) k) ∧
    (spectralRadius G = spectralRadius (extremalH (k * m) k) →
      Nonempty (G ≃g extremalH (k * m) k))

end Boundless.Problems.Curated.SpectralExtremalNoKkFactor
