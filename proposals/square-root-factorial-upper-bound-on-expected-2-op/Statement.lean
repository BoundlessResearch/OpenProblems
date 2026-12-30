import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Sqrt

/-!
# TC1378: Square-Root Factorial Upper Bound on Expected 2-Optimal TSP Tours

Source: Bodo Manthey and Jesse van Rhijn, "Counting Locally Optimal Tours in the TSP",
50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025),
LIPIcs Vol. 345, Article 73, pp. 73:1-73:17 (arXiv:2410.18650).

Conjecture 17 (Section 5, p. 73:15):
Let `G` be a complete graph on `n` vertices, with edge weights drawn independently
from `U[0, 1]` for each edge. Then the expected number of 2-optimal tours on `G` is
bounded from above by `O(sqrt(n!))`.

By symmetry of the i.i.d. `U[0, 1]` edge-weight distribution on `K_n`, each of the
`(n - 1)! / 2` undirected Hamiltonian cycles (`n >= 3`) has the same probability of
being 2-optimal, equal to the Lebesgue volume of the 2-optimality polytope
`TwoOptPolytope n` inside `[0, 1]^{E(K_n)}`.
-/

namespace Boundless.Problems.Curated.TC1378

/-- Undirected edges of the complete graph `K_n`, represented as ordered pairs `u < v`. -/
abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Symmetric edge-weight lookup for an undirected weight assignment `w : Edge n -> ℝ`. -/
noncomputable def edgeWeight {n : ℕ} (w : Edge n → ℝ) (u v : Fin n) : ℝ :=
  if h : u < v then w ⟨(u, v), h⟩
  else if h' : v < u then w ⟨(v, u), h'⟩
  else 0

/-- Next vertex along the canonical Hamiltonian cycle `0 -> 1 -> ... -> n-1 -> 0`. -/
def nextVert {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The canonical tour `0 - 1 - ... - (n-1) - 0` is 2-optimal under `w` if no 2-opt
    swap of two non-adjacent tour edges strictly decreases the total tour length. -/
def CanonicalTourIsTwoOpt {n : ℕ} (w : Edge n → ℝ) : Prop :=
  ∀ i j : Fin n,
    i ≠ j → nextVert i ≠ j → nextVert j ≠ i →
      edgeWeight w i (nextVert i) + edgeWeight w j (nextVert j) ≤
        edgeWeight w i j + edgeWeight w (nextVert i) (nextVert j)

/-- The 2-optimality polytope `P_n ⊆ [0, 1]^{E(K_n)}` for the canonical tour on `K_n`. -/
def TwoOptPolytope (n : ℕ) : Set (Edge n → ℝ) :=
  { w | (∀ e : Edge n, 0 ≤ w e ∧ w e ≤ 1) ∧ CanonicalTourIsTwoOpt w }

/-- Exact expected number of 2-optimal tours on `K_n` with i.i.d. `U[0, 1]` edge weights:
    `((n - 1)! / 2) * vol(TwoOptPolytope n)`. -/
noncomputable def expectedTwoOptTours (n : ℕ) : ℝ :=
  ((Nat.factorial (n - 1) : ℝ) / 2) * (MeasureTheory.volume (TwoOptPolytope n)).toReal

/--
**TC1378 (Manthey and van Rhijn, MFCS 2025, Conjecture 17)**:
There exists a positive constant `C` such that for all `n >= 4`, the expected number
of 2-optimal tours in `K_n` with i.i.d. `U[0, 1]` edge weights is at most `C * sqrt(n!)`.
-/
def tc1378_expected_two_opt_tours_sqrt_fact : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
    expectedTwoOptTours n ≤ C * Real.sqrt (Nat.factorial n : ℝ)

/-- Sanity witness: the constant-1 edge-weight vector lies in `TwoOptPolytope 4`. -/
theorem tc1378_sanity_witness : (fun _ : Edge 4 => (1 : ℝ)) ∈ TwoOptPolytope 4 := by
  refine ⟨fun _ => ⟨by norm_num, le_rfl⟩, ?_⟩
  intro i j hij h1 h2
  have hne1 : i ≠ nextVert i := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [nextVert] at hval
    have hi : i.val < 4 := i.isLt
    omega
  have hne2 : j ≠ nextVert j := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [nextVert] at hval
    have hj : j.val < 4 := j.isLt
    omega
  have hne3 : nextVert i ≠ nextVert j := by
    intro heq
    apply hij
    have hval := congrArg Fin.val heq
    dsimp [nextVert] at hval
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    exact Fin.ext (by omega)
  have hew : ∀ u v : Fin 4, u ≠ v → edgeWeight (fun _ : Edge 4 => (1 : ℝ)) u v = 1 := by
    intro u v huv
    unfold edgeWeight
    rcases lt_trichotomy u v with hlt | heq | hgt
    · simp [hlt]
    · exact absurd heq huv
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      simp [hnot, hgt]
  rw [hew i (nextVert i) hne1, hew j (nextVert j) hne2, hew i j hij, hew (nextVert i) (nextVert j) hne3]

end Boundless.Problems.Curated.TC1378
