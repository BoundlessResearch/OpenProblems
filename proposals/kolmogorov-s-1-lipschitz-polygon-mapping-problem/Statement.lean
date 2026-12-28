import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Open Problem CG611: Kolmogorov's 1-Lipschitz Polygon Mapping Question for Compact Planar Sets

Primary source: Attila Gáspár, "On a question of Kolmogorov", `arXiv:2501.00415v2` [math.CA]
(March 2025, to appear in Israel J. Math.), Abstract, Section 1 (Question 1, Definition 1,
Definition 2, Corollary 1).
Confirmed still open in Attila Gáspár, "Solution of Laczkovich's Lipschitz mapping problem",
`arXiv:2610.38834v2` (November 2026), Section 1.

In 1932, Kolmogorov asked whether every bounded measurable planar set `A ⊂ ℝ²` can be mapped
onto a polygon by a `1`-Lipschitz map with arbitrarily small Lebesgue measure loss `ε > 0`.
While Balka, Elekes, and Máthé (2013, `arXiv:1210.5758v2`) constructed a bounded open
simply connected counterexample, Kolmogorov's question remains open when restricted to
compact sets `K ⊂ ℝ²` (and, by Balka–Elekes–Máthé and Gáspár Corollary 1, is equivalent
to the corresponding small-displacement "distance Kolmogorov" property for all compact
sets in `ℝ²`).

Here, following Gáspár (`arXiv:2501.00415v2`, Definition 1), a bounded planar set `P ⊂ ℝ²`
is a polygon (`IsPolygon P`) if its topological boundary `frontier P` can be covered by
finitely many affine lines `{x : ℝ² | ∑ j, u i j * x j = c i}` with nonzero normals `u i ≠ 0`.
-/

namespace DriveCurated.Batch207.CG611

open scoped MeasureTheory ENNReal
open MeasureTheory

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A set `P ⊂ ℝ²` is a polygon (bounded polyhedron in `ℝ²`; Gáspár `arXiv:2501.00415v2`,
    Section 1, Definition 1) if `P` is bounded and its topological boundary `frontier P` can be
    covered by finitely many affine lines `{x : Plane | ∑ j : Fin 2, u i j * x j = c i}` with
    nonzero normal vectors `u i ≠ 0`. -/
def IsPolygon (P : Set Plane) : Prop :=
  Bornology.IsBounded P ∧
  ∃ (m : ℕ) (u : Fin m → Plane) (c : Fin m → ℝ),
    (∀ i, u i ≠ 0) ∧
    frontier P ⊆ ⋃ i, {x : Plane | ∑ j : Fin 2, u i j * x j = c i}

/-- **Open Problem CG611** (Kolmogorov 1932; Attila Gáspár, `arXiv:2501.00415v2`, Abstract and
    Section 1 Question 1 / Definition 2):
    For every compact set `K ⊂ ℝ²` and every `ε > 0`, does there exist a `1`-Lipschitz map
    `f : K → ℝ²` (`LipschitzOnWith 1 f K`) whose image `f '' K` is a polygon (`IsPolygon`) and
    satisfies `λ(f(K)) ≥ λ(K) - ε` (`volume K ≤ volume (f '' K) + ENNReal.ofReal ε`)? -/
def KolmogorovCompactPolygonConjecture : Prop :=
  ∀ K : Set Plane, IsCompact K →
    ∀ ε : ℝ, 0 < ε →
      ∃ f : Plane → Plane,
        LipschitzOnWith 1 f K ∧
        IsPolygon (f '' K) ∧
        volume K ≤ volume (f '' K) + ENNReal.ofReal ε

/-- Sanity check 1: the empty set is a polygon (`0` bounding lines). -/
theorem isPolygon_empty : IsPolygon (∅ : Set Plane) := by
  refine ⟨Bornology.isBounded_empty, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
  rw [frontier_empty]
  exact Set.empty_subset _

/-- Sanity check 2: every singleton `{p}` in `ℝ²` is a (degenerate) polygon covered by one
    line `{x | x 0 = p 0}`. -/
theorem isPolygon_singleton (p : Plane) : IsPolygon ({p} : Set Plane) := by
  refine ⟨Bornology.isBounded_singleton, 1,
    fun _ => (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane), fun _ => p 0, ?_, ?_⟩
  · intro _ h
    change (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane) = (0 : Plane) at h
    have h0 := congrArg (fun q : Plane => q 0) h
    rw [PiLp.single_eq_same] at h0
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  · intro x hx
    have hx' : x = p := by
      have hcl : x ∈ closure ({p} : Set Plane) := frontier_subset_closure hx
      rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hcl
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    change ∑ j : Fin 2, (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane) j * x j = p 0
    rw [hx', Fin.sum_univ_two]
    simp

/-- Sanity check 3: Kolmogorov's `1`-Lipschitz polygon approximation property holds trivially
    (via `id`) whenever `K` is already a polygon. -/
theorem kolmogorov_holds_for_polygon (K : Set Plane) (hK : IsPolygon K) :
    ∀ ε : ℝ, 0 < ε →
      ∃ f : Plane → Plane,
        LipschitzOnWith 1 f K ∧
        IsPolygon (f '' K) ∧
        volume K ≤ volume (f '' K) + ENNReal.ofReal ε := by
  intro ε _
  refine ⟨id, ?_, ?_, ?_⟩
  · exact (lipschitzOnWith_univ.mpr LipschitzWith.id).mono (Set.subset_univ K)
  · simpa only [Set.image_id] using hK
  · rw [Set.image_id]
    exact le_self_add

end DriveCurated.Batch207.CG611
