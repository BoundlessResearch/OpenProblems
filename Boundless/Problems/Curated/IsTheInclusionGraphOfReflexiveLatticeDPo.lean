import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# FM589: Inclusion-Connectivity of Reflexive Lattice d-Polytopes (d ≥ 5)

Source: Avik Chakravarty, Daebeom Choi, and Shengjing Xu,
"Counterexamples to Sato's Weak F-Equivalence Conjecture and a Gorenstein Refinement",
arXiv:2608.18054v2 [math.AG] (Aug/Sep 2026), Abstract and Section 9.1.

Let `R_d` be the graph whose vertices are unimodular equivalence classes (under
`GL_d(ℤ)`) of `d`-dimensional reflexive lattice polytopes `P = conv(V) ⊂ ℝ^d`
(`V ⊂ ℤ^d` finite, `0 ∈ int(P)`, polar dual `P°` is also a lattice polytope).
Two classes `[P]` and `[Q]` are adjacent if there exist representatives `P'` and
`Q'` in a common lattice such that `P' ⊆ Q'` or `Q' ⊆ P'` (convex-hull inclusion).

Connectedness of `R_d` is known for `d ≤ 4` (via the Kreuzer–Skarke classification
of the 473,800,776 four-dimensional reflexive polytopes) and remains open for `d ≥ 5`.
-/

namespace DriveCurated.Batch196.FM589

/-- Canonical embedding `ℤ^d → ℝ^d`. -/
def toRealVec {d : Nat} (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (v i : ℝ)

/-- Convex hull in `ℝ^d` of a finite set of lattice points `V ⊂ ℤ^d`. -/
def latticePolytopeHull {d : Nat} (V : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (toRealVec '' (V : Set (Fin d → ℤ)))

/-- Polar dual `P° = {u ∈ ℝ^d | ∀ v ∈ V, ⟨u, v⟩ ≤ 1}` of `conv(V)`. -/
def polarDual {d : Nat} (V : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {u : Fin d → ℝ | ∀ v ∈ V, (∑ i : Fin d, u i * (v i : ℝ)) ≤ 1}

/-- A finite lattice point set `V ⊂ ℤ^d` spans a reflexive `d`-dimensional lattice
    polytope iff `0` lies in the topological interior of `conv(V)` and its polar dual
    `P°` is also the convex hull of finitely many integer lattice points. -/
def IsReflexivePolytope {d : Nat} (V : Finset (Fin d → ℤ)) : Prop :=
  (0 : Fin d → ℝ) ∈ interior (latticePolytopeHull V) ∧
  ∃ W : Finset (Fin d → ℤ), polarDual V = latticePolytopeHull W

/-- Image of a finite lattice point set under a unimodular automorphism
    `U ∈ GL_d(ℤ)` (represented as a `ℤ`-linear equivalence `(Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ)`). -/
def applyUnimodular {d : Nat} (U : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ))
    (V : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  V.image U

/-- Adjacency in the inclusion graph `R_d` modulo unimodular equivalence:
    `[P] ~ [Q]` iff both are reflexive and there exists `U ∈ GL_d(ℤ)` such that
    `conv(U · P) ⊆ conv(Q)` or `conv(U · Q) ⊆ conv(P)`. -/
def ReflexiveInclusionAdj {d : Nat} (P Q : Finset (Fin d → ℤ)) : Prop :=
  IsReflexivePolytope P ∧ IsReflexivePolytope Q ∧
  ∃ U : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ),
    latticePolytopeHull (applyUnimodular U P) ⊆ latticePolytopeHull Q ∨
    latticePolytopeHull (applyUnimodular U Q) ⊆ latticePolytopeHull P

/-- **Open Problem FM589** (Reflexive-Polytope Inclusion-Connectivity Conjecture,
    Chakravarty–Choi–Xu `arXiv:2608.18054v2`, Section 9.1):
    For every dimension `d ≥ 5`, any two reflexive lattice `d`-polytopes are connected
    by a finite chain of unimodular inclusions in `R_d`. -/
def ReflexivePolytopeInclusionConnected : Prop :=
  ∀ (d : Nat) (P Q : Finset (Fin d → ℤ)),
    5 ≤ d →
    IsReflexivePolytope P →
    IsReflexivePolytope Q →
    Relation.ReflTransGen ReflexiveInclusionAdj P Q

/-- Sanity check: `ReflexiveInclusionAdj` is symmetric. -/
theorem sanity_adj_symm {d : Nat} {P Q : Finset (Fin d → ℤ)}
    (h : ReflexiveInclusionAdj P Q) : ReflexiveInclusionAdj Q P := by
  rcases h with ⟨hP, hQ, U, hsub | hsub⟩
  · exact ⟨hQ, hP, U, Or.inr hsub⟩
  · exact ⟨hQ, hP, U, Or.inl hsub⟩

/-- Sanity check: The empty set is not a reflexive polytope (since `0 ∉ ∅`). -/
theorem sanity_empty_not_reflexive (d : Nat) :
    ¬ IsReflexivePolytope (∅ : Finset (Fin d → ℤ)) := by
  intro ⟨h0, _⟩
  have hmem : (0 : Fin d → ℝ) ∈ latticePolytopeHull (∅ : Finset (Fin d → ℤ)) :=
    interior_subset h0
  simp [latticePolytopeHull] at hmem

end DriveCurated.Batch196.FM589
