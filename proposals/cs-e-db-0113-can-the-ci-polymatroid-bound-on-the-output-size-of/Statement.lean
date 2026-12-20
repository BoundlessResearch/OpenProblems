/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B124db-DB666): can the
CI-polymatroid bound on the output size of a full conjunctive query be strictly smaller than the
polymatroid bound?

Sources: M. Abo Khamis, H. Q. Ngo and D. Suciu, "Query Optimization and Evaluation via
Information Theory: A Tutorial", arXiv:2604.04893, Section 10: "Are there example queries and
statistics where the CI-polymatroid bound ... is strictly better than the polymatroid bound?" (with a
footnote that there is no gain for the 4-cycle query); first posed by M. Abo Khamis in Dagstuhl
Reports 12(7), Seminar 22301, Section 3.1.

What `Goal` states: there are a full conjunctive query `Q` on variables `Fin n` and degree
statistics such that some number `B` bounds `h(V)` for every polymatroid that satisfies the
statistics and the conditional-independence (CI) constraints implied by the query structure, while
some polymatroid that satisfies the statistics alone has `h(V) > B`. (In log scale, the
CI-polymatroid bound is then strictly below the polymatroid bound.)

Modelling choices:
* Statistics are degree constraints `h(Y) - h(X) ≤ d` with `X ⊆ Y` and `Y` inside an atom
  (cardinality constraints are `X = ∅`), and every atom carries a cardinality constraint, so both
  bounds are finite. Statistics are restricted to degree constraints: a "yes" here answers the
  source's question, but a "no" would not cover the ℓp-norm statistics the tutorial also allows.
* The CI constraints are the global Markov conditions of the primal (Gaifman) graph: whenever `S`
  separates `A` from `B` in the primal graph (pairwise disjoint, and no path from `A` to `B`
  avoids `S`), `h(A ∪ S) + h(B ∪ S) = h(A ∪ B ∪ S) + h(S)`. These hold for the entropy of the uniform
  distribution on the query output, which factorises over the atoms (eqs. 79–80 of the tutorial;
  its example is the 4-cycle, where `X ⊥ Z | Y W`).
* Polymatroids are real set functions with `h(∅) = 0`, monotone and submodular.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Powerset

namespace Boundless.Problems.Curated.CiPolymatroidBoundStrictGap

/-- A full conjunctive query on variables `Fin n`: a list of atoms covering every variable. -/
structure FullCQ (n : ℕ) where
  atoms : List (Finset (Fin n))
  cover : ∀ v : Fin n, ∃ e ∈ atoms, v ∈ e

/-- A degree constraint `h(Y) - h(X) ≤ bound` with `X ⊆ Y`. -/
structure DegreeConstraint (n : ℕ) where
  X : Finset (Fin n)
  Y : Finset (Fin n)
  sub : X ⊆ Y
  bound : ℝ
  nonneg : 0 ≤ bound

/-- Valid statistics: each constraint lives inside an atom, and each atom has a cardinality
constraint. -/
def ValidStats {n : ℕ} (Q : FullCQ n) (stats : List (DegreeConstraint n)) : Prop :=
  (∀ dc ∈ stats, ∃ e ∈ Q.atoms, dc.Y ⊆ e) ∧
  (∀ e ∈ Q.atoms, ∃ dc ∈ stats, dc.X = ∅ ∧ dc.Y = e)

/-- Polymatroid: normalised, monotone, submodular. -/
def IsPolymatroid (n : ℕ) (h : Finset (Fin n) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ A B : Finset (Fin n), A ⊆ B → h A ≤ h B) ∧
  (∀ A B : Finset (Fin n), h (A ∪ B) + h (A ∩ B) ≤ h A + h B)

/-- `h` satisfies the statistics. -/
def SatisfiesStats {n : ℕ} (stats : List (DegreeConstraint n)) (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ dc ∈ stats, h dc.Y - h dc.X ≤ dc.bound

/-- Adjacency in the primal graph of `Q`. -/
def PrimalAdj {n : ℕ} (Q : FullCQ n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ e ∈ Q.atoms, u ∈ e ∧ v ∈ e

/-- A nonempty walk in the primal graph none of whose vertices lies in `S`. -/
def WalkAvoiding {n : ℕ} (Q : FullCQ n) (S : Finset (Fin n)) : List (Fin n) → Prop
  | [] => False
  | [u] => u ∉ S
  | u :: v :: rest => u ∉ S ∧ PrimalAdj Q u v ∧ WalkAvoiding Q S (v :: rest)

/-- `S` separates `A` from `B` in the primal graph. -/
def Separates {n : ℕ} (Q : FullCQ n) (A B S : Finset (Fin n)) : Prop :=
  Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
  ∀ (p : List (Fin n)) (u v : Fin n),
    p.head? = some u → p.getLast? = some v → u ∈ A → v ∈ B → ¬ WalkAvoiding Q S p

/-- `h` satisfies the CI constraints of the query structure. -/
def SatisfiesQueryCI {n : ℕ} (Q : FullCQ n) (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ A B S : Finset (Fin n), Separates Q A B S → h (A ∪ S) + h (B ∪ S) = h (A ∪ B ∪ S) + h S

/-- Some query and statistics have CI-polymatroid bound strictly below the polymatroid bound. -/
def Goal : Prop :=
  ∃ (n : ℕ) (Q : FullCQ n) (stats : List (DegreeConstraint n)), ValidStats Q stats ∧
    ∃ B : ℝ,
      (∀ h : Finset (Fin n) → ℝ,
        IsPolymatroid n h → SatisfiesStats stats h → SatisfiesQueryCI Q h → h Finset.univ ≤ B) ∧
      (∃ h : Finset (Fin n) → ℝ, IsPolymatroid n h ∧ SatisfiesStats stats h ∧ B < h Finset.univ)

end Boundless.Problems.Curated.CiPolymatroidBoundStrictGap
