/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B154ai-AS1270): is every
intrinsic open Čech complex `Č(S^n; r)` homotopy equivalent to a finite CW complex?

Question (Adams, Jauhari and Mallick, "Homotopy connectivity of Čech complexes of spheres",
arXiv:2502.00122v2, Discrete Comput. Geom. 2026, Conjecture 8.4): for every `n ≥ 1` and `r > 0`,
is the Čech complex of `S^n` (geodesic metric, open balls of radius `r`) homotopy equivalent to a
finite CW complex? Known for `n = 1` (all `r`) and for `r < π/2` (nerve lemma); false with closed
balls.

What `Goal` states: for every `n ≥ 1` and `r > 0`, the geometric realization of `Č(S^n; r)` with
the weak topology is homotopy equivalent to some space built from the empty space by attaching
finitely many cells.

Caveats and formalisation choices:
* `Goal` includes the known cases `n = 1` and `r < π/2`; the open content is `n ≥ 2`, `r ≥ π/2`.
* Geodesic distance is `arccos ⟨x, y⟩` (inner product clamped to `[−1, 1]`); simplices are finite
  nonempty `s ⊆ S^n` with a common point `z` at distance `< r` from all of `s` (open balls).
* The realization consists of finitely supported barycentric weights with support a simplex; its
  topology is the coherent (weak) topology, the supremum of the topologies coinduced from the closed
  simplices, each carrying the Euclidean topology of barycentric coordinates.
* Finite CW complexes are modelled as spaces obtained from `∅` by finitely many cell attachments
  (`0`-cells as disjoint points, `(k+1)`-cells as adjunction quotients along continuous `S^k → X`),
  with `ContinuousMap.HomotopyEquiv` as homotopy equivalence.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finsupp.Defs
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Constructions.SumProd

open BigOperators

namespace Boundless.Problems.Curated.CechSphereFiniteCW

/-- The unit sphere `S^n ⊆ ℝ^{n+1}`. -/
abbrev UnitSphere (n : ℕ) : Type := {x : Fin (n + 1) → ℝ // ∑ i, x i ^ 2 = 1}

/-- The closed disk `D^k ⊆ ℝ^k`. -/
abbrev ClosedDisk (k : ℕ) : Type := {x : Fin k → ℝ // ∑ i, x i ^ 2 ≤ 1}

/-- The empty space. -/
abbrev EmptySpace : Type := {_x : ℝ // False}

/-- Boundary inclusion `S^k → D^{k+1}`. -/
def sphereToDisk {k : ℕ} (x : UnitSphere k) : ClosedDisk (k + 1) := ⟨x.1, le_of_eq x.2⟩

/-- Geodesic distance `arccos ⟨x, y⟩` on `S^n`. -/
noncomputable def geoDist {n : ℕ} (x y : UnitSphere n) : ℝ :=
  Real.arccos (max (-1) (min 1 (∑ i, x.1 i * y.1 i)))

/-- Simplices of `Č(S^n; r)`: finite nonempty sets whose open `r`-balls share a point. -/
def cechSimplices (n : ℕ) (r : ℝ) : Set (Finset (UnitSphere n)) :=
  {s | s.Nonempty ∧ ∃ z : UnitSphere n, ∀ x ∈ s, geoDist x z < r}

/-- Points of the geometric realization `|K|`. -/
def Realization (V : Type) (K : Set (Finset V)) : Type :=
  {f : V →₀ ℝ // (∀ v, 0 ≤ f v) ∧ (∑ v ∈ f.support, f v = 1) ∧ f.support ∈ K}

/-- The closed simplex `|s| ⊆ |K|`. -/
def ClosedSimplex (V : Type) (K : Set (Finset V)) (s : Finset V) : Type :=
  {f : Realization V K // f.1.support ⊆ s}

/-- Euclidean topology on `|s|` via barycentric coordinates. -/
@[instance_reducible]
def simplexTopology (V : Type) (K : Set (Finset V)) (s : Finset V) :
    TopologicalSpace (ClosedSimplex V K s) :=
  TopologicalSpace.induced (fun f : ClosedSimplex V K s => fun v : s => f.1.1 v.1) inferInstance

/-- The weak (coherent) topology on `|K|`. -/
@[instance_reducible]
def weakTopology (V : Type) (K : Set (Finset V)) : TopologicalSpace (Realization V K) :=
  ⨆ s : K, TopologicalSpace.coinduced (Subtype.val : ClosedSimplex V K s.1 → Realization V K)
    (simplexTopology V K s.1)

/-- Relation generating the adjunction space `X ∪_f D^{k+1}`. -/
inductive AttachRel {X : Type} {k : ℕ} (f : UnitSphere k → X) :
    X ⊕ ClosedDisk (k + 1) → X ⊕ ClosedDisk (k + 1) → Prop
  | attach (s : UnitSphere k) : AttachRel f (Sum.inl (f s)) (Sum.inr (sphereToDisk s))
  | refl (a : X ⊕ ClosedDisk (k + 1)) : AttachRel f a a
  | symm {a b} : AttachRel f a b → AttachRel f b a
  | trans {a b c} : AttachRel f a b → AttachRel f b c → AttachRel f a c

/-- Setoid of the adjunction space. -/
def attachSetoid {X : Type} {k : ℕ} (f : UnitSphere k → X) : Setoid (X ⊕ ClosedDisk (k + 1)) where
  r := AttachRel f
  iseqv := ⟨AttachRel.refl, AttachRel.symm, AttachRel.trans⟩

/-- Finite cell complexes: from `∅`, attach finitely many cells. -/
inductive IsFiniteCW : (X : Type) → [TopologicalSpace X] → Prop
  | empty : IsFiniteCW EmptySpace
  | addZeroCell {X : Type} [TopologicalSpace X] : IsFiniteCW X → IsFiniteCW (X ⊕ ClosedDisk 0)
  | addCell {X : Type} [TopologicalSpace X] (k : ℕ) (f : UnitSphere k → X) :
      Continuous f → IsFiniteCW X → IsFiniteCW (Quotient (attachSetoid f))

/-- Conjecture 8.4: `|Č(S^n; r)|` has the homotopy type of a finite CW complex. -/
def Goal : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r →
    ∃ (W : Type) (tW : TopologicalSpace W), @IsFiniteCW W tW ∧
      Nonempty (@ContinuousMap.HomotopyEquiv (Realization (UnitSphere n) (cechSimplices n r)) W
        (weakTopology (UnitSphere n) (cechSimplices n r)) tW)

end Boundless.Problems.Curated.CechSphereFiniteCW
