/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136fm-CG469): does the
homotopy type of the intrinsic Čech complex `Č(S^n; r)` change only countably many times as the
scale `r` ranges over `(0, π)`?

Conjecture (Adams, Jauhari and Mallick, "Homotopy connectivity of Čech complexes of spheres",
arXiv:2502.00122v2, Discrete Comput. Geom. 76 (2026), no. 3, Conjecture 8.2). The authors prove
that for every `n ≥ 1` the homotopy type of `Č(S^n; r)` (geodesic metric, open balls of radius `r`)
changes infinitely many times as `r` varies over `(0, π)`, and conjecture that it changes only
countably many times.

Abstract (verbatim): "Our bounds imply the new result that for n ≥ 1, the homotopy type of the Čech
complex of S^n at scale r changes infinitely many times as r varies over (0,π); we conjecture only
countably many times."

This is the sibling of Conjecture 8.4 from the same paper, which asks whether every `Č(S^n; r)` has
the homotopy type of a finite CW complex and is recorded on the site as `CS-F-CG-0126`. The present
record is the distinct Conjecture 8.2.

What `Goal` states: for every `n ≥ 1`, the set of scales `r ∈ (0, π)` at which the homotopy type of
`Č(S^n; r)` changes is countable. A scale `r` is a point of change when the homotopy type is not
locally constant there, i.e. there is no `δ > 0` for which all `Č(S^n; r₁)`, `Č(S^n; r₂)` with
`r₁, r₂ ∈ (0, π)` within `δ` of `r` are mutually homotopy equivalent.

Caveats and formalisation choices:
* The proven result is that this set of change scales is infinite (for every `n ≥ 1`); the open
  content is that it is nonetheless at most countable. `Goal` states exactly the countability claim.
* The Čech complex, its geometric realization, and the weak topology are modelled exactly as in the
  sibling record `CS-F-CG-0126` (`Boundless.Problems.Curated.CechSphereFiniteCW`): geodesic distance
  is `arccos ⟨x, y⟩` (inner product clamped to `[−1, 1]`); simplices are finite nonempty `s ⊆ S^n`
  with a common point `z` at distance `< r` from all of `s` (open balls); the realization is the
  finitely supported barycentric weights with support a simplex, carrying the coherent (weak)
  topology.
* "Homotopy type changes at `r`" is formalised as "not locally constant up to homotopy equivalence
  at `r`", using `ContinuousMap.HomotopyEquiv` as homotopy equivalence; this is the standard reading
  of a filtration's homotopy type changing at a scale.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finsupp.Defs
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Data.Set.Countable
import Mathlib.Order.Interval.Set.Basic

open BigOperators

namespace Boundless.Problems.Curated.CechSphereCountableChanges

/-- The unit sphere `S^n ⊆ ℝ^{n+1}`. -/
abbrev UnitSphere (n : ℕ) : Type := {x : Fin (n + 1) → ℝ // ∑ i, x i ^ 2 = 1}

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

/-- `|Č(S^n; r₁)|` and `|Č(S^n; r₂)|` are homotopy equivalent. -/
def homotopyEquivAt (n : ℕ) (r₁ r₂ : ℝ) : Prop :=
  Nonempty (@ContinuousMap.HomotopyEquiv
    (Realization (UnitSphere n) (cechSimplices n r₁))
    (Realization (UnitSphere n) (cechSimplices n r₂))
    (weakTopology (UnitSphere n) (cechSimplices n r₁))
    (weakTopology (UnitSphere n) (cechSimplices n r₂)))

/-- The homotopy type of `Č(S^n; r)` changes at scale `r`: it is not locally constant (up to
homotopy equivalence) at `r` within `(0, π)`. -/
def changesAt (n : ℕ) (r : ℝ) : Prop :=
  ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ r₁ r₂ : ℝ,
      r₁ ∈ Set.Ioo (0 : ℝ) Real.pi → r₂ ∈ Set.Ioo (0 : ℝ) Real.pi →
      |r₁ - r| < δ → |r₂ - r| < δ → homotopyEquivAt n r₁ r₂

/-- Conjecture 8.2: for every `n ≥ 1`, the homotopy type of `Č(S^n; r)` changes at only countably
many scales `r ∈ (0, π)`. -/
def Goal : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    {r : ℝ | r ∈ Set.Ioo (0 : ℝ) Real.pi ∧ changesAt n r}.Countable

end Boundless.Problems.Curated.CechSphereCountableChanges
