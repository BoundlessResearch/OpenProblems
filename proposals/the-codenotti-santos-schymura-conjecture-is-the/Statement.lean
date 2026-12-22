/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B137fm-CG470): the
Codenotti–Santos–Schymura covering-radius conjecture for non-hollow lattice polytopes.

Question: the covering radius of a convex body `K ⊆ ℝ^d` with respect to a lattice `Λ` is the
least `μ ≥ 0` with `μ·K + Λ = ℝ^d` (the dilates of `K` by `μ`, translated over `Λ`, cover
space). A lattice polytope is non-hollow if it has a lattice point in its interior. Codenotti,
Santos and Schymura (The covering radius and a discrete surface area for non-hollow simplices,
arXiv:1903.02866, Discrete Comput. Geom. 2022) conjecture: "We conjecture a general upper bound
of `d/2` in dimension `d`, achieved by the 'standard terminal simplices' and direct sums of
them." Is it true that every non-hollow lattice `d`-polytope `P` satisfies
`μ(P, ℤ^d) ≤ d/2`? They prove this for `d ≤ 3`; it is open for every `d ≥ 4`. The conjecture is
equivalent to a conjecture of González-Merino and Schymura on the covering minima of the
standard terminal simplex.

What `Goal` states: for every `d ≥ 1` and every non-hollow lattice `d`-polytope `P ⊆ ℝ^d`, the
covering radius `coveringRadius P` is at most `d/2`.

Formalisation choices:
* `ℝ^d` is `Fin d → ℝ` with the product topology; the integer lattice `ℤ^d` is the image of
  `Fin d → ℤ` under coordinatewise coercion (`latticePt`). The covering radius is an affine,
  norm-independent notion, so no inner-product structure is needed.
* A *lattice `d`-polytope* is the convex hull of finitely many integer points that is
  full-dimensional, encoded as `interior P` nonempty (full dimension in `ℝ^d` is exactly nonempty
  interior). This replaces the earlier defective model, in which the covering radius was a free
  real field unrelated to `P` or `d`, making the bound trivially false.
* `Covers P ρ` says `ρ • P + ℤ^d = ℝ^d`: every point of `ℝ^d` is `ρ • p + z` for some `p ∈ P`
  and integer vector `z`. `coveringRadius P` is `sInf {ρ ≥ 0 | Covers P ρ}`, the least such `ρ`
  (the infimum equals the attained minimum, since covering by a compact set is a closed
  condition); whether stated as `min` or `inf`, the bound `≤ d/2` is the same statement.
* Non-hollow is `∃ z : ℤ^d, latticePt z ∈ interior P`.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Instances.Real.Lemmas

namespace Boundless.Problems.Curated.NonHollowCoveringRadius

/-- `ℝ^d`, coordinates indexed by `Fin d`, with the product topology and `ℝ`-vector structure. -/
abbrev Sp (d : ℕ) := Fin d → ℝ

/-- The real point of `ℝ^d` with integer coordinates `z`; the image gives the lattice `ℤ^d`. -/
def latticePt {d : ℕ} (z : Fin d → ℤ) : Sp d := fun i => (z i : ℝ)

/-- `P` is a (full-dimensional) lattice `d`-polytope: the convex hull of a finite set of integer
points, with nonempty interior. -/
def IsLatticePolytope (d : ℕ) (P : Set (Sp d)) : Prop :=
  (∃ V : Finset (Fin d → ℤ), P = convexHull ℝ (latticePt '' (V : Set (Fin d → ℤ)))) ∧
    (interior P).Nonempty

/-- `P` is non-hollow: its interior contains a lattice point. -/
def NonHollow {d : ℕ} (P : Set (Sp d)) : Prop :=
  ∃ z : Fin d → ℤ, latticePt z ∈ interior P

/-- `ρ ≥ 0` is a covering factor for `P`: the dilates `ρ • P` translated by `ℤ^d` cover all of
`ℝ^d`, i.e. `ρ • P + ℤ^d = ℝ^d`. -/
def Covers {d : ℕ} (P : Set (Sp d)) (ρ : ℝ) : Prop :=
  ∀ x : Sp d, ∃ p ∈ P, ∃ z : Fin d → ℤ, x = ρ • p + latticePt z

/-- The covering radius `μ(P, ℤ^d)`: the least nonnegative `ρ` with `ρ • P + ℤ^d = ℝ^d`. -/
noncomputable def coveringRadius {d : ℕ} (P : Set (Sp d)) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ Covers P ρ}

/-- Codenotti–Santos–Schymura conjecture: every non-hollow lattice `d`-polytope has covering
radius at most `d/2`. -/
def Goal : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∀ P : Set (Sp d),
      IsLatticePolytope d P → NonHollow P →
        coveringRadius P ≤ (d : ℝ) / 2

end Boundless.Problems.Curated.NonHollowCoveringRadius
