import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Open Problem SE989: Single Quadratic Multiplier SOS Certificate for Nonnegative Quaternary Quartics

Primary source: Dmitrii V. Pasechnik,
"An efficient sum of squares nonnegativity certificate for quaternary quartic",
`arXiv:1511.03473v4` [math.AG] (originally Nov 2015; v4 updated 18 Mar 2026),
Abstract and Section 1.

Write a nonnegative quaternary quartic form `f ∈ P_{4,4}` with a real zero `(0,0,0,1)` as
`f(x, y, z, u) = a(x, y, z) u² + 2 b(x, y, z) u + c(x, y, z)`, where `a, b, c` are ternary
forms of degrees `2, 3, 4`. Pasechnik proved (using Hilbert's 1893 theorem on the discriminant
`Δ = a c - b² ∈ P_{3,6}`) that there always exist two quadratic forms `q, q'` such that
`q q' f` is a sum of squares (SOS) of quaternary quartics (`Σ_{4,8}`). He left open whether
a single quadratic multiplier `q` always suffices and conjectured specifically that `q = a`
always suffices, i.e., `a f ∈ Σ_{4,6}` (a sum of squares of homogeneous quaternary cubics).
-/

namespace DriveCurated.Batch232.SE989

open BigOperators MvPolynomial

/-- Canonical inclusion `ℝ[x₀, x₁, x₂] →+* ℝ[x₀, x₁, x₂, u]` sending `xᵢ ↦ xᵢ` (with `u = X 3`). -/
noncomputable def embed34 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.rename Fin.castSucc

/-- Quaternary quartic `f(x, u) = a(x) u² + 2 b(x) u + c(x)` assembled from ternary forms
    `a, b, c` of degrees `2, 3, 4` respectively. -/
noncomputable def quarticFromABC (a b c : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 4) ℝ :=
  embed34 a * (MvPolynomial.X 3) ^ 2 + 2 * embed34 b * MvPolynomial.X 3 + embed34 c

/-- A multivariate polynomial is globally nonnegative on `ℝⁿ`. -/
def IsNonnegForm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x p

/-- A polynomial lies in `Σ_{n, 2d}` (is a finite sum of squares of homogeneous forms of degree `d`). -/
def IsSOSOfDegree {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → MvPolynomial (Fin n) ℝ),
    (∀ i : Fin k, (h i).IsHomogeneous d) ∧ p = ∑ i : Fin k, (h i) ^ 2

/-- **SE989 (`arXiv:1511.03473v4`, Abstract & Section 1 — Pasechnik's `q = a` Conjecture)**:
    For every globally nonnegative quaternary quartic form `f = a u² + 2 b u + c ≥ 0` with
    ternary forms `a, b, c` of homogeneous degrees `2, 3, 4`, the degree-6 product `a f` is
    a sum of squares of homogeneous quaternary cubics (`a f ∈ Σ_{4,6}`). -/
def QuaternaryQuarticSingleMultiplierConjecture : Prop :=
  ∀ a b c : MvPolynomial (Fin 3) ℝ,
    a.IsHomogeneous 2 →
    b.IsHomogeneous 3 →
    c.IsHomogeneous 4 →
    IsNonnegForm (quarticFromABC a b c) →
    IsSOSOfDegree 3 (embed34 a * quarticFromABC a b c)

/-- Sanity check: for `a = x₀²`, `b = 0`, `c = x₁⁴`, the quaternary quartic
    `f = x₀² u² + x₁⁴` is globally nonnegative and `a f = (x₀² u)² + (x₀ x₁²)² ∈ Σ_{4,6}`. -/
theorem se989_sanity_witness :
    let a : MvPolynomial (Fin 3) ℝ := (MvPolynomial.X 0) ^ 2
    let b : MvPolynomial (Fin 3) ℝ := 0
    let c : MvPolynomial (Fin 3) ℝ := (MvPolynomial.X 1) ^ 4
    a.IsHomogeneous 2 ∧ b.IsHomogeneous 3 ∧ c.IsHomogeneous 4 ∧
      IsNonnegForm (quarticFromABC a b c) ∧
      IsSOSOfDegree 3 (embed34 a * quarticFromABC a b c) := by
  intro a b c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [a] using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2
  · simp [b, MvPolynomial.isHomogeneous_zero]
  · simpa [c] using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 4
  · intro x
    simp [quarticFromABC, embed34, a, b, c]
    positivity
  · refine ⟨2, ![(MvPolynomial.X 0) ^ 2 * MvPolynomial.X 3,
        MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2], ?_, ?_⟩
    · intro i
      fin_cases i
      · have h0 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2).IsHomogeneous 2 := by
          simpa using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 4)).pow 2
        have h3 : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X ℝ (3 : Fin 4)
        simpa using h0.mul h3
      · have h0 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 :=
          MvPolynomial.isHomogeneous_X ℝ (0 : Fin 4)
        have h1 : ((MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2).IsHomogeneous 2 := by
          simpa using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 4)).pow 2
        simpa using h0.mul h1
    · simp [quarticFromABC, embed34, a, b, c, Fin.sum_univ_two,
        show Fin.castSucc (0 : Fin 3) = 0 from rfl,
        show Fin.castSucc (1 : Fin 3) = 1 from rfl]
      ring

end DriveCurated.Batch232.SE989
