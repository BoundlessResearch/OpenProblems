/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146fm-FM489): rationality of the
graded (q-)Ehrhart series of a lattice polytope.

Source: V. Reiner and B. Rhoades, "Harmonics and graded Ehrhart theory" (arXiv:2407.06511v3),
Conjecture 1.1 (abstract: "We conjecture that this q-Ehrhart series is a rational function"). For a
lattice polytope `P ⊆ ℝⁿ` and `m ≥ 0` put `Z = ℤⁿ ∩ mP` and `i_P(m; q) = Hilb(R(Z), q)`, where
`R(Z) = S / gr I(Z)` is the orbit-harmonics ring of the finite point set `Z`; `E_P(t, q) = Σ_m i_P(m; q) t^m`,
and `Ē_P(t, q) = Σ_{m ≥ 1} Hilb(R(ℤⁿ ∩ int(mP)), q) t^m` with `int` the relative interior.

What `Goal` states: for every lattice polytope `P` (convex hull of finitely many integer points) there are
finitely many pairs `(a_i, b_i) ≠ (0, 0)` and polynomials `N, N̄ ∈ ℤ[t, q]` with
`∏ (1 - q^{a_i} t^{b_i}) · E_P = N` and `∏ (1 - q^{a_i} t^{b_i}) · Ē_P = N̄` in `ℤ[[t, q]]`, i.e. both series
are rational over one common denominator of the product form, with integer numerators (the main claim of
Conjecture 1.1 together with its part (i)). Parts (ii) (nonnegativity of numerators for simplices with
`ν = d + 1`) and (iii) (the `q`-reciprocity `q^d Ē(t,q) = (-1)^{d+1} E(t⁻¹, q⁻¹)`) are NOT included, and
neither is the (automatic) requirement `ν ≥ d + 1`.

Modelling choices.
* The Hilbert function of `R(Z)` is computed from the filtration of `ℝ[Z]` by polynomial degree: since
  `R(Z) = S / gr I(Z)` is the associated graded of `S / I(Z) ≅ ℝ^Z` for the degree filtration,
  `dim R(Z)_j = dim V_j - dim V_{j-1}` where `V_j ⊆ (Z → ℝ)` is the span of the restrictions of the
  monomials of degree `≤ j` (`V_{-1} = 0`). This is the same as the definition via top-degree
  components of the vanishing ideal (checked numerically on segments and squares).
* Interior lattice points use `intrinsicInterior` (relative interior), as in the source; `Ē` starts at `m = 1`.
* The denominator needs `(a_i, b_i) ≠ (0, 0)` to be nonzero; nothing else is assumed about the exponents.
* Series live in `MvPowerSeries (Fin 2) ℤ` with variable `0 = t` and `1 = q`.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Boundless.Problems.Curated.QEhrhartRationality

open Module

variable {n : ℕ}

/-- The lattice polytope with vertex set (a finite set of) integer points `S`. -/
def latticePolytope (S : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun z i => (z i : ℝ)) '' (S : Set (Fin n → ℤ)))

/-- The `m`-fold dilate `mP`. -/
def dilate (m : ℕ) (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun x => (m : ℝ) • x) '' P

/-- The integer points of a subset of `ℝⁿ`, as points of `ℝⁿ`. -/
def intPoints (X : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | (∃ z : Fin n → ℤ, x = fun i => (z i : ℝ)) ∧ x ∈ X}

/-- `V_j(Z)`: functions `Z → ℝ` given by polynomials of degree `≤ j`. -/
def polyFns (Z : Set (Fin n → ℝ)) (j : ℕ) : Submodule ℝ (Z → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin n → ℕ, ∑ i, α i ≤ j ∧ f = fun p => ∏ i, (p.1 i) ^ (α i)}

/-- `dim_ℝ R(Z)_j`, the degree-`j` Hilbert function of the orbit-harmonics ring of `Z`. -/
noncomputable def hilbCoeff (Z : Set (Fin n → ℝ)) : ℕ → ℕ
  | 0 => finrank ℝ (polyFns Z 0)
  | j + 1 => finrank ℝ (polyFns Z (j + 1)) - finrank ℝ (polyFns Z j)

/-- Coefficient of `t^m q^j` in the q-Ehrhart series `E_P`. -/
noncomputable def ehrCoeff (P : Set (Fin n → ℝ)) (m j : ℕ) : ℕ :=
  hilbCoeff (intPoints (dilate m P)) j

/-- Coefficient of `t^m q^j` in `Ē_P` (zero for `m = 0`). -/
noncomputable def ehrIntCoeff (P : Set (Fin n → ℝ)) (m j : ℕ) : ℕ :=
  if m = 0 then 0 else hilbCoeff (intPoints (intrinsicInterior ℝ (dilate m P))) j

/-- The bivariate series `Σ c(m, j) t^m q^j`, variable `0` is `t`, variable `1` is `q`. -/
noncomputable def series (c : ℕ → ℕ → ℕ) : MvPowerSeries (Fin 2) ℤ :=
  fun e => (c (e 0) (e 1) : ℤ)

/-- The denominator `∏ (1 - q^{a_i} t^{b_i})`. -/
noncomputable def denom {ν : ℕ} (a b : Fin ν → ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i, (1 - MvPolynomial.X 0 ^ (b i) * MvPolynomial.X 1 ^ (a i))

/-- Rationality part of Reiner–Rhoades Conjecture 1.1 (with its part (i)). -/
def Goal : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n → ℤ)),
    ∃ (ν : ℕ) (a b : Fin ν → ℕ) (N Nbar : MvPolynomial (Fin 2) ℤ),
      (∀ i, 0 < a i + b i) ∧
      (denom a b : MvPowerSeries (Fin 2) ℤ) * series (ehrCoeff (latticePolytope S)) = (N : MvPowerSeries (Fin 2) ℤ) ∧
      (denom a b : MvPowerSeries (Fin 2) ℤ) * series (ehrIntCoeff (latticePolytope S)) = (Nbar : MvPowerSeries (Fin 2) ℤ)

end Boundless.Problems.Curated.QEhrhartRationality
