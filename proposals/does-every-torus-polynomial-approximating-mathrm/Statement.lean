/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146db-TC844): Conjecture 5 of
Bhrushundi, Hosseini, Lovett and Rao: does every torus polynomial approximating `MAJORITY_n / 2`
with error `1/(20n)` have degree `Ω(√(n / log n))`?

Source: A. Bhrushundi, K. Hosseini, S. Lovett and S. Rao, Torus polynomials: an algebraic approach
to ACC lower bounds (arXiv:1804.08176, ITCS 2019), Conjecture 5; restated as open by S. Osaki and
R. Mori, Low-Degree Torus Approximations of the AND Function and ACC⁰ Circuits (arXiv:2611.32163,
November 2026): "Conjecture 5 of [6] states that every torus polynomial approximating
MAJORITY_n/2 with error 1/(20n) has degree Ω(√(n/log n)). This bound is proved for symmetric
torus polynomials in [6, Corollary 23]." By BHLR, the conjecture implies MAJORITY ∉ ACC⁰. (Not to
be confused with Conjecture 5 of Krishan and Sarma, about AND, which arXiv:2611.32163 refutes.)

What `Goal` states: there are a real `c > 0` and `N₀` such that for every `n ≥ N₀`, every real
multilinear polynomial `P(x) = Σ_{S ⊆ [n]} α_S Π_{i ∈ S} x_i` of degree at most `d` with
`‖P(x) − MAJ_n(x)/2‖_𝕋 ≤ 1/(20n)` for all `x ∈ {0,1}^n` (distance to the nearest integer) satisfies
`d ≥ c √(n / log n)`.

Modelling choices:
* A torus polynomial is given by its real coefficients `α_S` (Definition 6 of arXiv:2611.32163);
  on `{0,1}^n` every real polynomial agrees with a multilinear one of no larger degree.
* `MAJ_n(x) = 1` iff at least half of the bits are `1` (`2|x| ≥ n`).
* Natural logarithm; the base only changes the constant `c`.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset

namespace Boundless.Problems.Curated.TorusPolynomialMajorityDegree

/-- Majority: true iff at least half of the `n` bits are true. -/
def majority {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (n ≤ 2 * (Finset.univ.filter fun i => x i = true).card)

/-- Value of the multilinear polynomial with coefficients `α` at a Boolean point. -/
noncomputable def evalPoly {n : ℕ} (α : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), if ∀ i ∈ S, x i = true then α S else 0

/-- All monomials of size larger than `d` have coefficient zero. -/
def DegreeLE {n : ℕ} (α : Finset (Fin n) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → α S = 0

/-- `P` approximates `f/2` modulo one with error `ε` on every Boolean input. -/
def TorusApprox {n : ℕ} (α : Finset (Fin n) → ℝ) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x : Fin n → Bool, ∃ z : ℤ, |evalPoly α x - (if f x then (1 : ℝ) / 2 else 0) - z| ≤ ε

/-- BHLR Conjecture 5: torus approximations of `MAJ_n/2` with error `1/(20n)` have degree
`Ω(√(n / log n))`. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ (d : ℕ) (α : Finset (Fin n) → ℝ), DegreeLE α d →
      TorusApprox α majority (1 / (20 * (n : ℝ))) →
      c * Real.sqrt ((n : ℝ) / Real.log n) ≤ d

end Boundless.Problems.Curated.TorusPolynomialMajorityDegree
