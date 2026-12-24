/-
Boundless Curated CS-F-SCI-0045: do the cyclic systems `xᵢ' = x_{i+1}² + ∏ⱼ xⱼ²` need
exponentially many variables in any quadratization?

Question (Hemery, Fages and Soliman, "On the Complexity of Quadratization for Polynomial
Differential Equations", CMSB 2020, arXiv:2007.08910, Conjecture 1): the quadratization of the
polynomial ODE systems
  `dxᵢ/dt = x_{i+1}² + ∏_{j=1}^n xⱼ²`,  `xᵢ(0) = 1`,  `i = 1, …, n`,  `x_{n+1} = x₁`,
requires a number of variables exponential in `n`. Kramer and Pogudin ("Discovering
Polynomial and Quadratic Structure in Nonlinear Ordinary Differential Equations",
arXiv:2502.10005v1, Section 3.2) restate it as open. The best general upper bound is
`∏ᵢ (dᵢ + 1)` monomials, which for these systems is exponential in `n`.

Quadratization, following the source: a set of new variables containing the output variable
(here some `xᵢ`; the system is cyclically symmetric) such that the time derivative of every
variable in the set is a polynomial of total degree at most `2` in the variables of the set.
Hemery, Fages and Soliman work with monomial variables. Their MAX-SAT search and their NP/NEXP
witnesses are sets of monomials.

What is stated:
* `Goal` (monomial quadratizations, the source's setting): there are `c > 0` and `n₀` such that
  for every `n ≥ n₀`, every monomial quadratization `S` of the `n`-dimensional system has
  `|S| ≥ exp(c n)`.
* `GoalPolynomial`: the same lower bound for quadratizations by arbitrary complex polynomials
  (Definition 3 of arXiv:2502.10005). This version is stronger: it implies `Goal`.

Modelling choices:
* The derivative of a polynomial `f` along the system is the Lie derivative
  `Σᵢ (∂f/∂xᵢ) · pᵢ`, computed in `MvPolynomial`. The right-hand side has positive coefficients
  and the derivative of a monomial is a positive combination of monomials. "Degree at most 2 in
  the set `S` of monomials" is therefore equivalent to: every monomial in the support of the
  derivative is `1`, an element of `S`, or a product of two elements of `S`. The monomial `1` is
  allowed because quadratic polynomials may have constant terms.
* The set must contain some `xᵢ` (the output variable), so the empty set is excluded. The
  constant monomial is not counted as a variable.
* The initial condition `xᵢ(0) = 1` plays no role in the algebraic notion of quadratization.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Boundless.Problems.Curated.QuadratizationExponentialLowerBound

open MvPolynomial

/-- The right-hand side `pᵢ = x_{i+1}² + ∏ⱼ xⱼ²` (indices mod `n`). -/
noncomputable def rhs (R : Type) [CommRing R] (n : ℕ) (i : Fin n) : MvPolynomial (Fin n) R :=
  X (finRotate n i) ^ 2 + ∏ j : Fin n, X j ^ 2

/-- The derivative of `f` along the system: `Σᵢ (∂f/∂xᵢ) · pᵢ`. -/
noncomputable def lieDeriv {R : Type} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  ∑ i : Fin n, pderiv i f * rhs R n i

/-- `S` (a set of exponent vectors) is a monomial quadratization of the `n`-dimensional system. -/
def IsMonomialQuadratization (n : ℕ) (S : Finset (Fin n →₀ ℕ)) : Prop :=
  0 ∉ S ∧ (∃ i : Fin n, Finsupp.single i 1 ∈ S) ∧
    ∀ m ∈ S, ∀ e ∈ (lieDeriv (monomial m (1 : ℚ))).support,
      e = 0 ∨ e ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, e = a + b

/-- `w₁, …, w_ℓ` is a polynomial quadratization of the `n`-dimensional system. -/
def IsPolynomialQuadratization (n ℓ : ℕ) (w : Fin ℓ → MvPolynomial (Fin n) ℂ) : Prop :=
  (∃ i : Fin n, ∃ j : Fin ℓ, w j = X i) ∧
    ∀ j : Fin ℓ, ∃ q : MvPolynomial (Fin ℓ) ℂ, q.totalDegree ≤ 2 ∧ aeval w q = lieDeriv (w j)

/-- Hemery–Fages–Soliman Conjecture 1 for monomial quadratizations: the number of variables
grows exponentially in `n`. -/
def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Finset (Fin n →₀ ℕ),
    IsMonomialQuadratization n S → Real.exp (c * n) ≤ S.card

/-- The stronger version for quadratizations by arbitrary polynomials. -/
def GoalPolynomial : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ℓ : ℕ) (w : Fin ℓ → MvPolynomial (Fin n) ℂ),
    IsPolynomialQuadratization n ℓ w → Real.exp (c * n) ≤ ℓ

end Boundless.Problems.Curated.QuadratizationExponentialLowerBound
