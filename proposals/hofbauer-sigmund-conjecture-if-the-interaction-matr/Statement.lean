/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170ai-AS1425): the
Hofbauer–Sigmund conjecture that `D`-stability of the interaction matrix makes the interior
equilibrium of a Lotka–Volterra system globally attracting.

Question: consider `ṗᵢ = pᵢ (aᵢ - (B p)ᵢ)` on the open positive orthant `ℝ^N_{>0}` with an interior
equilibrium `p̃ > 0`, `B p̃ = a`. A real matrix `A` is `D`-stable if `D A` has all eigenvalues in
the open left half-plane for every positive diagonal `D`. Hofbauer and Sigmund (Evolutionary Games
and Population Dynamics, 1998, p. 200) conjectured that if `A = -B` is `D`-stable then `p̃`
attracts every solution in `ℝ^N_{>0}`.

Source: W. E. Hong, R. L. Pego, "Exclusion and multiplicity for stable communities in
Lotka-Volterra systems", arXiv:2102.00611v2, Section 2.4: "Hofbauer and Sigmund have conjectured in
[18, p. 200] that p̃ globally attracts all solutions in ℝ^N_+ if A is D-stable. To our knowledge,
this conjecture remains open."

What `Goal` states: for every `N ≥ 2`, `a`, `B` and `p̃ > 0` with `B p̃ = a` and `-B` `D`-stable,
every positive solution `p : [0, ∞) → ℝ^N_{>0}` of the system that exists for all `t ≥ 0`
satisfies `p(t) → p̃` as `t → ∞`.

Modelling choices:
* Only globally defined solutions are quantified: `Goal` says nothing about solutions that might
  blow up in finite time. (Global existence is part of what "globally attracts" requires; this
  restriction can only make `Goal` weaker.)
* Eigenvalues are complex eigenvalues of `diag(d) (-B)`, given by a nonzero eigenvector in `ℂ^N`.
* Solutions are maps `ℝ → ℝ^N` that are positive and satisfy the ODE (with two-sided derivatives)
  at every `t ≥ 0`; any solution on `[0, ∞)` extends a little to `t < 0` (e.g. linearly), so the
  two-sided derivative at `t = 0` is no restriction.
* `N = 1` is excluded (there `D`-stability is `B₀₀ > 0` and the claim is elementary).
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Order.Basic

namespace Boundless.Problems.Curated.DStableLotkaVolterraGlobalAttraction

open Filter Topology

/-- `μ` is a complex eigenvalue of the complex matrix `M`. -/
def IsEigenvalue {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) : Prop :=
  ∃ v : Fin N → ℂ, (∃ i, v i ≠ 0) ∧ M.mulVec v = fun i => μ * v i

/-- `A` is `D`-stable: for every positive vector `d`, all eigenvalues of `diag(d) A` have negative
real part. -/
def IsDStable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ d : Fin N → ℝ, (∀ i, 0 < d i) →
    ∀ μ : ℂ, IsEigenvalue (Matrix.diagonal (fun i => (d i : ℂ)) * A.map (fun x => (x : ℂ))) μ →
      μ.re < 0

/-- `p` is a positive solution of `ṗᵢ = pᵢ (aᵢ - (B p)ᵢ)` on `[0, ∞)`. -/
def IsPositiveSolution {N : ℕ} (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
    (p : ℝ → Fin N → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ i, 0 < p t i) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ i,
    HasDerivAt (fun s => p s i) (p t i * (a i - ∑ j, B i j * p t j)) t)

/-- Hofbauer–Sigmund: `D`-stability of `-B` implies global attraction of the interior equilibrium
(for globally defined positive solutions). -/
def Goal : Prop :=
  ∀ N : ℕ, 2 ≤ N →
  ∀ (a : Fin N → ℝ) (B : Matrix (Fin N) (Fin N) ℝ) (pEq : Fin N → ℝ),
    (∀ i, 0 < pEq i) → (∀ i, ∑ j, B i j * pEq j = a i) → IsDStable (-B) →
    ∀ p : ℝ → Fin N → ℝ, IsPositiveSolution a B p →
      ∀ i, Tendsto (fun t => p t i) atTop (𝓝 (pEq i))

end Boundless.Problems.Curated.DStableLotkaVolterraGlobalAttraction
