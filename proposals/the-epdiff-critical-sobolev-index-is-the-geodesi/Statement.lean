/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1462): the critical
Sobolev-index conjecture for the EPDiff (Euler-Arnold geodesic) equation on the diffeomorphism
group.

Source: Martin Bauer, Stephen C. Preston and Justin Valletta, "Breakdown of smooth solutions to
the Euler-Arnold equation" (arXiv:2503.19780, March 2025), Conjecture 1. For the inertia operator
`A = (σ - Δ)^k` (an integer-order inhomogeneous Sobolev metric `H^k` on the diffeomorphism group of
`ℝ^n`), the EPDiff geodesic flow has global classical solutions for all smooth compactly supported
initial velocity fields if and only if `k ≥ n/2 + 1`, i.e. `2k ≥ n + 2`. The authors prove
finite-time breakdown for the homogeneous operators `(-Δ)^k` with radial data; the paper states that
the particular subcritical case `A = (σ-Δ)^k` with `k < n/2 + 1` "remains open in most cases". There
is no 2025-2026 resolution.

What `Goal` states: for every dimension `n ≥ 1`, order `k`, and `σ ≥ 0`, global classical
solvability of EPDiff for all smooth compactly supported initial data holds if and only if
`n + 2 ≤ 2k`. This is the full iff of Conjecture 1, specialised to the integer-order subcase that
the open quote singles out.

Modelling choices and caveats:
* "Smooth" is modelled by `Differentiable ℝ` (i.e. `C^1`), the Mathlib differentiability class used
  throughout; the conjecture is about classical (continuously differentiable) solutions, so this is
  the faithful constructive reading at this regularity.
* The inertia operator is the integer-order iterate `A = (σ + (-Δ))^k`, built from the trace-form
  Laplacian `negLaplacianStep`. This encodes exactly the `A = (σ-Δ)^k` subcase named in the open
  quote; the general fractional/inhomogeneous conjecture is not formalised here.
* `0 ≤ σ` keeps `A` nonnegative/elliptic; `n + 2 ≤ 2 * k` is pure integer arithmetic and avoids any
  floor/division in `n/2 + 1`.
* `IsSmoothCompactInit` requires a nonzero field, excluding the trivial zero solution.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Boundless.Problems.Curated.EPDiffCriticalSobolevIndex

/-- Ambient Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Iterated Laplacian `(-Δ)` applied once to a vector field `v : ℝ^n → ℝ^n`, defined via the trace
of the second Fréchet derivative. -/
noncomputable def negLaplacianStep {n : ℕ} (v : Euc n → Euc n) (x : Euc n) : Euc n :=
  - ∑ i : Fin n,
      fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Iterated integer-order Sobolev inertia operator `A = (σ - Δ)^k` acting on velocity fields. -/
noncomputable def sobolevInertiaOp {n : ℕ} (sigma : ℝ) : ℕ → (Euc n → Euc n) → (Euc n → Euc n)
  | 0, u => u
  | k + 1, u =>
      let w := sobolevInertiaOp sigma k u
      fun x => sigma • w x + negLaplacianStep w x

/-- Divergence of a vector field `u : ℝ^n → ℝ^n` at `x`. -/
noncomputable def vecDiv {n : ℕ} (u : Euc n → Euc n) (x : Euc n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) i

/-- Transpose-Jacobian action `(∇u)^T m` at `x`. -/
noncomputable def gradTransposeMul {n : ℕ} (u m : Euc n → Euc n) (x : Euc n) : Euc n :=
  WithLp.equiv 2 (Fin n → ℝ) |>.symm fun i =>
    ∑ j : Fin n, (fderiv ℝ u x (EuclideanSpace.single i 1)) j * (m x) j

/-- Classical solution to the EPDiff equation with inertia operator `A = (σ - Δ)^k`
on `[0, T) × ℝ^n`: `m_t + (u · ∇) m + (∇u)^T m + (div u) m = 0`, `m = A u`. -/
structure EPDiffClassicalSol (n k : ℕ) (sigma T : ℝ) (u0 : Euc n → Euc n) where
  u : ℝ → Euc n → Euc n
  hT : 0 < T
  init_eq : ∀ x : Euc n, u 0 x = u0 x
  smooth_in_space : ∀ t : ℝ, 0 ≤ t → t < T → Differentiable ℝ (u t)
  epdiff_eq :
    ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : Euc n,
      let m : ℝ → Euc n → Euc n := fun s => sobolevInertiaOp sigma k (u s)
      deriv (fun s => m s x) t +
        fderiv ℝ (m t) x (u t x) +
        gradTransposeMul (u t) (m t) x +
        (vecDiv (u t) x) • m t x = 0

/-- Smooth (`C^1`) compactly supported nonzero initial velocity field on `ℝ^n`. -/
def IsSmoothCompactInit {n : ℕ} (u0 : Euc n → Euc n) : Prop :=
  Differentiable ℝ u0 ∧
  (∃ R : ℝ, 0 < R ∧ ∀ x : Euc n, R < ‖x‖ → u0 x = 0) ∧
  (∃ x : Euc n, u0 x ≠ 0)

/-- The EPDiff critical Sobolev-index conjecture (Bauer-Preston-Valletta, Conjecture 1), integer
order `A = (σ-Δ)^k` subcase. -/
def Goal : Prop :=
  ∀ (n k : ℕ) (sigma : ℝ), 1 ≤ n → 0 ≤ sigma →
    ((∀ u0 : Euc n → Euc n, IsSmoothCompactInit u0 →
        ∀ T : ℝ, 0 < T → Nonempty (EPDiffClassicalSol n k sigma T u0)) ↔
     n + 2 ≤ 2 * k)

end Boundless.Problems.Curated.EPDiffCriticalSobolevIndex
