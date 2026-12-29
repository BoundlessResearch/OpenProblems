/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1462): the critical
Sobolev-index conjecture for the EPDiff (Euler-Arnold geodesic) equation on the diffeomorphism
group.

Source: Martin Bauer, Stephen C. Preston and Justin Valletta, "Breakdown of smooth solutions to
the subcritical EPDiff equation" (arXiv:2503.19780, March 2025), Conjecture 1. For the inertia
operator `A = (σ - Δ)^k` (an integer-order inhomogeneous Sobolev metric `H^k` on the diffeomorphism
group of `ℝ^n`), the EPDiff geodesic flow has global smooth solutions for all smooth compactly
supported initial velocity fields if and only if `k ≥ n/2 + 1`, i.e. `2k ≥ n + 2`. The authors
prove finite-time breakdown for the homogeneous operators `(-Δ)^k` with radial data; the paper
states that the particular subcritical case `A = (σ-Δ)^k` with `k < n/2 + 1` "remains open in most
cases". There is no 2025-2026 resolution.

What `Goal` states: for every dimension `n ≥ 1`, order `k`, and `σ ≥ 0`, global smooth solvability
of EPDiff for all smooth (`C^∞`) compactly supported initial data holds if and only if
`n + 2 ≤ 2k`. This is the full iff of Conjecture 1, specialised to the integer-order subcase that
the open quote singles out.

Modelling choices and caveats:
* Initial data `u0` are `C^∞` (`ContDiff ℝ (⊤ : ℕ∞) u0`), compactly supported, and nonzero.
* Solutions `u : ℝ → ℝ^n → ℝ^n` on `[0, T) × ℝ^n` are required to be jointly continuous on
  `[0, T) × ℝ^n`, jointly `C^∞` (`ContDiffOn ℝ (⊤ : ℕ∞)`) on `(0, T) × ℝ^n`, and `C^∞` in space at
  every `t ∈ [0, T)`, with `m(s, x) = (A u(s))(x)` continuous in `s ∈ [0, T)` and satisfying the
  EPDiff PDE via explicit `HasDerivAt` in `t ∈ (0, T)`. This eliminates both the jump-to-zero
  truncation loophole and any junk `0` values from iterated `fderiv` on non-smooth fields.
* The inertia operator is the integer-order iterate `A = (σ + (-Δ))^k`, built from the trace-form
  Laplacian `negLaplacianStep`. This encodes exactly the `A = (σ-Δ)^k` subcase named in the open
  quote; the general fractional/inhomogeneous conjecture is not formalised here.
* `0 < σ` keeps `A = (σ - Δ)^k` strictly coercive/inhomogeneous and `u_decay` enforces `u(t, x) → 0` as `‖x‖ → ∞`, ruling out affine-dilation solutions in the homogeneous `σ = 0` case; `n + 2 ≤ 2 * k` is pure integer arithmetic and avoids any
  floor/division in `n/2 + 1`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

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

/-- Smooth classical solution to the EPDiff equation with inertia operator `A = (σ - Δ)^k`
on `[0, T) × ℝ^n`: `m_t + (u · ∇) m + (∇u)^T m + (div u) m = 0`, `m = A u`, with full space-time
`C^∞` regularity on `(0, T) × ℝ^n`, continuity up to `t = 0`, and explicit `HasDerivAt` in time. -/
structure EPDiffClassicalSol (n k : ℕ) (sigma T : ℝ) (u0 : Euc n → Euc n) where
  u : ℝ → Euc n → Euc n
  hT : 0 < T
  init_eq : ∀ x : Euc n, u 0 x = u0 x
  u_cont : ContinuousOn (fun p : ℝ × Euc n => u p.1 p.2) {p : ℝ × Euc n | 0 ≤ p.1 ∧ p.1 < T}
  u_smooth_open : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Euc n => u p.1 p.2)
    {p : ℝ × Euc n | 0 < p.1 ∧ p.1 < T}
  smooth_in_space : ∀ t : ℝ, 0 ≤ t → t < T → ContDiff ℝ (⊤ : ℕ∞) (u t)
  u_decay : ∀ t : ℝ, 0 ≤ t → t < T → Filter.Tendsto (u t) (Filter.cocompact (Euc n)) (nhds 0)
  m_cont : ∀ x : Euc n, ContinuousOn (fun s => sobolevInertiaOp sigma k (u s) x)
    {s : ℝ | 0 ≤ s ∧ s < T}
  epdiff_eq :
    ∀ t : ℝ, 0 < t → t < T → ∀ x : Euc n,
      let m : ℝ → Euc n → Euc n := fun s => sobolevInertiaOp sigma k (u s)
      HasDerivAt (fun s => m s x)
        (-(fderiv ℝ (m t) x (u t x) +
           gradTransposeMul (u t) (m t) x +
           (vecDiv (u t) x) • m t x)) t

/-- Smooth (`C^∞`) compactly supported nonzero initial velocity field on `ℝ^n`. -/
def IsSmoothCompactInit {n : ℕ} (u0 : Euc n → Euc n) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u0 ∧
  (∃ R : ℝ, 0 < R ∧ ∀ x : Euc n, R < ‖x‖ → u0 x = 0) ∧
  (∃ x : Euc n, u0 x ≠ 0)

/-- The EPDiff critical Sobolev-index conjecture (Bauer-Preston-Valletta, Conjecture 1), integer
order `A = (σ-Δ)^k` subcase. -/
def Goal : Prop :=
  ∀ (n k : ℕ) (sigma : ℝ), 1 ≤ n → 0 < sigma →
    ((∀ u0 : Euc n → Euc n, IsSmoothCompactInit u0 →
        ∀ T : ℝ, 0 < T → Nonempty (EPDiffClassicalSol n k sigma T u0)) ↔
     n + 2 ≤ 2 * k)

end Boundless.Problems.Curated.EPDiffCriticalSobolevIndex
