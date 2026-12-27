import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic

/-!
# Dockery–Hutson–Mischaikow–Pernarowski evolution-of-dispersal conjecture (Conjecture A)

Source: Dockery, Hutson, Mischaikow, Pernarowski, "The evolution of slow dispersal rates: a
reaction diffusion model", J. Math. Biol. 37 (1998) 61–83; reaffirmed open for the multispecies
(`N ≥ 3`) case in M. He, P. Zhou, "On a class of competition-diffusion-advection systems:
multiple species", arXiv:2611.40396v1 (30 Nov 2026), which states "the conjecture remains open".

Model. For `N` competing species on a bounded habitat `(0, L)` with a spatially heterogeneous
non-constant resource `m(x)`, identical Lotka–Volterra competition and *strictly ordered* dispersal
rates `0 < d₀ < d₁ < ⋯ < d_{N-1}`, the classical solution `uᵢ(t,x)` solves the
competition-diffusion system with homogeneous Neumann boundary conditions

  `∂ₜuᵢ = dᵢ ∂ₓₓuᵢ + uᵢ (m(x) − Σⱼ uⱼ)`,  `∂ₓuᵢ(t,0) = ∂ₓuᵢ(t,L) = 0`.

Conjecture A ("slowest diffuser wins"): the slowest disperser (`i = 0`) competitively excludes every
faster disperser, i.e. every species `i ≥ 1` goes extinct (`uᵢ(t,·) → 0` as `t → ∞`).

`Goal` states Conjecture A for `N ≥ 3` (the open multispecies regime; for `N = 2` it is known by
monotone-dynamical-systems theory, which fails for `N ≥ 3`).

Modelling choices.
* **Genuine C² spatial regularity.** The second spatial derivative is *not* taken with a bare
  `deriv (deriv …)` (which returns junk `0` on spatially non-differentiable fields and would degenerate
  the diffusion `dᵢ ∂ₓₓuᵢ` to `0`, making the conjecture false on pathological "solutions"). Instead a
  classical solution carries explicit first- and second-spatial-derivative functions `ux`, `uxx` tied
  down by `HasDerivAt` (`uxx` is the derivative of `ux`, `ux` the derivative of `u`), and an explicit
  time-derivative `ut` tied down by `HasDerivAt`. Diffusion is therefore a real second derivative.
* The Neumann condition fixes the genuine spatial derivative to `0` at both endpoints.
* Extinction of a faster disperser is the uniform statement: for every `ε > 0` there is a time `T₀`
  after which `uᵢ(t,x) ≤ ε` for all `x ∈ (0,L)`.
-/

open scoped BigOperators

namespace Boundless.Problems.Curated.DockeryMultispeciesDispersal

/-- A spatially heterogeneous, non-constant resource `m` on the bounded habitat `(0, L)`:
`L > 0`, `m` takes two different interior values, and `m` is somewhere positive. -/
def IsNonConstantResource (L : ℝ) (m : ℝ → ℝ) : Prop :=
  0 < L ∧
  ContinuousOn m (Set.Icc 0 L) ∧
  (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < L ∧ 0 < x₂ ∧ x₂ < L ∧ m x₁ ≠ m x₂) ∧
  (∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < L ∧ 0 < m x₀)

/-- A classical (C¹-in-time, C²-in-space) state of the `N`-species competition-diffusion system:
the densities `u i t x` together with explicit genuine time derivative `ut`, first spatial
derivative `ux` and second spatial derivative `uxx`. -/
structure CompDiffState (N : ℕ) where
  u   : Fin N → ℝ → ℝ → ℝ
  ut  : Fin N → ℝ → ℝ → ℝ
  ux  : Fin N → ℝ → ℝ → ℝ
  uxx : Fin N → ℝ → ℝ → ℝ

/-- `S` is a classical solution of the Lotka–Volterra competition-diffusion system on
`[0,∞) × (0,L)` with strictly ordered dispersal rates `d` and homogeneous Neumann boundary
conditions. The derivative fields are forced to be the genuine derivatives by `HasDerivAt`, so the
diffusion term `dᵢ · uxx` is a real second spatial derivative. -/
def IsCompDiffSolution {N : ℕ} (L : ℝ) (m : ℝ → ℝ) (d : Fin N → ℝ)
    (S : CompDiffState N) : Prop :=
  (∀ i : Fin N, 0 < d i) ∧
  (∀ i j : Fin N, i < j → d i < d j) ∧
  (∀ (i : Fin N) (t x : ℝ), 0 ≤ t → 0 < x → x < L →
      0 ≤ S.u i t x ∧
      HasDerivAt (fun τ => S.u i τ x) (S.ut i t x) t ∧
      HasDerivAt (fun y => S.u i t y) (S.ux i t x) x ∧
      HasDerivAt (fun y => S.ux i t y) (S.uxx i t x) x ∧
      S.ut i t x = d i * S.uxx i t x + S.u i t x * (m x - ∑ j : Fin N, S.u j t x)) ∧
  (∀ i : Fin N,
      ContinuousOn (fun p : ℝ × ℝ => S.ut i p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 L) ∧
      ContinuousOn (fun p : ℝ × ℝ => S.uxx i p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 L)) ∧
  (∀ (i : Fin N) (t : ℝ), 0 ≤ t →
      HasDerivAt (fun y => S.u i t y) 0 0 ∧ HasDerivAt (fun y => S.u i t y) 0 L)

/-- **Dockery–HMP Conjecture A (open for `N ≥ 3`).** For every classical solution of the
`N`-species competition-diffusion system with a non-constant resource, strictly ordered dispersal
rates `0 < d₀ < ⋯ < d_{N-1}` and strictly positive initial data, every faster disperser `i ≥ 1`
goes extinct: for each `ε > 0` there is a time `T₀` after which `uᵢ(t,x) ≤ ε` uniformly in `x`. -/
def Goal : Prop :=
  ∀ (N : ℕ), 3 ≤ N →
  ∀ (L : ℝ) (m : ℝ → ℝ) (d : Fin N → ℝ) (S : CompDiffState N),
    IsNonConstantResource L m →
    IsCompDiffSolution L m d S →
    (∀ (i : Fin N) (x : ℝ), 0 < x → x < L → 0 < S.u i 0 x) →
    ∀ (i : Fin N), 1 ≤ i.val →
      ∀ ε : ℝ, 0 < ε →
        ∃ T₀ : ℝ, 0 ≤ T₀ ∧
          ∀ (t x : ℝ), T₀ ≤ t → 0 < x → x < L → S.u i t x ≤ ε

end Boundless.Problems.Curated.DockeryMultispeciesDispersal
