import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ContinuousOn

/-!
# AS1576: Energy Dissipation Inequality for Nonlinear-Field Aggregation-Diffusion PDEs under Assumption (A1)

## Primary Source
Francesco Bozzola and Edoardo Mainini,
*Global existence for aggregation diffusion models with nonlinear field interactions*,
arXiv:2612.07451v1 (December 4, 2026), Sections 1, 1.2, and 1.4 (Equations 1.1–1.3, 1.10–1.11, Theorem 1.1).
URL: https://arxiv.org/html/2612.07451v1

## Verbatim Open Problem Quote
"We also leave the validity of the energy dissipation inequality (1.3) under assumption (A1) as an open problem."

## Mathematical Context & Open-Gap Analysis
In space dimension $N \ge 2$, the porous-medium aggregation-diffusion PDE with nonlinear $(s,p)$
Riesz potential is
$$\partial_t \rho = \Delta \rho^m - \chi \, \mathrm{div}\bigl(\rho \, \nabla \mathcal{K}_{s,p}(\rho)\bigr), \qquad \rho(0,\cdot) = \rho^0,$$
where $\mathcal{K}_{s,p}(\rho) = K_{s/2} \ast \bigl((K_{s/2} \ast \rho)^{1/(p-1)}\bigr)$ for
$K_{s/2}(x) = c_{N,s/2} |x|^{s - N}$ ($0 < sp < N$, $1 < p < \infty$, $m \ge 2$, $\chi > 0$).
This PDE is formally the $2$-Wasserstein gradient flow of the free energy
$$\mathcal{F}_{s,p}(\rho) = \frac{1}{m-1}\int_{\mathbb{R}^N} \rho^m \, dx - \frac{\chi(p-1)}{p}\int_{\mathbb{R}^N} \rho \, \mathcal{K}_{s,p}(\rho)\, dx.$$
Bozzola and Mainini (2026, Theorem 1.1) construct global-in-time weak solutions via the
Jordan–Kinderlehrer–Otto (JKO) variational minimizing-movement scheme under any of three
parameter regimes `(A1)`, `(A2)`, `(A3)`. Under `(A2)` ($1/2 \le s \le 1$, $1 < p < 2$) and
`(A3)` ($1/2 \le s < 1$, $2 \le p \le p_1(s,N)$), the JKO limit satisfies the natural Energy
Dissipation Inequality (EDI) (1.3):
$$\mathcal{F}_{s,p}(\rho(T)) + \int_0^T \int_{\mathbb{R}^N} \left|\frac{m}{m-1}\nabla \rho(t)^{m-1} - \chi \nabla \mathcal{K}_{s,p}(\rho(t))\right|^2 \rho(t)\, dx\, dt \le \mathcal{F}_{s,p}(\rho^0) \quad (\forall T \ge 0).$$
Under `(A1)`—which uniquely allows low-order nonlocal interactions $0 < s < 1/2$ with $p \ge 2$
and $2 \le m < (2-s)/(1-s)$—the authors establish global weak existence (Theorem 1.1 (i)–(vii))
but leave the validity of the EDI (1.3) open.

## Formalization & Soundness Audit (Strengthened from Batch 211)
- Space $\mathbb{R}^N$ is `EuclideanSpace ℝ (Fin N)` with Lebesgue measure `volume`.
- `HasWellDefinedFreeEnergy` enforces almost-everywhere integrability of both Riesz convolution
  integrands (`rieszPotential` and `nonlinearRieszPotential`) and integrability of the interaction
  energy $\rho \, \mathcal{K}_{s,p}(\rho)$ for all $t \ge 0$ (preventing Bochner-integral junk values).
- `IsGlobalWeakSolution` enforces:
  1. Initial condition $\rho(0) = \rho_0$, $\rho(t) \in \mathcal{Y}_{M,2}$ (`InYM2`) and
     `HasWellDefinedFreeEnergy N s p (ρ t)` for all $t \ge 0$.
  2. Narrow continuity on $[0, +\infty)$ against every smooth compactly supported test function
     $\varphi \in C_c^\infty(\mathbb{R}^N)$ (`ContDiff ℝ (⊤ : ℕ∞)`).
  3. Distributional spatial gradients $G_1 = \nabla(\rho^{m-1})$ and $G_2 = \nabla\mathcal{K}_{s,p}(\rho)$
     in $L^2((0,T); L^2(\mathbb{R}^N))$ for all $T > 0$, verified via integration by parts against
     space-time test functions $\eta(t)\varphi(x)$ (avoiding pointwise `fderiv` junk values).
  4. The continuity equation (Theorem 1.1 (vi)) with `weakVelocityField m χ G₁ G₂`.
- `SatisfiesEDI` requires $L^2_\rho((0,T) \times \mathbb{R}^N)$ integrability of
  `weakVelocityField` for all $T > 0$ alongside the energy dissipation inequality (1.3) for all $T \ge 0$.
- Degenerate cases are guarded: $N \ge 2$, $0 < s < 1$, $0 < sp < N$, $2 \le m < (2-s)/(1-s)$,
  $2 \le p < p_0(m,s,N)$, $\chi > 0$, $M > 0$, and $T \ge 0$.
- Four proved sanity theorems (`assumptionA1_nonempty`, `rieszKernel_zero`, `freeEnergy_zero`,
  `dissipation_integrand_nonneg`) confirm non-vacuousness and basic invariants.
-/

namespace AI4S_AS1576

open MeasureTheory

/-- Ambient Euclidean space $\mathbb{R}^N$. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Normalization constant $c_{N, s} = \pi^{-N/2} 2^{-2s} \Gamma(N/2 - s) / \Gamma(s)$ (Eq. 1.10). -/
noncomputable def rieszConst (N : ℕ) (s : ℝ) : ℝ :=
  Real.pi ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(2 * s)) *
    (Real.Gamma ((N : ℝ) / 2 - s) / Real.Gamma s)

/-- Riesz kernel $K_{s/2}(x) = c_{N, s/2} |x|^{s - N}$ for $x \ne 0$ (and $0$ at $x = 0$). -/
noncomputable def rieszKernel (N : ℕ) (s : ℝ) (x : Space N) : ℝ :=
  if x = 0 then 0 else rieszConst N (s / 2) * ‖x‖ ^ (s - (N : ℝ))

/-- Linear Riesz potential $(K_{s/2} \ast \rho)(x) = \int_{\mathbb{R}^N} K_{s/2}(x - y) \rho(y)\, dy$. -/
noncomputable def rieszPotential (N : ℕ) (s : ℝ) (ρ : Space N → ℝ) (x : Space N) : ℝ :=
  ∫ y : Space N, rieszKernel N s (x - y) * ρ y

/-- Nonlinear $(s, p)$ Riesz potential
$\mathcal{K}_{s,p}(\rho) = K_{s/2} \ast ((K_{s/2} \ast \rho)^{1/(p-1)})$ (Eq. 1.11). -/
noncomputable def nonlinearRieszPotential (N : ℕ) (s p : ℝ)
    (ρ : Space N → ℝ) (x : Space N) : ℝ :=
  rieszPotential N s (fun y => (rieszPotential N s ρ y) ^ ((1 : ℝ) / (p - 1))) x

/-- Free energy functional $\mathcal{F}_{s,p}(\rho)$ (Eq. 1.2). -/
noncomputable def freeEnergy (N : ℕ) (m s p χ : ℝ) (ρ : Space N → ℝ) : ℝ :=
  (1 / (m - 1)) * (∫ x : Space N, (ρ x) ^ m) -
    (χ * (p - 1) / p) * (∫ x : Space N, ρ x * nonlinearRieszPotential N s p ρ x)

/-- Well-definedness of the linear Riesz potential, nonlinear $(s,p)$ Riesz potential, and
interaction energy $\int_{\mathbb{R}^N} \rho \, \mathcal{K}_{s,p}(\rho)\, dx$ so Bochner integrals
in `freeEnergy` take no junk values. -/
def HasWellDefinedFreeEnergy (N : ℕ) (s p : ℝ) (ρ : Space N → ℝ) : Prop :=
  (∀ᵐ x : Space N, Integrable (fun y : Space N => rieszKernel N s (x - y) * ρ y)) ∧
  (∀ᵐ x : Space N,
    Integrable (fun y : Space N =>
      rieszKernel N s (x - y) * (rieszPotential N s ρ y) ^ ((1 : ℝ) / (p - 1)))) ∧
  Integrable (fun x : Space N => ρ x * nonlinearRieszPotential N s p ρ x)

/-- Centered nonnegative mass densities $\mathcal{Y}_{M, 2}$ with total mass $M$ and finite
second moment (Section 1.4). -/
def InYM2 (N : ℕ) (m M : ℝ) (ρ : Space N → ℝ) : Prop :=
  (∀ x : Space N, 0 ≤ ρ x) ∧
  Integrable ρ ∧
  Integrable (fun x : Space N => (ρ x) ^ m) ∧
  (∫ x : Space N, ρ x) = M ∧
  (∀ i : Fin N, (∫ x : Space N, x i * ρ x) = 0) ∧
  Integrable (fun x : Space N => ‖x‖ ^ 2 * ρ x)

/-- Constructive Euclidean gradient $\nabla \varphi(x) \in \mathbb{R}^N$ of a smooth test function
via directional Fréchet derivatives along standard basis vectors. -/
noncomputable def spatialGrad {N : ℕ} (f : Space N → ℝ) (x : Space N) : Space N :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm
    (fun i : Fin N => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)))

/-- Gradient-flow velocity field $v(t,x) = \frac{m}{m-1} G_1(t,x) - \chi G_2(t,x)$ built from
distributional spatial gradients $G_1 = \nabla(\rho^{m-1})$ and $G_2 = \nabla\mathcal{K}_{s,p}(\rho)$
(Theorem 1.1 (vi)). -/
noncomputable def weakVelocityField {N : ℕ} (m χ : ℝ)
    (G₁ G₂ : ℝ → Space N → Space N) (t : ℝ) (x : Space N) : Space N :=
  (m / (m - 1)) • G₁ t x - χ • G₂ t x

/-- Global-in-time weak solution to the aggregation-diffusion PDE (1.1) with initial datum
`ρ₀ ∈ Y_{M,2}` (Bozzola–Mainini 2026, Theorem 1.1 (i)–(vii)), encoding narrow continuity on
$[0, +\infty)$, well-defined free energy at all times $t \ge 0$, and $L^2_{\mathrm{loc}}$
distributional gradients $G_1 = \nabla(\rho^{m-1})$ and $G_2 = \nabla\mathcal{K}_{s,p}(\rho)$. -/
def IsGlobalWeakSolution {N : ℕ} (m s p χ M : ℝ)
    (ρ₀ : Space N → ℝ) (ρ : ℝ → Space N → ℝ)
    (G₁ G₂ : ℝ → Space N → Space N) : Prop :=
  ρ 0 = ρ₀ ∧
  (∀ t : ℝ, 0 ≤ t → InYM2 N m M (ρ t) ∧ HasWellDefinedFreeEnergy N s p (ρ t)) ∧
  (∀ φ : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ContinuousOn (fun t : ℝ => ∫ x : Space N, φ x * ρ t x) (Set.Ici (0 : ℝ))) ∧
  (∀ T : ℝ, 0 < T →
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Integrable (fun x : Space N => ‖G₁ t x‖ ^ 2)) ∧
    IntegrableOn (fun t : ℝ => ∫ x : Space N, ‖G₁ t x‖ ^ 2) (Set.Ioo (0 : ℝ) T) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Integrable (fun x : Space N => ‖G₂ t x‖ ^ 2)) ∧
    IntegrableOn (fun t : ℝ => ∫ x : Space N, ‖G₂ t x‖ ^ 2) (Set.Ioo (0 : ℝ) T)) ∧
  (∀ (φ : Space N → ℝ) (η : ℝ → ℝ) (i : Fin N),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → (∀ t : ℝ, t ≤ 0 → η t = 0) →
    (∫ t in Set.Ioi (0 : ℝ), η t * (∫ x : Space N, φ x * G₁ t x i)) =
      -(∫ t in Set.Ioi (0 : ℝ), η t *
        (∫ x : Space N, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * (ρ t x) ^ (m - 1))) ∧
    (∫ t in Set.Ioi (0 : ℝ), η t * (∫ x : Space N, φ x * G₂ t x i)) =
      -(∫ t in Set.Ioi (0 : ℝ), η t *
        (∫ x : Space N, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) *
          nonlinearRieszPotential N s p (ρ t) x))) ∧
  (∀ (φ : Space N → ℝ) (η : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → (∀ t : ℝ, t ≤ 0 → η t = 0) →
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space N, deriv η t * φ x * ρ t x) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : Space N,
        η t * inner ℝ (spatialGrad φ x) (weakVelocityField m χ G₁ G₂ t x) * ρ t x))

/-- Energy Dissipation Inequality (EDI) (1.3) for all $T \ge 0$, including $L^2_\rho$
integrability of the dissipation density on $(0, T) \times \mathbb{R}^N$ for all $T > 0$. -/
def SatisfiesEDI {N : ℕ} (m s p χ : ℝ)
    (ρ₀ : Space N → ℝ) (ρ : ℝ → Space N → ℝ)
    (G₁ G₂ : ℝ → Space N → Space N) : Prop :=
  (∀ T : ℝ, 0 < T →
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Integrable (fun x : Space N => ‖weakVelocityField m χ G₁ G₂ t x‖ ^ 2 * ρ t x)) ∧
    IntegrableOn
      (fun t : ℝ => ∫ x : Space N, ‖weakVelocityField m χ G₁ G₂ t x‖ ^ 2 * ρ t x)
      (Set.Ioo (0 : ℝ) T)) ∧
  (∀ T : ℝ, 0 ≤ T →
    freeEnergy N m s p χ (ρ T) +
      (∫ t in Set.Ioo (0 : ℝ) T, ∫ x : Space N,
        ‖weakVelocityField m χ G₁ G₂ t x‖ ^ 2 * ρ t x) ≤
    freeEnergy N m s p χ ρ₀)

/-- Upper threshold $p_0(m, s, N)$ in Assumption `(A1)` (Section 1.4). -/
noncomputable def p0Threshold (N : ℕ) (m s : ℝ) : ℝ :=
  2 + (2 * s * ((N : ℝ) - s) * (m - 1) - (N : ℝ) * (m - 2 + s)) /
      (2 * (1 - s) * ((N : ℝ) - s) * (m - 1) + (N : ℝ) * (m - 2 + s))

/-- Parameter regime `(A1)` of Bozzola–Mainini (2026, Section 1.4). -/
def AssumptionA1 (N : ℕ) (m s p : ℝ) : Prop :=
  2 ≤ N ∧ 0 < s ∧ s < 1 ∧ 0 < s * p ∧ s * p < (N : ℝ) ∧
  2 ≤ m ∧ m < (2 - s) / (1 - s) ∧
  2 ≤ p ∧ p < p0Threshold N m s

/-- Open Problem (Bozzola–Mainini, arXiv:2612.07451v1, Section 1.4):
Under Assumption `(A1)`, for every aggregation strength `χ > 0`, mass `M > 0`, and centered
initial density `ρ₀ ∈ Y_{M,2}`, there exist a global weak solution `ρ` and distributional
gradients `G₁, G₂` satisfying (1.1) and the Energy Dissipation Inequality (1.3) for all `T ≥ 0`. -/
def AggregationDiffusionEDIAssumptionA1 : Prop :=
  ∀ (N : ℕ) (m s p χ M : ℝ),
    AssumptionA1 N m s p →
    0 < χ → 0 < M →
    ∀ (ρ₀ : Space N → ℝ), InYM2 N m M ρ₀ →
      ∃ (ρ : ℝ → Space N → ℝ) (G₁ G₂ : ℝ → Space N → Space N),
        IsGlobalWeakSolution m s p χ M ρ₀ ρ G₁ G₂ ∧
        SatisfiesEDI m s p χ ρ₀ ρ G₁ G₂

/-! ### Sanity Theorems -/

theorem assumptionA1_nonempty : AssumptionA1 3 2 (1 / 3) 2 := by
  unfold AssumptionA1 p0Threshold
  norm_num

theorem rieszKernel_zero (N : ℕ) (s : ℝ) : rieszKernel N s 0 = 0 := by
  simp [rieszKernel]

theorem freeEnergy_zero (N : ℕ) (m s p χ : ℝ) (hm : m ≠ 0) :
    freeEnergy N m s p χ (fun _ => 0) = 0 := by
  simp [freeEnergy, Real.zero_rpow hm]

theorem dissipation_integrand_nonneg {N : ℕ} (m χ : ℝ)
    (G₁ G₂ : ℝ → Space N → Space N) (ρ : ℝ → Space N → ℝ) (t : ℝ) (x : Space N)
    (hρ : 0 ≤ ρ t x) :
    0 ≤ ‖weakVelocityField m χ G₁ G₂ t x‖ ^ 2 * ρ t x :=
  mul_nonneg (sq_nonneg _) hρ

end AI4S_AS1576
