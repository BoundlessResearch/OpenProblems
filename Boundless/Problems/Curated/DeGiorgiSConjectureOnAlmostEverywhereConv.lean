import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AS1571: De Giorgi's Conjecture on Pointwise Almost-Everywhere Convergence of the Fourth-Order Regularization of the 1D Perona-Malik Equation

Primary source:
Michele Caselli, Mattia Freguglia, and Nicola Picenni,
*On De Giorgi's conjecture about the fourth order regularization of the Perona-Malik equation*,
https://arxiv.org/html/2612.04136v1 (December 2, 2026), Section 1 (Conjecture A) and Section 1.3.

Original problem source:
Ennio De Giorgi, *Conjectures concerning some evolution problems*, Duke Math. J. 81 (1996), 255-268, Problem 1 / Conjecture 1.

Open-problem statement (verbatim from Section 1.3 of arXiv:2612.04136v1):
"These results suggest that the fourth order regularization may single out a canonical evolution for the Perona-Malik equation, although this remains an open problem at present."

Context:
The one-dimensional Perona-Malik equation $u_t = (\phi'(u_x))_x$ with $\phi(p) = \frac{1}{2}\log(1 + p^2)$
and $\phi'(p) = \frac{p}{1 + p^2}$ is a classical forward-backward nonlinear diffusion PDE from image
denoising that is parabolic for $|u_x| < 1$ and backward parabolic for $|u_x| > 1$. Its fourth-order
regularization
$$u_t(t, x) = -\varepsilon u_{xxxx}(t, x) + (\phi'(u_x(t, x)))_x, \qquad u(0, x) = f(x),$$
is the $L^2$-gradient flow of $E_\varepsilon(u) = \int \left[\frac{\varepsilon}{2} u_{xx}^2 + \phi(u_x)\right] dx$
and admits a unique smooth global solution for every $\varepsilon > 0$.
In arXiv:2612.04136v1 (Dec 2026), Caselli, Freguglia, and Picenni prove compactness up to a subsequence
(Theorem 1.1), recover the maximum principle and total-variation monotonicity for every subsequential limit
(Theorem 1.3), rule out all locally Lipschitz convex-integration weak solutions for transcritical data
(Theorem 1.4), and prove discontinuous dependence on initial data in $C^\infty$ via anomalous energy
dissipation (Theorem 1.2). Whether the full limit $\lim_{\varepsilon \to 0^+} u_\varepsilon(t, x)$ exists
for almost every $(t, x) \in [0, +\infty) \times \mathbb{R}$ for every fixed $f \in C_c^\infty(\mathbb{R})$
(De Giorgi's Conjecture A) remains open.
-/

namespace AI4S.Batch207.AS1571

/-- The Perona-Malik flux $\phi'(p) = \frac{p}{1 + p^2}$ corresponding to $\phi(p) = \frac{1}{2}\log(1 + p^2)$. -/
noncomputable def peronaMalikFlux (p : ℝ) : ℝ :=
  p / (1 + p ^ 2)

/-- Sign condition (1.3): $p \phi'(p) \ge 0$ for all $p \in \mathbb{R}$. -/
theorem peronaMalikFlux_sign (p : ℝ) : 0 ≤ p * peronaMalikFlux p := by
  unfold peronaMalikFlux
  have hpos : (0 : ℝ) < 1 + p ^ 2 := by positivity
  rw [mul_div_assoc']
  exact div_nonneg (mul_self_nonneg p) hpos.le

/-- Uniform flux bound $|\phi'(p)| \le 1/2$ for all $p \in \mathbb{R}$. -/
theorem peronaMalikFlux_abs_le_half (p : ℝ) : |peronaMalikFlux p| ≤ 1 / 2 := by
  unfold peronaMalikFlux
  have hpos : (0 : ℝ) < 1 + p ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hsq : 0 ≤ (1 - |p|) ^ 2 := sq_nonneg _
  have habs : |p| ^ 2 = p ^ 2 := sq_abs p
  linarith

/--
A smooth bounded classical solution $u : [0, +\infty) \times \mathbb{R} \to \mathbb{R}$ of the
fourth-order regularized 1D Perona-Malik equation (1.1) with regularization parameter $\varepsilon > 0$
and initial datum $f : \mathbb{R} \to \mathbb{R}$.
-/
def IsRegPeronaMalikSolution (eps : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
  (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |u t x| ≤ M) ∧
  (∀ x : ℝ, u 0 x = f x) ∧
  (∀ t : ℝ, 0 < t → ∀ x : ℝ,
    deriv (fun s => u s x) t =
      -eps * iteratedDeriv 4 (u t) x +
      deriv (fun y => peronaMalikFlux (deriv (u t) y)) x)

/-- Sanity check: the identically zero function is a bounded smooth solution for $f \equiv 0$ and any $\varepsilon$. -/
theorem zero_isRegPeronaMalikSolution (eps : ℝ) :
    IsRegPeronaMalikSolution eps (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨contDiff_const, ⟨0, fun _ _ _ => by simp⟩, fun _ => rfl, ?_⟩
  intro t _ x
  have h4 : iteratedDeriv 4 (fun _ : ℝ => (0 : ℝ)) x = 0 := by simp
  have hflux : (fun y : ℝ => peronaMalikFlux (deriv (fun _ : ℝ => (0 : ℝ)) y)) = fun _ => 0 := by
    funext y
    simp [peronaMalikFlux]
  rw [h4, hflux]
  simp

/--
**De Giorgi's Conjecture on the Fourth-Order Regularization of the 1D Perona-Malik Equation**
(De Giorgi 1996, Conjecture 1; Caselli, Freguglia, and Picenni, arXiv:2612.04136v1, Conjecture A):
For every $f \in C_c^\infty(\mathbb{R})$ and every family $\{u_\varepsilon\}_{\varepsilon > 0}$ of
bounded classical solutions to (1.1) with fixed initial datum $f_\varepsilon = f$, the pointwise limit
$\lim_{\varepsilon \to 0^+} u_\varepsilon(t, x)$ exists for Lebesgue-almost every
$(t, x) \in [0, +\infty) \times \mathbb{R}$.
-/
def DeGiorgiPeronaMalikConjecture : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ u : ℝ → ℝ → ℝ → ℝ,
      (∀ eps : ℝ, 0 < eps → IsRegPeronaMalikSolution eps f (u eps)) →
      ∀ᵐ p ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ))),
        ∃ L : ℝ, Filter.Tendsto (fun eps : ℝ => u eps p.1 p.2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L)

end AI4S.Batch207.AS1571
