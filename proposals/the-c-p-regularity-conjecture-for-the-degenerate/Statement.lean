import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
# AS1577: The $C^{p'}$-Regularity Conjecture for the Degenerate $p$-Poisson Equation in Dimensions $n \ge 3$

- **Primary source**: Jehan Oh, *The $C^{p'}$-regularity conjecture under axial symmetry*,
  arXiv:2612.09332v1 (December 6, 2026), Section 1.
  URL: https://arxiv.org/html/2612.09332v1
- **Open status**: Verified open as of 2026-12-09. Settled for $n = 2$ (Araújo–Teixeira–Urbano 2017),
  for $2 < p < 2 + \varepsilon_n$ (Lee–Lee 2026), for $p \ge p_0(n)$ (Ma–Wang–Zhu 2026), and for
  axially symmetric solutions (Oh 2026); open for general weak solutions in dimensions $n \ge 3$
  and intermediate exponents $p > 2$.

## Formalization Notes
- By the classical regularity theory of Ural'tseva, Uhlenbeck, Evans, DiBenedetto, Lewis, and
  Tolksdorf, every $W^{1,p}_{\mathrm{loc}}(\Omega)$ weak solution of
  $-\operatorname{div}(|Du|^{p-2} Du) = f$ with $f \in L^\infty_{\mathrm{loc}}(\Omega)$ and $p > 2$
  automatically belongs to $C^1_{\mathrm{loc}}(\Omega)$. Encoding `ContDiffOn ℝ 1 u Ω` in
  `IsWeakSolutionPPoisson` ensures `fderiv ℝ u x` is the genuine Fréchet derivative at every
  `x ∈ Ω` (avoiding junk values of `fderiv`) and makes the weak-form integrand continuous and
  compactly supported on `Ω`.
- The Euclidean gradient `gradVec u x` is constructed via the Riesz isomorphism
  `(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u x)`.
- Local $C^{1, 1/(p-1)}$ regularity is stated on every compact subset `K ⊆ Ω`.
-/

namespace AS1577

open MeasureTheory

/-- Euclidean gradient vector of a scalar function on $\mathbb{R}^n$, constructed from its
Fréchet derivative via the Riesz representation isomorphism. -/
noncomputable def gradVec {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u x)

/-- Local boundedness ($L^\infty_{\mathrm{loc}}(\Omega)$) of a measurable forcing term `f`
on an open set `Ω ⊆ ℝ^n`. -/
def IsLocallyBoundedOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Measurable f ∧
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |f x| ≤ M

/-- A $C^1_{\mathrm{loc}}(\Omega)$ weak solution of the degenerate $p$-Poisson equation
$-\operatorname{div}(|Du|^{p-2} Du) = f$ in $\Omega$, tested against all smooth compactly
supported functions $\varphi \in C_c^\infty(\Omega)$. -/
def IsWeakSolutionPPoisson {n : ℕ} (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    (∫ x, ‖gradVec u x‖ ^ (p - 2) * inner ℝ (gradVec u x) (gradVec φ x)) =
      ∫ x, f x * φ x

/-- Local $C^{1,\gamma}(\Omega)$ regularity: `u` is continuously differentiable on `Ω` and its
gradient is $\gamma$-Hölder continuous on every compact subset `K ⊆ Ω`. -/
def IsLocallyC1HolderOn {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖gradVec u x - gradVec u y‖ ≤ C * ‖x - y‖ ^ γ

/-- **The $C^{p'}$-Regularity Conjecture in Dimensions $n \ge 3$** (Oh 2026, Section 1):
For every dimension $n \ge 3$, every exponent $p > 2$, every open set $\Omega \subseteq \mathbb{R}^n$,
and every locally bounded forcing term $f$, every weak solution $u$ of
$-\operatorname{div}(|Du|^{p-2} Du) = f$ in $\Omega$ belongs to $C^{1, 1/(p-1)}_{\mathrm{loc}}(\Omega)$. -/
def AS1577_cp_prime_regularity_conjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
  ∀ (p : ℝ), 2 < p →
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen Ω →
  ∀ (f u : EuclideanSpace ℝ (Fin n) → ℝ),
    IsLocallyBoundedOn f Ω →
    IsWeakSolutionPPoisson p Ω f u →
    IsLocallyC1HolderOn u Ω (1 / (p - 1))

/-! ### Sanity Theorems -/

/-- For every `p > 2`, the conjectured Hölder exponent `1 / (p - 1)` lies strictly in `(0, 1)`. -/
theorem holder_exponent_bounds {p : ℝ} (hp : 2 < p) :
    0 < 1 / (p - 1) ∧ 1 / (p - 1) < 1 := by
  have hp1 : 1 < p - 1 := by linarith
  have hp0 : 0 < p - 1 := by linarith
  constructor
  · exact one_div_pos.mpr hp0
  · exact (div_lt_one hp0).mpr hp1

/-- The gradient of any constant function is identically zero. -/
theorem gradVec_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradVec (fun _ => c) x = 0 := by
  simp [gradVec]

/-- Non-vacuousness check: every constant function is a weak solution of the homogeneous
$p$-Poisson equation ($f \equiv 0$) for every `p > 2` and every open `Ω`, and belongs to
$C^{1, 1/(p-1)}_{\mathrm{loc}}(\Omega)$. -/
theorem const_satisfies_pPoisson_and_C1Holder {n : ℕ} (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    IsLocallyBoundedOn (fun _ => (0 : ℝ)) Ω ∧
    IsWeakSolutionPPoisson p Ω (fun _ => 0) (fun _ => c) ∧
    IsLocallyC1HolderOn (fun _ => c) Ω (1 / (p - 1)) := by
  refine ⟨⟨measurable_const, fun K _ _ => ⟨0, le_rfl, fun x _ => by simp⟩⟩, ?_, ?_⟩
  · refine ⟨contDiffOn_const, fun φ _ _ _ => ?_⟩
    simp [gradVec_const]
  · refine ⟨contDiffOn_const, fun K _ _ => ⟨0, le_rfl, fun x _ y _ => ?_⟩⟩
    simp [gradVec_const]

/-- Sharpness of the exponent $1 / (p - 1)$: for any $p > 2$ and any strictly larger exponent
$\gamma > 1 / (p - 1)$, the radial benchmark profile $|x|^{p'}$ (whose gradient norm scales as
$p' r^{1/(p-1)}$) cannot satisfy a Hölder bound $p' r^{1/(p-1)} \le C r^\gamma$ on $(0, 1]$. -/
theorem sharpness_of_holder_exponent {p γ : ℝ} (hp : 2 < p) (hγ : 1 / (p - 1) < γ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      (p / (p - 1)) * r ^ (1 / (p - 1)) ≤ C * r ^ γ := by
  rintro ⟨C, hC, hbound⟩
  have hp1 : 0 < p - 1 := by linarith
  have hp' : 0 < p / (p - 1) := div_pos (by linarith) hp1
  have hdiff : 0 < γ - 1 / (p - 1) := sub_pos.mpr hγ
  let M : ℝ := max 1 ((C + 1) / (p / (p - 1)))
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  let r : ℝ := (2 * M) ^ (-(1 / (γ - 1 / (p - 1))))
  have h2M_gt_one : 1 < 2 * M := by linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr_le_one : r ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos h2M_gt_one.le
    exact neg_nonpos.mpr (one_div_nonneg.mpr hdiff.le)
  have hstep := hbound r hr_pos hr_le_one
  have hr_pow : r ^ (γ - 1 / (p - 1)) = (2 * M)⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_mul (by linarith : 0 ≤ 2 * M)]
    have hne : γ - 1 / (p - 1) ≠ 0 := ne_of_gt hdiff
    have hexp : -(1 / (γ - 1 / (p - 1))) * (γ - 1 / (p - 1)) = -1 := by
      rw [neg_mul, one_div_mul_cancel hne]
    rw [hexp, Real.rpow_neg_one]
  have hsplit : r ^ γ = r ^ (1 / (p - 1)) * r ^ (γ - 1 / (p - 1)) := by
    rw [← Real.rpow_add hr_pos]
    ring_nf
  rw [hsplit, hr_pow] at hstep
  have hr1_pos : 0 < r ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hr_pos _
  have hcancel : p / (p - 1) ≤ C * (2 * M)⁻¹ := by
    nlinarith
  have hC_lt : C < (p / (p - 1)) * (2 * M) := by
    have h1 : (C + 1) / (p / (p - 1)) ≤ M := le_max_right _ _
    have h2 : C + 1 ≤ (p / (p - 1)) * M := by
      have := (div_le_iff₀ hp').mp h1
      linarith
    nlinarith
  have hmul : (p / (p - 1)) * (2 * M) ≤ C := by
    have h2M_pos : 0 < 2 * M := by linarith
    have hne : 2 * M ≠ 0 := ne_of_gt h2M_pos
    have h1 := mul_le_mul_of_nonneg_right hcancel h2M_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h1
    exact h1
  linarith

end AS1577
