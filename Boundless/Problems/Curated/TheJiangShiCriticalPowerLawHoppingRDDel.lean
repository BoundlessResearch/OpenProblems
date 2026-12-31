import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# AS1584: The Jiang-Shi Critical Power-Law Hopping (r = d) Delocalization Conjecture
# for Anderson Models with Bounded-Density Site Potentials

Primary source: Huajian Jiang and Yunfeng Shi,
"Localization for Anderson Models with Power-Law Hopping at Non-Subcritical Decay Exponents",
arXiv:2612.05335v1 (December 3, 2026), Section 1 and Remark 1.4.
-/

namespace AS1584

open MeasureTheory ProbabilityTheory

/-- Lattice point in `ℤ^d`. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Scalar field on `ℤ^d`. -/
abbrev L2Z (d : ℕ) := Lattice d → ℂ

/-- Maximum norm `|x| = max_{1 ≤ i ≤ d} |x_i|` on `ℤ^d`. -/
def maxNorm {d : ℕ} (x : Lattice d) : ℕ :=
  Finset.univ.sup (fun i => (x i).natAbs)

/-- Membership in `ℓ²(ℤ^d)`. -/
def IsL2 {d : ℕ} (u : L2Z d) : Prop :=
  Summable (fun x : Lattice d => ‖u x‖ ^ 2)

/-- Hermitian symmetry of a deterministic hopping kernel `T : ℤ^d × ℤ^d → ℂ`. -/
def IsHermitianKernel {d : ℕ} (T : Lattice d → Lattice d → ℂ) : Prop :=
  ∀ x y : Lattice d, T y x = starRingEnd ℂ (T x y)

/-- Power-law off-diagonal decay `|T(x, y)| ≤ C (1 + |x - y|)^{-r}` with decay exponent `r`. -/
def HasPowerLawDecay {d : ℕ} (T : Lattice d → Lattice d → ℂ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ x y : Lattice d,
      ‖T x y‖ ≤ C * (1 + (maxNorm (x - y) : ℝ)) ^ (-r)

/-- Boundedness of the hopping operator `(Tu)(x) = ∑_y T(x, y) u(y)` on `ℓ²(ℤ^d)`. -/
def IsBoundedOnL2 {d : ℕ} (T : Lattice d → Lattice d → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧
    ∀ u : L2Z d, IsL2 u →
      (∀ x : Lattice d, Summable (fun y : Lattice d => T x y * u y)) ∧
      Summable (fun x : Lattice d => ‖∑' y : Lattice d, T x y * u y‖ ^ 2) ∧
      (∑' x : Lattice d, ‖∑' y : Lattice d, T x y * u y‖ ^ 2) ≤
        M ^ 2 * (∑' x : Lattice d, ‖u x‖ ^ 2)

/-- Domain `D(V_ω) = {u ∈ ℓ²(ℤ^d) : ∑_x |V_x(ω) u(x)|² < ∞}` of the random operator. -/
def InDomain {d : ℕ} (v : Lattice d → ℝ) (u : L2Z d) : Prop :=
  IsL2 u ∧ Summable (fun x : Lattice d => ‖(v x : ℂ) * u x‖ ^ 2)

/-- Action of the random Anderson operator `(H_{lam, ω} u)(x) = V_x(ω) u(x) + lam ∑_y T(x, y) u(y)`. -/
noncomputable def applyH {d : ℕ} (T : Lattice d → Lattice d → ℂ) (lam : ℝ)
    (v : Lattice d → ℝ) (u : L2Z d) (x : Lattice d) : ℂ :=
  (v x : ℂ) * u x + (lam : ℂ) * ∑' y : Lattice d, T x y * u y

/-- `(E, psi)` is an `ℓ²`-eigenpair of `H_{lam, ω}` (`psi ∈ D(V_ω) \ {0}`, `H_{lam, ω} psi = E psi`). -/
def IsEigenpair {d : ℕ} (T : Lattice d → Lattice d → ℂ) (lam : ℝ)
    (v : Lattice d → ℝ) (E : ℝ) (psi : L2Z d) : Prop :=
  InDomain v psi ∧ (∃ x : Lattice d, psi x ≠ 0) ∧
    ∀ x : Lattice d, applyH T lam v psi x = (E : ℂ) * psi x

/-- Pure point spectrum on `ℓ²(ℤ^d)`: no nonzero `u ∈ ℓ²(ℤ^d)` is orthogonal to all `ℓ²`-eigenfunctions. -/
def HasPurePointSpectrum {d : ℕ} (T : Lattice d → Lattice d → ℂ) (lam : ℝ)
    (v : Lattice d → ℝ) : Prop :=
  ∀ u : L2Z d, IsL2 u →
    (∀ (E : ℝ) (psi : L2Z d), IsEigenpair T lam v E psi →
      ∑' x : Lattice d, starRingEnd ℂ (psi x) * u x = 0) →
    ∀ x : Lattice d, u x = 0

/-- A Borel probability measure `mu` on `ℝ` has a bounded Lebesgue density. -/
def HasBoundedDensity (mu : Measure ℝ) : Prop :=
  IsProbabilityMeasure mu ∧
    ∃ (f : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ Measurable f ∧
      (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ M) ∧
      mu = volume.withDensity (fun t => ENNReal.ofReal (f t))

/-- The site potentials `{V_x}_{x ∈ ℤ^d}` are i.i.d. real-valued random variables with law `mu`. -/
def IsIIDPotentials {d : ℕ} {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (V : Lattice d → Omega → ℝ) (mu : Measure ℝ) : Prop :=
  (∀ x : Lattice d, Measurable (V x)) ∧
  iIndepFun V P ∧
  (∀ x : Lattice d, P.map (V x) = mu)

/-- **AS1584 (Jiang-Shi Critical `r = d` Bounded-Density Delocalization Conjecture, Remark 1.4)**:
At the critical power-law decay exponent `r = d`, there exists a dimension `d ≥ 1`, a deterministic
bounded Hermitian hopping kernel `T` with `|T(x, y)| ≲ (1 + |x - y|)^{-d}`, and a single-site
probability distribution `mu` with bounded Lebesgue density such that for every probability space
carrying i.i.d. site potentials with law `mu`, the pure point spectrum conclusion fails almost
surely for arbitrarily small hopping strength `lam > 0`. -/
def AS1584_jiang_shi_critical_delocalization_conjecture : Prop :=
  ∃ (d : ℕ), 0 < d ∧
  ∃ (T : Lattice d → Lattice d → ℂ),
    IsHermitianKernel T ∧ HasPowerLawDecay T (d : ℝ) ∧ IsBoundedOnL2 T ∧
  ∃ (mu : Measure ℝ), HasBoundedDensity mu ∧
  ∀ (Omega : Type) [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (V : Lattice d → Omega → ℝ),
    IsIIDPotentials P V mu →
    ∀ (eps : ℝ), 0 < eps →
    ∃ (lam : ℝ), 0 < lam ∧ lam < eps ∧
      ∀ᵐ omega ∂P, ¬ HasPurePointSpectrum T lam (fun x => V x omega)

/-! ### Proved Sanity Theorems -/

theorem maxNorm_zero (d : ℕ) : maxNorm (0 : Lattice d) = 0 := by
  simp [maxNorm]

theorem maxNorm_neg {d : ℕ} (x : Lattice d) : maxNorm (-x) = maxNorm x := by
  simp [maxNorm]

theorem maxNorm_sub_comm {d : ℕ} (x y : Lattice d) : maxNorm (x - y) = maxNorm (y - x) := by
  have h : y - x = -(x - y) := by abel
  rw [h, maxNorm_neg]

theorem zero_isL2 (d : ℕ) : IsL2 (0 : L2Z d) := by
  simp [IsL2, summable_zero]

theorem zero_kernel_isHermitian (d : ℕ) :
    IsHermitianKernel (fun (_ _ : Lattice d) => (0 : ℂ)) := by
  intro _ _
  simp

theorem zero_kernel_hasPowerLawDecay (d : ℕ) (r : ℝ) :
    HasPowerLawDecay (fun (_ _ : Lattice d) => (0 : ℂ)) r := by
  refine ⟨1, by norm_num, fun x y => ?_⟩
  simp only [norm_zero, one_mul]
  positivity

theorem zero_kernel_isBoundedOnL2 (d : ℕ) :
    IsBoundedOnL2 (fun (_ _ : Lattice d) => (0 : ℂ)) := by
  refine ⟨1, by norm_num, fun u _ => ?_⟩
  refine ⟨fun _ => ?_, ?_, ?_⟩
  · simp [summable_zero]
  · simp [summable_zero]
  · simp only [zero_mul, tsum_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow, one_mul]
    exact tsum_nonneg (fun _ => sq_nonneg _)

end AS1584
