import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-!
# AS1586: The Cai–Fang Linear-in-$p$ Gaussian Coupling Conjecture for Multivariate Self-Normalized Sums

Source: Zhi-Jun Cai and Xiao Fang,
"Third-moment $p$-Wasserstein bounds for self-normalized central limit theorems",
arXiv:2612.12753v1 (08 Dec 2026), Section 1 (Conjecture 1.1) and Section 4.
Primary source URL: https://arxiv.org/html/2612.12753v1

Let `X_1, …, X_n` be independent centered random vectors in `ℝ^d` with finite third moments,
  `S_n = ∑_{i=1}^n X_i`, `V_n = ∑_{i=1}^n X_i X_iᵀ`, `T_n = (V_n^†)^{1/2} S_n`,
where `V_n^†` is the Moore–Penrose generalized inverse of the positive semidefinite matrix `V_n`.
Let `Σ̄_n = (1/n) ∑_{i=1}^n Cov(X_i)` be positive definite and define the Lyapunov third-moment
parameter
  `β = (1/n) ∑_{i=1}^n 𝔼 |Σ̄_n^{-1/2} X_i|^3`.

Theorem 1.1 of Cai and Fang (2026) proves that for each fixed `p ≥ 1`,
  `W_p(L(T_n), N(0, I_d)) ≤ C_p β / √n + C_p √n exp(-c_p n / β²)`
whenever `β ≤ c_p √n`, showing that finite third moments suffice for the optimal `O(n^{-1/2})`
`p`-Wasserstein rate for every fixed `p ≥ 1`. However, the constants `C_p, c_p` in Theorem 1.1
depend on `p` in an unspecified way.

Conjecture 1.1 asks for sharp linear-in-`p` dependence matching the Cramér-type moderate deviation
regime: there exist absolute constants `C, c > 0` such that for every `1 ≤ p ≤ c n / β²`, one can
couple a copy `T_n^(p)` of `T_n` with `Z_p ~ N(0, I_d)` and an event `E_p` satisfying
  `1 - ℙ(E_p) ≤ C exp(-c n / β²)` and `‖(T_n^(p) - Z_p) 1_{E_p}‖_{L^p} ≤ C p β / √n`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace AI4S.AS1586

/-- Euclidean norm `|x| = (∑_j x_j^2)^{1/2}` on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (x j) ^ 2)

/-- Outer product `x xᵀ` as a `d × d` real matrix. -/
def outerProd {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun j k => x j * x k)

/-- Sample sum `S_n(ω) = ∑_{i=1}^n X_i(ω)`. -/
def sampleSum {Ω : Type} {n d : ℕ} (X : Fin n → Ω → (Fin d → ℝ)) (ω : Ω) : Fin d → ℝ :=
  fun j => ∑ i : Fin n, X i ω j

/-- Empirical second-moment matrix `V_n(ω) = ∑_{i=1}^n X_i(ω) X_i(ω)ᵀ`. -/
def empiricalSecondMoment {Ω : Type} {n d : ℕ} (X : Fin n → Ω → (Fin d → ℝ)) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, outerProd (X i ω)

/-- `V_n(ω)` is real symmetric (`IsHermitian`). -/
theorem empiricalSecondMoment_isHermitian {Ω : Type} {n d : ℕ}
    (X : Fin n → Ω → (Fin d → ℝ)) (ω : Ω) :
    (empiricalSecondMoment X ω).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext j k
  simp [empiricalSecondMoment, outerProd, Matrix.conjTranspose_apply, Matrix.sum_apply, mul_comm]

/-- Constructive Moore–Penrose inverse square root `(M^†)^{1/2}` of any real symmetric matrix `M`
via its spectral decomposition `M = U diag(λ) Uᵀ`, mapping positive eigenvalues `λ > 0` to
`1 / √λ` and nonpositive eigenvalues to `0`. When `M` is positive definite, this equals `M^{-1/2}`. -/
noncomputable def psdInvSqrt {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := hM.eigenvectorUnitary
  U * Matrix.diagonal (fun j => if 0 < hM.eigenvalues j then (Real.sqrt (hM.eigenvalues j))⁻¹ else 0) * Uᵀ

/-- The self-normalized random vector `T_n(ω) = (V_n(ω)^†)^{1/2} S_n(ω)`. -/
noncomputable def selfNormalizedSum {Ω : Type} {n d : ℕ}
    (X : Fin n → Ω → (Fin d → ℝ)) (ω : Ω) : Fin d → ℝ :=
  (psdInvSqrt (empiricalSecondMoment X ω) (empiricalSecondMoment_isHermitian X ω)).mulVec
    (sampleSum X ω)

/-- Average population covariance matrix `Σ̄_n = (1/n) ∑_{i=1}^n 𝔼[X_i X_iᵀ]` for centered `X_i`. -/
noncomputable def avgCovMatrix {Ω : Type} [MeasurableSpace Ω] {n d : ℕ}
    (X : Fin n → Ω → (Fin d → ℝ)) (P : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun j k => (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, X i ω j * X i ω k ∂P)

/-- `avgCovMatrix X P` is real symmetric (`IsHermitian`). -/
theorem avgCovMatrix_isHermitian {Ω : Type} [MeasurableSpace Ω] {n d : ℕ}
    (X : Fin n → Ω → (Fin d → ℝ)) (P : Measure Ω) :
    (avgCovMatrix X P).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext j k
  simp [avgCovMatrix, Matrix.conjTranspose_apply, mul_comm]

/-- Third-moment Lyapunov parameter `β = (1/n) ∑_{i=1}^n 𝔼[|Σ̄_n^{-1/2} X_i|^3]`. -/
noncomputable def lyapunovBeta {Ω : Type} [MeasurableSpace Ω] {n d : ℕ}
    (X : Fin n → Ω → (Fin d → ℝ)) (P : Measure Ω) : ℝ :=
  let invSqrtCov := psdInvSqrt (avgCovMatrix X P) (avgCovMatrix_isHermitian X P)
  (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, (euclidNorm (invSqrtCov.mulVec (X i ω))) ^ 3 ∂P

/-- Standard multivariate Gaussian law `N(0, I_d)` on `Fin d → ℝ` constructed as the product of
`d` independent standard normal measures `gaussianReal 0 1`. -/
noncomputable def stdGaussianMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

/-- **Conjecture 1.1 (Cai–Fang, 2026)**: Under the assumptions of Theorem 1.1 (`n ≥ 1`, `d ≥ 1`,
independent centered `X_1, …, X_n` with finite third moments and positive definite `Σ̄_n`), there
exist absolute constants `C, c > 0` such that for every `1 ≤ p ≤ c n / β²`, there is a coupling
probability measure `π` of `(T_n^(p), Z_p, 1_{E_p})` on `(Fin d → ℝ) × (Fin d → ℝ) × Bool` with
marginals `L(T_n)` and `N(0, I_d)` satisfying
  `1 - ℙ(E_p) ≤ C exp(-c n / β²)` and `‖(T_n^(p) - Z_p) 1_{E_p}‖_{L^p} ≤ C p β / √n`. -/
def CaiFangSelfNormalizedCouplingConjecture : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ (X : Fin n → Ω → (Fin d → ℝ)),
      (∀ i, Measurable (X i)) →
      iIndepFun X P →
      (∀ i j, Integrable (fun ω => X i ω j) P) →
      (∀ i j, ∫ ω, X i ω j ∂P = 0) →
      (∀ i, Integrable (fun ω => (euclidNorm (X i ω)) ^ 3) P) →
      (∀ i j k, Integrable (fun ω => X i ω j * X i ω k) P) →
      (avgCovMatrix X P).PosDef →
      0 < lyapunovBeta X P →
      ∀ (p : ℝ),
        1 ≤ p →
        p ≤ c * (n : ℝ) / (lyapunovBeta X P) ^ 2 →
        ∃ (π : Measure ((Fin d → ℝ) × (Fin d → ℝ) × Bool)),
          IsProbabilityMeasure π ∧
          π.map (fun q => q.1) = P.map (selfNormalizedSum X) ∧
          π.map (fun q => q.2.1) = stdGaussianMeasure d ∧
          Integrable (fun q => if q.2.2 then (euclidNorm (q.1 - q.2.1)) ^ p else 0) π ∧
          1 - (π {q | q.2.2 = true}).toReal ≤
            C * Real.exp (-c * (n : ℝ) / (lyapunovBeta X P) ^ 2) ∧
          (∫ q, (if q.2.2 then (euclidNorm (q.1 - q.2.1)) ^ p else 0) ∂π) ^ (1 / p) ≤
            C * p * lyapunovBeta X P / Real.sqrt (n : ℝ)

/-! ### Verified Sanity Theorems -/

/-- `euclidNorm x` is always nonnegative. -/
theorem euclidNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

/-- `euclidNorm 0 = 0`. -/
theorem euclidNorm_zero (d : ℕ) : euclidNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclidNorm]

/-- `euclidNorm x ^ 2 = ∑_j x_j^2`. -/
theorem euclidNorm_sq {d : ℕ} (x : Fin d → ℝ) :
    (euclidNorm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  unfold euclidNorm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))

/-- `psdInvSqrt M hM` is always real symmetric (`IsHermitian`). -/
theorem psdInvSqrt_isHermitian {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    (psdInvSqrt M hM).IsHermitian := by
  unfold psdInvSqrt
  dsimp only
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hD : (Matrix.diagonal (fun j =>
      if 0 < hM.eigenvalues j then (Real.sqrt (hM.eigenvalues j))⁻¹ else 0))ᴴ =
      Matrix.diagonal (fun j =>
      if 0 < hM.eigenvalues j then (Real.sqrt (hM.eigenvalues j))⁻¹ else 0) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  rw [hD, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- On the zero matrix, `psdInvSqrt 0 = 0`, ensuring `T_n = 0` when all observations vanish. -/
theorem psdInvSqrt_zero (d : ℕ) :
    psdInvSqrt (0 : Matrix (Fin d) (Fin d) ℝ) Matrix.isHermitian_zero = 0 := by
  unfold psdInvSqrt
  dsimp only
  have hev : ∀ j : Fin d, (Matrix.isHermitian_zero (n := Fin d) (α := ℝ)).eigenvalues j = 0 := by
    intro j
    have hspec := (Matrix.isHermitian_zero (n := Fin d) (α := ℝ)).eigenvalues_eq j
    simp at hspec
    exact hspec
  have hdiag : Matrix.diagonal (fun j =>
      if 0 < (Matrix.isHermitian_zero (n := Fin d) (α := ℝ)).eigenvalues j
      then (Real.sqrt ((Matrix.isHermitian_zero (n := Fin d) (α := ℝ)).eigenvalues j))⁻¹
      else 0) = 0 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hev]
    · simp [h]
  rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]

/-- The standard multivariate Gaussian measure `N(0, I_d)` is a probability measure. -/
theorem stdGaussianMeasure_isProbability (d : ℕ) :
    IsProbabilityMeasure (stdGaussianMeasure d) := by
  unfold stdGaussianMeasure
  infer_instance

/-- When `X ≡ 0`, the self-normalized vector `T_n` vanishes identically. -/
theorem selfNormalizedSum_zero {Ω : Type} {n d : ℕ} (ω : Ω) :
    selfNormalizedSum (fun (_ : Fin n) (_ : Ω) => (0 : Fin d → ℝ)) ω = 0 := by
  unfold selfNormalizedSum sampleSum
  ext j
  simp [Matrix.mulVec]

end AI4S.AS1586
