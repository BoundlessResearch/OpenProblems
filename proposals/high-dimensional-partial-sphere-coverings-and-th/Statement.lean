import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# CG620 — Optimality of Random Partial Sphere Coverings (Geometric Balls and Bins)

Primary source:
  Steven Hoehner and Gil Kur (2018 / Discrete & Computational Geometry 2021),
  "Discrete & Computational Geometry / Optimal Approximation of Convex Bodies"
  (arXiv:1801.00167v7 [math.MG], Section 4, Conjecture 4.2 `mainconj1`).
  URL: https://arxiv.org/abs/1801.00167

Verbatim open quote (`FinalPaperSub.tex` L154):
  "In addition, we provide a remarkable open problem which is the natural geometric
   generalization of the famous and fundamental \"balls and bins\" problem from probability."
Next sentence (`FinalPaperSub.tex` L154):
  "This problem is tightly connected to the optimality of random polytopes in high dimensions."

Follow-up progress:
  - Steven Hoehner and Gil Kur (arXiv:2501.10607v4, Aug 2026) confirm
    `lim_{d -> infty} V_N(d) = 1 - e^{-1}` under an antipodal symmetry restriction when
    `N(d) -> infty` and `ln N(d) = o(sqrt d)`, while explicitly leaving open the general
    non-antipodal covering case, the `N = exp(Omega(sqrt d))` regime, and dimension monotonicity.

Formalization notes:
  - Standalone Lean 4 `v4.36.0` + Mathlib formalization over the unit Euclidean sphere
    `UnitSphere n` in `EuclideanSpace ℝ (Fin n)` equipped with the normalized Haar spherical
    surface measure `rawSphereMeasure n` (`MeasureTheory.Measure.toSphere`).
  - Replaces Batch 212 `GraphicsMultimedia.lean` (`trivially_true` via `K = 1` and
    `randCov := optCov`) with genuine normalized spherical caps `Metric.ball` of chordal
    radius `capRadius n N x` realizing measure bound `1 / N`, the asymptotic maximum
    covering functional `maxPartialCover n α N`, monotonicity of `C n` for `2 ≤ n`, and
    convergence `C n -> 1 - exp (-α)`.
  - Verified sanity theorems establish `normSphereProb_empty`, `normSphereProb_nonneg`,
    `normSphereProb_le_one`, `normSphereProb_univ` (non-vacuity for `0 < n`), and
    `target_limit_pos`.
-/

namespace DriveCurated.Batch212.CG620

/-- Unit Euclidean sphere `S^{n-1}` inside `ℝ^n`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Induced spherical surface measure `(volume).toSphere` on `S^{n-1}`. -/
noncomputable abbrev rawSphereMeasure (n : ℕ) : MeasureTheory.Measure (UnitSphere n) :=
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Normalized surface probability measure `σ_n` on `S^{n-1}`. -/
noncomputable def normSphereProb (n : ℕ) (S : Set (UnitSphere n)) : ℝ :=
  (rawSphereMeasure n).real S / (rawSphereMeasure n).real Set.univ

/-- Chordal radius on `S^{n-1}` (bounded by sphere diameter `2`) of a spherical cap
    centered at `x` having normalized surface measure at most `1 / N`. -/
noncomputable def capRadius (n N : ℕ) (x : UnitSphere n) : ℝ :=
  sSup { r : ℝ | 0 ≤ r ∧ r ≤ 2 ∧ normSphereProb n (Metric.ball x r) ≤ (1 : ℝ) / (N : ℝ) }

/-- Maximum normalized surface measure covered by `⌈α N⌉` spherical caps of normalized
    measure `1 / N` on `S^{n-1}`. -/
noncomputable def maxPartialCover (n : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ centers : Fin (Nat.ceil (α * (N : ℝ))) → UnitSphere n,
    v = normSphereProb n (Set.iUnion fun i => Metric.ball (centers i) (capRadius n N (centers i))) }

/-- **Open Problem CG620 (Hoehner-Kur, arXiv:1801.00167v7, Conjecture 4.2)**:
    For every `α > 0`, letting `C_{n, α} := lim_{N -> ∞} max_{x_1,...,x_{⌈α N⌉}} σ_n(⋃_i B_G(x_i, 1/N))`,
    the sequence `n ↦ C_{n, α}` is non-increasing in `n ≥ 2` and converges to `1 - e^{-α}` as `n → ∞`. -/
def OpenProblem_CG620 : Prop :=
  ∀ α : ℝ, 0 < α →
    ∃ C : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n →
        Filter.Tendsto (fun N : ℕ => maxPartialCover n α N)
          Filter.atTop (nhds (C n))) ∧
      (∀ n m : ℕ, 2 ≤ n → n ≤ m → C m ≤ C n) ∧
      Filter.Tendsto C Filter.atTop (nhds (1 - Real.exp (-α)))

/-- Sanity theorem: the normalized spherical probability of the empty set is zero. -/
theorem normSphereProb_empty (n : ℕ) : normSphereProb n ∅ = 0 := by
  rw [normSphereProb, MeasureTheory.measureReal_empty, zero_div]

/-- Sanity theorem: normalized spherical surface measure is everywhere non-negative. -/
theorem normSphereProb_nonneg (n : ℕ) (S : Set (UnitSphere n)) : 0 ≤ normSphereProb n S :=
  div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg

/-- Sanity theorem: normalized spherical surface measure is bounded above by `1`. -/
theorem normSphereProb_le_one (n : ℕ) (S : Set (UnitSphere n)) : normSphereProb n S ≤ 1 :=
  div_le_one_of_le₀
    (MeasureTheory.measureReal_mono (Set.subset_univ S)
      (MeasureTheory.measure_ne_top (rawSphereMeasure n) Set.univ))
    MeasureTheory.measureReal_nonneg

/-- Sanity theorem (non-vacuity): for every positive dimension `n > 0`, the unit sphere is
    nonempty with positive finite surface measure, so its normalized measure equals `1`. -/
theorem normSphereProb_univ (n : ℕ) (hn : 0 < n) : normSphereProb n Set.univ = 1 := by
  let v : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have h1 : v ≠ 0 := by
    intro h0
    have hnorm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [PiLp.norm_single, norm_one]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨v, 0, h1⟩⟩
  have : NeZero (rawSphereMeasure n) :=
    ⟨MeasureTheory.Measure.toSphere_ne_zero
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))⟩
  exact div_self (MeasureTheory.measureReal_univ_ne_zero (μ := rawSphereMeasure n))

/-- Sanity theorem: for every `α > 0`, the conjectured limiting coverage `1 - e^{-α}` is positive. -/
theorem target_limit_pos {α : ℝ} (hα : 0 < α) : 0 < 1 - Real.exp (-α) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))

end DriveCurated.Batch212.CG620
