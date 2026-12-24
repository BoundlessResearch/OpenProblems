/-
Mean-field log-Sobolev limit conjecture: does the `N`-particle log-Sobolev constant of a mean-field
Gibbs measure converge to the mean-field Polyak–Łojasiewicz constant (`lim λ_N = λ`)?

Question (Delgadino, Gvalani, Pavliotis and Smith, "Phase transitions, logarithmic Sobolev
inequalities, and uniform-in-time propagation of chaos for weakly interacting diffusions",
arXiv:2112.06304, Conjecture 1): under their Assumptions 2.1 and 2.2 on the confinement `V` and
the interaction `W`, is `lim_{N→∞} λ_LSI^N = λ_LSI^∞`? Monmarché ("Equivalence between `N`-particle
log-Sobolev inequalities and non-linear Łojasiewicz inequalities for a class of mean field
systems", arXiv:2609.06574v2) restates the conjecture `λ = lim λ_N` as open. He proves the weaker
equivalence `λ > 0 ⇔ liminf λ_N > 0` for a class of models with a unique free-energy minimiser. He
also gives a non-pairwise counterexample to that equivalence when the minimiser is not unique.

Setting (DGPS Section 2, state space `ℝ^d`, inverse temperature `β`):
* `H_N(x) = Σ_k V(x_k) + (1/(2N)) Σ_{k,l} W(x_k, x_l)`, and the Gibbs measure is
  `M_N ∝ exp(-β H_N) dx` on `(ℝ^d)^N`.
* `λ^N = inf_{ρ ≠ M_N} β⁻¹ I(ρ | M_N) / H(ρ | M_N)` (DGPS (3.3); the factors `1/N` cancel).
* `E^MF(ρ) = β⁻¹ ∫ ρ log ρ + ½ ∫∫ W dρ dρ + ∫ V dρ`, and
  `D(ρ) = ∫ |β⁻¹ ∇ log ρ + ∇V + ∇₁W ⋆ ρ|² ρ`.
* `λ^∞ = inf_{ρ ∉ K} D(ρ) / (E^MF(ρ) - inf E^MF)` (DGPS (3.6)).

What `Goal` states: for every `d ≥ 1` and every model satisfying the hypotheses below,
`λ^N → λ^∞` in `[0, ∞]`.

Hypotheses (DGPS Assumptions 2.1 and 2.2, plus `C¹` regularity):
* `β > 0`.
* `V` is `C¹`, bounded below and `K_V`-convex (`V - K_V |x|²/2` convex), and `V(x) ≥ |x|^δ` for
  `|x| > R₀`, for some `δ > 0`.
* `W` is `C¹` on `ℝ^d × ℝ^d`, bounded below, `K_W`-convex on `ℝ^{2d}`, symmetric, zero on the
  diagonal, and `|∇₁W(x,y)| ≤ C (1 + |W(x,y)| + |V(x)| + |V(y)|)`.
DGPS only assume lower semicontinuity and semiconvexity. The `C¹` assumption makes `∇V` and `∇₁W`
classical gradients. So `Goal` is the conjecture restricted to `C¹` potentials. A counterexample
within this class would refute the conjecture.

Modelling choices (all quantities `[0, ∞]`-valued where junk could otherwise arise):
* Both constants are defined as the largest constant in the inequality,
  `λ^N = sup {λ : ∀ μ, λ · H(μ | M_N) ≤ β⁻¹ I(μ | M_N)}` (quantifying over all unrestricted probability measures `μ` on `(ℝ^d)^N`, matching DGPS arXiv:2112.06304v1), and similarly for `λ^∞`. This is the
  infimum of the ratio with the usual conventions. `H` is Mathlib's `klDiv` (`∞` unless `μ ≪ M_N`
  with integrable log-likelihood ratio).
* Fisher information: `I(μ | M) = 4 ∫ |∇√f|² dM` with `f = dμ/dM`. Here `∇√f` is a weak gradient,
  i.e. a locally integrable `g` with `∫ √f ∇φ = -∫ φ g` for all `C^∞_c` test functions `φ`.
  `I = ∞` if `μ` is not absolutely continuous or `√f` has no weak gradient. The weak gradient is
  unique a.e., so the infimum over weak gradients used in the definition is just its value.
* Dissipation: `D(μ) = ∫ |2β⁻¹ ∇√ρ + √ρ (∇V + ∇₁W ⋆ μ)|² dx`, with `ρ = dμ/dx`. This equals
  `∫ |β⁻¹ ∇ log ρ + ∇V + ∇₁W ⋆ ρ|² ρ`. It is `∞` if `√ρ` has no weak gradient. For finite-energy `μ`,
  the growth bound on `∇₁W` makes `y ↦ ∇₁W(x,y)` `μ`-integrable for `μ`-a.e. `x`. So the Bochner
  integral `∇₁W ⋆ μ` has its true value wherever `ρ(x) > 0`, and only there does it contribute.
* The mean-field infimum ranges over probability densities with finite energy (`ρ log ρ`, `V` and
  `W` integrable). For these, `E^MF` is a finite real number, and `inf E^MF` is finite by DGPS
  Theorem A. Measures of infinite energy are excluded, as the ratio is meaningless for them.
* `(ℝ^d)^N` is `EuclideanSpace ℝ (Fin N × Fin d)`. Its norm is the Euclidean norm of the whole
  configuration, as needed for `|∇|²`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic

namespace Boundless.Problems.Curated.MeanFieldLogSobolevLimit

open MeasureTheory Filter Topology
open scoped ENNReal Classical

/-- A single particle position in `ℝ^d`. -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A configuration of `N` particles in `ℝ^d`, with the Euclidean norm on `ℝ^{Nd}`. -/
abbrev Conf (N d : ℕ) := EuclideanSpace ℝ (Fin N × Fin d)

/-- The position of the `k`-th particle. -/
def particle {N d : ℕ} (x : Conf N d) (k : Fin N) : Pos d :=
  WithLp.toLp 2 (fun i => x (k, i))

/-- `g` is a weak gradient of `f`: `∫ f ∇φ = -∫ φ g` for every smooth compactly supported `φ`. -/
def IsWeakGradient {ι : Type} [Fintype ι] (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
    ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, f x • gradient φ x = -∫ x, φ x • g x

/-- A mean-field model: inverse temperature `β`, confinement `V`, interaction `W`. -/
structure Model (d : ℕ) where
  β : ℝ
  V : Pos d → ℝ
  W : Pos d → Pos d → ℝ

/-- DGPS Assumptions 2.1 and 2.2, with `V` and `W` additionally `C¹`. -/
structure Assumptions {d : ℕ} (m : Model d) : Prop where
  β_pos : 0 < m.β
  V_smooth : ContDiff ℝ 1 m.V
  V_bdd : BddBelow (Set.range m.V)
  V_semiconvex : ∃ K : ℝ, ConvexOn ℝ Set.univ (fun x : Pos d => m.V x - K / 2 * ‖x‖ ^ 2)
  V_confining : ∃ R₀ δ : ℝ, 0 < δ ∧ ∀ x : Pos d, R₀ < ‖x‖ → ‖x‖ ^ δ ≤ m.V x
  W_smooth : ContDiff ℝ 1 (fun z : Pos d × Pos d => m.W z.1 z.2)
  W_bdd : BddBelow (Set.range (fun z : Pos d × Pos d => m.W z.1 z.2))
  W_semiconvex : ∃ K : ℝ, ConvexOn ℝ Set.univ
    (fun z : Pos d × Pos d => m.W z.1 z.2 - K / 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
  W_symm : ∀ x y, m.W x y = m.W y x
  W_diag : ∀ x, m.W x x = 0
  W_growth : ∃ C : ℝ, ∀ x y : Pos d,
    ‖gradient (fun x' => m.W x' y) x‖ ≤ C * (1 + |m.W x y| + |m.V x| + |m.V y|)

variable {d : ℕ}

/-- The `N`-particle Hamiltonian `H_N(x) = Σ_k V(x_k) + (1/(2N)) Σ_{k,l} W(x_k, x_l)`. -/
noncomputable def hamiltonian (m : Model d) (N : ℕ) (x : Conf N d) : ℝ :=
  ∑ k, m.V (particle x k) + 1 / (2 * (N : ℝ)) * ∑ k, ∑ l, m.W (particle x k) (particle x l)

/-- The `N`-particle Gibbs measure `M_N ∝ exp(-β H_N) dx`. -/
noncomputable def gibbs (m : Model d) (N : ℕ) : Measure (Conf N d) :=
  let w : Measure (Conf N d) :=
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-m.β * hamiltonian m N x)))
  (w Set.univ)⁻¹ • w

/-- Relative Fisher information `I(μ | M) = 4 ∫ |∇√(dμ/dM)|² dM` (`∞` if undefined). -/
noncomputable def fisher {ι : Type} [Fintype ι] (μ M : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  if μ ≪ M then
    ⨅ (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (_ : IsWeakGradient (fun x => Real.sqrt (μ.rnDeriv M x).toReal) g),
      4 * ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ 2 ∂M
  else ∞

/-- The log-Sobolev constant `λ^N` of `M_N`: the largest `λ` with
`λ · H(μ | M_N) ≤ β⁻¹ I(μ | M_N)` for all probability measures `μ`. -/
noncomputable def lsiConstant (m : Model d) (N : ℕ) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∀ μ : Measure (Conf N d), IsProbabilityMeasure μ →
    c * InformationTheory.klDiv μ (gibbs m N) ≤ ENNReal.ofReal m.β⁻¹ * fisher μ (gibbs m N)}

/-- The Lebesgue density of `μ`. -/
noncomputable def dens (μ : Measure (Pos d)) (x : Pos d) : ℝ :=
  (μ.rnDeriv volume x).toReal

/-- Probability measures with a density and finite mean-field energy. -/
def FiniteEnergy (m : Model d) (μ : Measure (Pos d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ ≪ volume ∧
    Integrable (fun x => dens μ x * Real.log (dens μ x)) volume ∧
    Integrable m.V μ ∧ Integrable (fun z : Pos d × Pos d => m.W z.1 z.2) (μ.prod μ)

/-- The mean-field free energy `E^MF(μ) = β⁻¹ ∫ ρ log ρ + ½ ∫∫ W dμ dμ + ∫ V dμ`. -/
noncomputable def freeEnergy (m : Model d) (μ : Measure (Pos d)) : ℝ :=
  m.β⁻¹ * ∫ x, dens μ x * Real.log (dens μ x) +
    1 / 2 * ∫ z, m.W z.1 z.2 ∂(μ.prod μ) + ∫ x, m.V x ∂μ

/-- `inf E^MF` over finite-energy probability densities. -/
noncomputable def minFreeEnergy (m : Model d) : ℝ :=
  sInf (freeEnergy m '' {μ | FiniteEnergy m μ})

/-- The dissipation `D(μ) = ∫ |2β⁻¹ ∇√ρ + √ρ (∇V + ∇₁W ⋆ μ)|² dx` (`∞` if `√ρ` has no weak
gradient). -/
noncomputable def dissipation (m : Model d) (μ : Measure (Pos d)) : ℝ≥0∞ :=
  ⨅ (g : Pos d → Pos d) (_ : IsWeakGradient (fun x => Real.sqrt (dens μ x)) g),
    ∫⁻ x, (‖(2 / m.β) • g x + Real.sqrt (dens μ x) •
      (gradient m.V x + ∫ y, gradient (fun x' => m.W x' y) x ∂μ)‖₊ : ℝ≥0∞) ^ 2

/-- The mean-field Polyak–Łojasiewicz constant `λ^∞`: the largest `λ` with
`λ (E^MF(μ) - inf E^MF) ≤ D(μ)` for all finite-energy `μ`. -/
noncomputable def plConstant (m : Model d) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∀ μ : Measure (Pos d), FiniteEnergy m μ →
    c * ENNReal.ofReal (freeEnergy m μ - minFreeEnergy m) ≤ dissipation m μ}

/-- Delgadino–Gvalani–Pavliotis–Smith Conjecture 1 (for `C¹` potentials): `λ^N → λ^∞`. -/
def Goal : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ m : Model d, Assumptions m →
    Tendsto (fun N : ℕ => lsiConstant m (N + 1)) atTop (𝓝 (plConstant m))

end Boundless.Problems.Curated.MeanFieldLogSobolevLimit
