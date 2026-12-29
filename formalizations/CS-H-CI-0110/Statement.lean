import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Linarith

/-! CS-H-CI-0110. Full support and perfect interventions.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0110
open MeasureTheory ProbabilityTheory Set Real
variable {I : Type} [Fintype I] [DecidableEq I]

def joint (I : Type) [Fintype I] (μ : Measure ℝ) : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => μ)

def shift (i : I) (t : ℝ) (x : I → ℝ) (j : I) := x j + if j = i then t else 0

def visible (I : Type) [Fintype I] (μ : Measure ℝ) (f : (I → ℝ) → I → ℝ) :=
  (joint I μ).map f

def after (μ : Measure ℝ) (f : (I → ℝ) → I → ℝ) (i : I) (t : ℝ) :=
  (joint I μ).map (f ∘ shift i t)

def examplePair (I : Type) [Fintype I] [DecidableEq I] (μ ν : Measure ℝ)
    (f : (I → ℝ) ≃ₜ (I → ℝ)) (t : ℝ) :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  μ.IsOpenPosMeasure ∧ ν.IsOpenPosMeasure ∧ 0 < t ∧ Differentiable ℝ f ∧ Differentiable ℝ f.symm ∧
  visible I μ f = visible I ν id ∧
  (∀ i, after μ f i t = after ν id i t ∧ after μ f i t ≠ visible I μ f ∧
    after μ id i t ≠ visible I μ id ∧ after ν id i t ≠ visible I ν id) ∧
  ¬ ∃ (σ : Equiv.Perm I) (c b : I → ℝ), ∀ x i, f x i = c i * x (σ i) + b i

def translation (t : ℝ) (x : ℝ) := x + t

/-- In every positive finite dimension there are two independent-noise
linear SCMs on the empty graph with full support. Model one uses f and
model two the identity. The intervention indexed by i shifts only noise i,
with unit scale. The laws agree in every environment but the embeddings
are unrelated even by coordinatewise affine maps and permutations.
The second clause characterizes invisible shifts for scalar order isomorphisms. -/
def OpenProblem : Prop :=
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], ∃ μ ν f t, examplePair I μ ν f t) ∧
  (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (h : ℝ ≃o ℝ) (t : ℝ),
    μ.map (h ∘ translation t) = (μ.map h).map (translation t) ↔ ∀ x, h (x+t) = h x + t)

end Boundless.Curated.CS_H_CI_0110
