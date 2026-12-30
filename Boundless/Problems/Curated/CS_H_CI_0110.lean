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
open MeasureTheory

abbrev Vec (d : ℕ) := Fin d → ℝ

structure SCM (d m : ℕ) where
  A : Fin d → Fin d → ℝ
  noise : Fin d → Measure ℝ
  target : Equiv.Perm (Fin d)
  scale : Fin d → ℝ
  offset : Fin d → ℝ
  mix : Vec d → Vec m
  base : Vec d → Vec d
  post : Fin d → Vec d → Vec d

variable {d m : ℕ}

def admissible (M : SCM d m) : Prop :=
  (∃ rank : Fin d → ℕ, ∀ i j, M.A i j ≠ 0 → rank j < rank i) ∧
  (∀ i, IsProbabilityMeasure (M.noise i) ∧ (M.noise i).IsOpenPosMeasure) ∧
  Topology.IsEmbedding M.mix ∧ Differentiable ℝ M.mix ∧
  Measurable M.base ∧
  (∀ e i, M.base e i = (∑ j, M.A i j * M.base e j) + e i) ∧
  ∀ k, 0 < M.scale k ∧ Measurable (M.post k) ∧
    (∀ e i, M.post k e i = if i = M.target k then M.scale k * e i + M.offset k
      else (∑ j, M.A i j * M.post k e j) + e i) ∧
    (Measure.pi M.noise).map (M.post k) ≠ (Measure.pi M.noise).map M.base

def sameLaws (M N : SCM d m) : Prop :=
  (Measure.pi M.noise).map (M.mix ∘ M.base) = (Measure.pi N.noise).map (N.mix ∘ N.base) ∧
  ∀ k, (Measure.pi M.noise).map (M.mix ∘ M.post k) =
    (Measure.pi N.noise).map (N.mix ∘ N.post k)

def aligned (M N : SCM d m) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Vec d), (∀ i, c i ≠ 0) ∧
    (∀ k, N.target k = σ (M.target k)) ∧
    (∀ x, N.mix (fun j => c j * x (σ.symm j)) = M.mix x) ∧
    ∀ i j, N.A i j * c j = c i * M.A (σ.symm i) (σ.symm j)

/-- Two linear DAGs with independent full-support noises and one nontrivial
perfect intervention per node have identical visible laws but have no
simultaneous alignment of the targets, mixing maps and structural matrices. -/
def OpenProblem : Prop :=
  ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ∃ M N : SCM d m,
    admissible M ∧ admissible N ∧ sameLaws M N ∧ ¬ aligned M N

end Boundless.Curated.CS_H_CI_0110
