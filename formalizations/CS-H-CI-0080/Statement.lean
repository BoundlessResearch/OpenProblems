import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
-- CS-H-CI-0080. Each allocation selects a set of unit-treatment cells.
namespace Boundless.Curated.CS_H_CI_0080
variable {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
noncomputable def mass (w : I → T → ℝ) (x : I → T) := ∏ i, w i (x i)
noncomputable def mean (A : Finset (I → T)) (f : (I → T) → ℝ) (w : I → T → ℝ) :=
  (∑ x ∈ A, f x * mass w x) / ∑ x ∈ A, mass w x

noncomputable def normRow (w : T → ℝ) (a : T) := w a / ∑ b, w b

def allowed (q : I → T → ℝ) (G : ℝ) (p : I → T → ℝ) :=
  ∀ i, (∀ a, 0 < p i a) ∧ (∑ a, p i a = 1) ∧
    ∀ a b, p i a * q i b ≤ G * p i b * q i a
noncomputable def vertex (q : I → T → ℝ) (G : ℝ) (c : I × T → Bool) (i : I) :=
  normRow (fun a => if c (i,a) then G * q i a else q i a)


/-- With unit-specific nominal scores, any nonempty conditioning family
admits sharp lower and upper conditional means at binary tilt masks. -/
def OpenProblem : Prop :=
  ∀ {I T : Type} [Fintype I] [Fintype T] [Nonempty T]
    (A : Finset (I → T)), A.Nonempty → ∀ (f : (I → T) → ℝ)
    (q : I → T → ℝ), (∀ i a, 0 < q i a) → ∀ G : ℝ, 1 ≤ G →
    (∀ p, allowed q G p → 0 < ∑ x ∈ A, mass p x) ∧
    ∃ lo hi, allowed q G (vertex q G lo) ∧ allowed q G (vertex q G hi) ∧
      ∀ p, allowed q G p →
        mean A f (vertex q G lo) ≤ mean A f p ∧ mean A f p ≤ mean A f (vertex q G hi)
end Boundless.Curated.CS_H_CI_0080
