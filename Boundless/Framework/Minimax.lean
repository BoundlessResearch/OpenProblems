/-
Boundless Research — shared minimax decision-theory definitions.
-/
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace Boundless

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A randomized statistical procedure (Markov kernel) from observation space `X` to action space `Y`. -/
abbrev Procedure (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] : Type _ :=
  {κ : Kernel X Y // IsMarkovKernel κ}

/-- Two `ℝ≥0∞`-valued functions agree up to positive finite multiplicative constants on `S`. -/
def SameOrder {ι : Type*} (f g : ι → ℝ≥0∞) (S : Set ι) : Prop :=
  ∃ c C : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ 0 < C ∧ C ≠ ⊤ ∧
    ∀ x ∈ S, c * g x ≤ f x ∧ f x ≤ C * g x

end Boundless
