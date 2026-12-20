/-
Boundless.Framework.Minimax — the decision-theoretic vocabulary every rate statement uses.

Conventions (fixed; statements in Boundless.Problems depend on them):
* risks live in `ℝ≥0∞` and use the lower Lebesgue integral, so no integrability side conditions;
* a procedure is a Markov kernel from data to decisions (randomised estimators, tests, policies);
* "rate" statements are order statements uniform over an index set (the regime), with constants
  independent of the index. A catalog "Θ(r)" becomes `SameOrder`, "O(r)" `UpperOrder`,
  "Ω(r)" `LowerOrder`, and "Õ(r)" `UpperOrderLog` with an explicit logarithm argument.
-/
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Boundless

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u v w

/-- A statistical model: every parameter `θ` fixes a probability law of the data. -/
structure Model (Θ : Type u) (X : Type v) [MeasurableSpace X] where
  law : Θ → Measure X
  isProb : ∀ θ, IsProbabilityMeasure (law θ)

/-- Randomised procedures from data `X` to decisions `A`. -/
def Procedure (X : Type v) (A : Type w) [MeasurableSpace X] [MeasurableSpace A] :=
  {κ : Kernel X A // IsMarkovKernel κ}

variable {Θ : Type u} {X : Type v} {A : Type w} [MeasurableSpace X] [MeasurableSpace A]

/-- Risk of procedure `δ` at parameter `θ` for a loss `ℓ θ a`. -/
noncomputable def risk (M : Model Θ X) (ℓ : Θ → A → ℝ≥0∞) (δ : Procedure X A) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ a, ℓ θ a ∂(δ.1 x) ∂(M.law θ)

/-- Worst-case risk over a parameter class `S`. -/
noncomputable def worstRisk (M : Model Θ X) (ℓ : Θ → A → ℝ≥0∞) (S : Set Θ) (δ : Procedure X A) : ℝ≥0∞ :=
  ⨆ θ ∈ S, risk M ℓ δ θ

/-- Minimax risk over the procedures in `D` (e.g. all procedures, or all private ones). -/
noncomputable def minimax (M : Model Θ X) (ℓ : Θ → A → ℝ≥0∞) (S : Set Θ) (D : Set (Procedure X A)) : ℝ≥0∞ :=
  ⨅ δ ∈ D, worstRisk M ℓ S δ

section Orders
variable {ι : Type*}

/-- `f ≲ g` on the regime `R`: `f i ≤ C g i` for one constant `C` and every `i ∈ R`. -/
def UpperOrder (f g : ι → ℝ≥0∞) (R : Set ι) : Prop :=
  ∃ C : ℝ≥0, ∀ i ∈ R, f i ≤ C * g i

/-- `f ≳ g` on the regime `R`: `c g i ≤ f i` for one constant `c > 0` and every `i ∈ R`. -/
def LowerOrder (f g : ι → ℝ≥0∞) (R : Set ι) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ i ∈ R, (c : ℝ≥0∞) * g i ≤ f i

/-- `f ≍ g` on `R`. -/
def SameOrder (f g : ι → ℝ≥0∞) (R : Set ι) : Prop :=
  UpperOrder f g R ∧ LowerOrder f g R

/-- `f = Õ(g)` on `R`, with polylogarithmic slack in the explicit argument `L i ≥ 1`:
`f i ≤ C g i (1 + log (L i))^k` for constants `C, k`. -/
def UpperOrderLog (f g : ι → ℝ≥0∞) (L : ι → ℝ) (R : Set ι) : Prop :=
  ∃ (C : ℝ≥0) (k : ℕ), ∀ i ∈ R, f i ≤ C * g i * ENNReal.ofReal ((1 + Real.log (L i)) ^ k)

/-- `f = Ω̃(g)` on `R`. -/
def LowerOrderLog (f g : ι → ℝ≥0∞) (L : ι → ℝ) (R : Set ι) : Prop :=
  ∃ (c : ℝ≥0) (k : ℕ), 0 < c ∧ ∀ i ∈ R, (c : ℝ≥0∞) * g i ≤ f i * ENNReal.ofReal ((1 + Real.log (L i)) ^ k)

/-- Lower-bound rate through a hardness predicate: `hard i v` means "every admissible procedure at
index `i` has worst-case risk at least `v`". Used when procedures range over a family of types
(e.g. all output alphabets), where an infimum over procedures is not a single `⨅`. -/
def LowerRate (hard : ι → ℝ≥0∞ → Prop) (r : ι → ℝ≥0∞) (R : Set ι) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ i ∈ R, hard i (c * r i)

/-- Upper-bound rate through an achievability predicate: `achieve i v` means "some admissible
procedure at index `i` has worst-case risk at most `v`". -/
def UpperRate (achieve : ι → ℝ≥0∞ → Prop) (r : ι → ℝ≥0∞) (R : Set ι) : Prop :=
  ∃ C : ℝ≥0, ∀ i ∈ R, achieve i (C * r i)

end Orders

/-- Real-valued rate expressions are coerced with `ENNReal.ofReal` (negative values become 0). -/
noncomputable abbrev rate {ι : Type*} (r : ι → ℝ) : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (r i)

end Boundless
