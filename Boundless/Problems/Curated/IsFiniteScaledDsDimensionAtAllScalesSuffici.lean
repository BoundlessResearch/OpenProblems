/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B139fm-AI474): is finiteness of
the scaled DS dimension at all scales sufficient for realizable-regression PAC learnability?

Source: Attias, Hanneke, Kalavasis, Karbasi and Velegkas, "Optimal Learners for Realizable
Regression: PAC Learning and Online Learning" (arXiv:2307.03848), Conjecture 1 (Section 2.5), with
the scaled pseudo-cube and γ-DS dimension of Definitions 10 and 11. The paper proves finiteness of
the γ-DS dimension is *necessary* for realizable PAC regression and conjectures (verbatim abstract):
"we establish a necessary condition for learnability based on a combinatorial dimension related to
the DS dimension, and conjecture that it may also be sufficient in this context." Conjecture 1
(verbatim): "Let H ⊆ [0,1]^X. If D^DS_γ(H) < ∞ for all γ ∈ (0,1), then H is PAC learnable in the
realizable regression setting."

What `Goal` states: every bounded real-valued class `H ⊆ [0,1]^X` whose scaled DS dimension is
finite at every scale `γ ∈ (0,1)` is realizably PAC learnable.

This statement copies Definition 10 (Scaled Pseudo-Cube) EXACTLY and places no restriction on the
sampling distribution:
* Definition 10 (verbatim). A finite non-empty `P ⊆ [0,1]^d` is a `γ`-pseudo-cube of dimension `d`
  if for every `p ∈ P` and every direction `i ∈ [d]` the hyper-edge
  `e_{i,p} = {q ∈ P : q j = p j for all j ≠ i}` satisfies `|e_{i,p}| > 1` AND
  `|q₁ i - q₂ i| > γ` for all distinct `q₁, q₂ ∈ e_{i,p}` (the absolute loss `ℓ(a,b) = |a-b|`).
  `IsGammaPseudoCube` states `|e| > 1` as "two distinct members exist" (equivalent for a finite set)
  and separation of ALL distinct pairs. This is the paper's definition, NOT the weaker "every point
  has one neighbour at distance ≥ γ" — using the weaker form shrinks the hypothesis of the
  conjecture and weakens `Goal`.
* Definition 11. A tuple `xs : Fin d → X` is `γ`-DS shattered if the projection `H|_{xs}` contains a
  `γ`-pseudo-cube of dimension `d` (`IsGammaDSShattered`); the `γ`-DS dimension is finite when such
  shattered tuples have bounded length (`HasFiniteScaledDSDim`, quantified over `γ ∈ (0,1)`).
* Definition 1 (PAC realizable regression) over ARBITRARY domain distributions: a learner `A` and a
  sample-complexity map `N` work if for every `ε, δ ∈ (0,1)`, every target `h* ∈ H` and every
  probability measure `D` on `X` (NOT only finitely supported ones), drawing `m ≥ N ε δ` points
  i.i.d. from `D` yields, with probability `≥ 1 - δ`, a predictor of expected absolute loss `≤ ε`.

Modelling choices:
* `X` carries a `MeasurableSpace`; `D : Measure X` ranges over all probability measures. The i.i.d.
  sample law is the product measure `Measure.pi (fun _ : Fin m => D)`. The expected absolute loss is
  the lower Lebesgue integral `∫⁻ x, |h x - h* x| ∂D` in `ℝ≥0∞` (loss bounded in `[0,1]`), which is
  defined for every `h` without a separate integrability hypothesis.
* "With probability `≥ 1 - δ`" is encoded as "the (outer) product-measure of the bad set
  `{S : expected loss > ε}` is `≤ δ`". For the admissible classes the paper assumes (so the bad set
  is measurable) this is exactly the paper's guarantee; in general it is the honest, slightly
  stronger reading, since the outer measure dominates the measure.

Nearest site entry: CS-H-AI-0008 is the distinct multiclass-DS-dimension sample-complexity question.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace Boundless.Problems.Curated.ScaledDsDimensionRealizableRegression

open MeasureTheory
open scoped ENNReal

/-- A bounded real-valued hypothesis class `H ⊆ [0,1]^X` on domain `X`. -/
structure BoundedRegClass (X : Type) where
  H : Set (X → ℝ)
  nonempty : H.Nonempty
  bounded : ∀ h ∈ H, ∀ x : X, 0 ≤ h x ∧ h x ≤ 1

/-- Definition 10 (Scaled Pseudo-Cube), verbatim. A finite non-empty `P ⊆ [0,1]^d` is a
`γ`-pseudo-cube of dimension `d` if for every `p ∈ P` and direction `i`, its hyper-edge
`e_{i,p} = {q ∈ P : q j = p j ∀ j ≠ i}` has more than one member and all its distinct members differ
by more than `γ` in coordinate `i`. -/
def IsGammaPseudoCube {d : ℕ} (γ : ℝ) (P : Finset (Fin d → ℝ)) : Prop :=
  P.Nonempty ∧
  ∀ p ∈ P, ∀ i : Fin d,
    (∃ q₁ ∈ P, ∃ q₂ ∈ P,
        (∀ j : Fin d, j ≠ i → q₁ j = p j) ∧ (∀ j : Fin d, j ≠ i → q₂ j = p j) ∧ q₁ ≠ q₂) ∧
    (∀ q₁ ∈ P, ∀ q₂ ∈ P,
        (∀ j : Fin d, j ≠ i → q₁ j = p j) → (∀ j : Fin d, j ≠ i → q₂ j = p j) →
        q₁ ≠ q₂ → γ < |q₁ i - q₂ i|)

/-- Definition 11. `xs : Fin d → X` is `γ`-DS shattered by `C` if the projection `H|_{xs}` contains a
`γ`-pseudo-cube of dimension `d`. -/
def IsGammaDSShattered {X : Type} (C : BoundedRegClass X) (γ : ℝ) (d : ℕ) (xs : Fin d → X) : Prop :=
  ∃ P : Finset (Fin d → ℝ),
    (∀ p ∈ P, ∃ f ∈ C.H, ∀ i : Fin d, f (xs i) = p i) ∧ IsGammaPseudoCube γ P

/-- The class `C` has finite scaled DS dimension at every scale `γ ∈ (0,1)`: the lengths of
`γ`-DS-shattered tuples are bounded. -/
def HasFiniteScaledDSDim {X : Type} (C : BoundedRegClass X) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ Dbd : ℕ, ∀ (d : ℕ) (xs : Fin d → X), IsGammaDSShattered C γ d xs → d ≤ Dbd

/-- A realizable-regression learner: any labelled sample of length `m` yields a predictor. -/
def RegLearner (X : Type) := (m : ℕ) → (Fin m → X × ℝ) → (X → ℝ)

/-- Expected absolute regression loss of `h` against `hStar` under `D`, as a lower Lebesgue integral
in `ℝ≥0∞` (the loss is bounded in `[0,1]`, so this is always defined). -/
noncomputable def expectedAbsLoss {X : Type} [MeasurableSpace X] (D : Measure X)
    (h hStar : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |h x - hStar x| ∂D

/-- Definition 1 (PAC realizable regression) over ARBITRARY domain distributions: there is a learner
`A` and a sample-complexity map `N` such that for all `ε, δ ∈ (0,1)`, every target `hStar ∈ H` and
every probability measure `D` on `X`, drawing `m ≥ N ε δ` i.i.d. points yields expected loss `≤ ε`
with probability `≥ 1 - δ`. -/
def IsRealizablePACLearnable {X : Type} [MeasurableSpace X] (C : BoundedRegClass X) : Prop :=
  ∃ A : RegLearner X, ∃ N : ℝ → ℝ → ℕ,
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (D : Measure X) [IsProbabilityMeasure D],
        ∀ hStar ∈ C.H,
          ∀ m : ℕ, N ε δ ≤ m →
            (Measure.pi (fun _ : Fin m => D))
                {S : Fin m → X |
                  ENNReal.ofReal ε <
                    expectedAbsLoss D (A m (fun i => (S i, hStar (S i)))) hStar}
              ≤ ENNReal.ofReal δ

/-- **Conjecture 1** (Attias, Hanneke, Kalavasis, Karbasi, Velegkas, arXiv:2307.03848): every bounded
class `H ⊆ [0,1]^X` with finite scaled DS dimension at every scale `γ ∈ (0,1)` is realizably PAC
learnable. -/
def Goal : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (C : BoundedRegClass X),
    HasFiniteScaledDSDim C → IsRealizablePACLearnable C

end Boundless.Problems.Curated.ScaledDsDimensionRealizableRegression
