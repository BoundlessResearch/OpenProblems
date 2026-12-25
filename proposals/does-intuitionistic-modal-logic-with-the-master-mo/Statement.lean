/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B166db-SE789): does
intuitionistic modal logic with the master modality (IM) have Craig interpolation?

Source: L. Zenger, "Intuitionistic Dynamic Logic" (arXiv:2607.13528, 15 Jul 2026), Question 2:
"Does IM have Craig/uniform/Lyndon interpolation?" Here IM is intuitionistic propositional logic
extended with a box modality and a "master" modality interpreted as the reflexive–transitive
closure of the modal accessibility relation. The question is posed as open; Studer and coauthors
showed that classical common-knowledge logics (whose common-knowledge modality is the analogous
reflexive–transitive closure) lack interpolation, which makes the intuitionistic case genuinely in
doubt.

What `Goal` states (Craig interpolation for IM): for all formulas `φ, ψ`, if `φ → ψ` is IM-valid,
then there is an interpolant `θ` whose propositional variables are among those common to `φ` and
`ψ`, with `φ → θ` and `θ → ψ` both IM-valid. Validity is semantic: forcing at every world of every
intuitionistic Kripke model for IM.

Modelling choices:
* An `IMModel` is an intuitionistic Kripke model: a preorder `(W, ≤)` (the intuitionistic
  accessibility) with a modal relation `R` satisfying the compatibility (zig-zag) condition
  `R ∘ ≤ ⊆ ≤ ∘ R`, and a persistent valuation. `box φ` forces `φ` at all `R`-successors (through
  `≤`); `master φ` forces `φ` at all worlds reachable in `0`-or-more `R`-steps
  (`Relation.ReflTransGen R`), i.e. the master modality is the reflexive–transitive closure.
* `imVars` collects the propositional variables of a formula; the interpolant's variables must lie
  in `imVars φ ∩ imVars ψ`, the standard Craig (shared-variable) condition.
* CAVEAT: this formalises **Craig** interpolation only. Question 2 of the source also asks about the
  **uniform** and **Lyndon** interpolation variants, which are not captured by `Goal`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

namespace Boundless.Problems.Curated.IMCraigInterpolation

/-- Formulas of intuitionistic modal logic with the master modality (IM) over propositional
    variables indexed by `ℕ`. -/
inductive IMFormula where
  | bot : IMFormula
  | var (p : Nat) : IMFormula
  | conj (φ ψ : IMFormula) : IMFormula
  | disj (φ ψ : IMFormula) : IMFormula
  | imp (φ ψ : IMFormula) : IMFormula
  | box (φ : IMFormula) : IMFormula
  | master (φ : IMFormula) : IMFormula
  deriving DecidableEq

/-- Propositional variables occurring in a formula. -/
def imVars : IMFormula → Finset Nat
  | .bot => ∅
  | .var p => {p}
  | .conj φ ψ => imVars φ ∪ imVars ψ
  | .disj φ ψ => imVars φ ∪ imVars ψ
  | .imp φ ψ => imVars φ ∪ imVars ψ
  | .box φ => imVars φ
  | .master φ => imVars φ

/-- Intuitionistic Kripke model for IM: a preorder `(W, le)` (intuitionistic accessibility) with a
    modal accessibility relation `R` compatible with `le` (`R ∘ le ⊆ le ∘ R`) and a persistent
    valuation `val`. -/
structure IMModel where
  W : Type
  le : W → W → Prop
  hRefl : ∀ w, le w w
  hTrans : ∀ w₁ w₂ w₃, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  R : W → W → Prop
  hCompat : ∀ w₁ w₂ v₁, le w₁ w₂ → R w₂ v₁ → ∃ v₂, R w₁ v₂ ∧ le v₂ v₁
  val : W → Nat → Prop
  hPersist : ∀ w₁ w₂ p, le w₁ w₂ → val w₁ p → val w₂ p

/-- Kripke forcing `M, w ⊩ φ` for IM; `master φ` forces `φ` at every world reached in `0`-or-more
    `R`-steps (through `≤`). -/
def imForces (M : IMModel) : M.W → IMFormula → Prop
  | _, .bot => False
  | w, .var p => M.val w p
  | w, .conj φ ψ => imForces M w φ ∧ imForces M w ψ
  | w, .disj φ ψ => imForces M w φ ∨ imForces M w ψ
  | w, .imp φ ψ => ∀ w', M.le w w' → imForces M w' φ → imForces M w' ψ
  | w, .box φ => ∀ w' v, M.le w w' → M.R w' v → imForces M v φ
  | w, .master φ => ∀ w' v, M.le w w' → Relation.ReflTransGen M.R w' v → imForces M v φ

/-- Validity in IM: `φ` is forced at every world of every `IMModel`. -/
def IMValid (φ : IMFormula) : Prop :=
  ∀ (M : IMModel) (w : M.W), imForces M w φ

/--
**SE789 (Frontier 2026 — Zenger, 15 Jul 2026, arXiv:2607.13528, Question 2)**:
Does IM have Craig interpolation? Whenever `φ → ψ` is IM-valid, is there an interpolant `θ` using
only variables common to `φ` and `ψ` such that `φ → θ` and `θ → ψ` are both IM-valid?

(Caveat: the source's Question 2 also asks the uniform and Lyndon interpolation variants; `Goal`
formalises Craig interpolation only.)
-/
def Goal : Prop :=
  ∀ φ ψ : IMFormula, IMValid (.imp φ ψ) →
    ∃ θ : IMFormula,
      imVars θ ⊆ imVars φ ∩ imVars ψ ∧
      IMValid (.imp φ θ) ∧
      IMValid (.imp θ ψ)

end Boundless.Problems.Curated.IMCraigInterpolation
