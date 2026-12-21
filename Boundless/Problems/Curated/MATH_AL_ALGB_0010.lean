import Mathlib.GroupTheory.Nilpotent

/-!
Open Problem MATH-AL-ALGB-0010:
Wilson's conjecture: is every locally nilpotent countably categorical group
nilpotent?

Primary sources:
- Christian d'Elbée,
  "Lie methods for countably categorical Engel groups: the Wilson conjecture
  for 4-Engel 5-groups", arXiv:2608.15664 (2026).
- Christian d'Elbée,
  "Wilson conjecture for omega-categorical Lie algebras, the case 3-Engel
  characteristic 5", arXiv:2411.00669 (2024).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.MATH_AL_ALGB_0010

/-- First-order terms in the language of groups `{1, *, ⁻¹}` with de Bruijn
variable indices `ℕ`. -/
inductive GroupTerm where
  | var : ℕ → GroupTerm
  | one : GroupTerm
  | mul : GroupTerm → GroupTerm → GroupTerm
  | inv : GroupTerm → GroupTerm
  deriving DecidableEq

/-- First-order formulas in the language of groups with de Bruijn indices `ℕ`. -/
inductive GroupFormula where
  | eq : GroupTerm → GroupTerm → GroupFormula
  | not : GroupFormula → GroupFormula
  | imp : GroupFormula → GroupFormula → GroupFormula
  | exists_ : GroupFormula → GroupFormula
  deriving DecidableEq

/-- A group term has all variable indices strictly below `depth`. -/
def BoundedTerm (depth : ℕ) : GroupTerm → Prop
  | GroupTerm.var i => i < depth
  | GroupTerm.one => True
  | GroupTerm.mul s t => BoundedTerm depth s ∧ BoundedTerm depth t
  | GroupTerm.inv s => BoundedTerm depth s

/-- A group formula has all free variable indices strictly below `depth`. -/
def BoundedFormula : ℕ → GroupFormula → Prop
  | depth, GroupFormula.eq s t => BoundedTerm depth s ∧ BoundedTerm depth t
  | depth, GroupFormula.not φ => BoundedFormula depth φ
  | depth, GroupFormula.imp φ ψ => BoundedFormula depth φ ∧ BoundedFormula depth ψ
  | depth, GroupFormula.exists_ φ => BoundedFormula (depth + 1) φ

/-- A closed first-order sentence in the language of groups (`depth = 0`). -/
def IsSentence (φ : GroupFormula) : Prop :=
  BoundedFormula 0 φ

/-- Prepend a newly bound group element to a de Bruijn variable assignment. -/
def extendEnv {G : Type} (a : G) (env : ℕ → G) : ℕ → G
  | 0 => a
  | k + 1 => env k

/-- Evaluation of a group term in a group `G` under assignment `env`. -/
def evalTerm {G : Type} [Group G] (env : ℕ → G) : GroupTerm → G
  | GroupTerm.var i => env i
  | GroupTerm.one => 1
  | GroupTerm.mul s t => evalTerm env s * evalTerm env t
  | GroupTerm.inv s => (evalTerm env s)⁻¹

/-- Exact Tarski satisfaction of a first-order group formula in `G`. -/
def HoldsIn (G : Type) [Group G] (env : ℕ → G) : GroupFormula → Prop
  | GroupFormula.eq s t => evalTerm env s = evalTerm env t
  | GroupFormula.not φ => ¬ HoldsIn G env φ
  | GroupFormula.imp φ ψ => HoldsIn G env φ → HoldsIn G env ψ
  | GroupFormula.exists_ φ => ∃ a : G, HoldsIn G (extendEnv a env) φ

/-- Two groups are elementarily equivalent if they satisfy the same closed
first-order sentences in the language of groups. -/
def ElemEquiv (G H : Type) [Group G] [Group H] : Prop :=
  ∀ φ : GroupFormula, IsSentence φ →
    (HoldsIn G (fun _ => 1) φ ↔ HoldsIn H (fun _ => 1) φ)

/-- A countable group `G` is countably categorical (`ω`-categorical) if every
countable group elementarily equivalent to `G` is isomorphic to `G`. -/
def IsOmegaCategorical (G : Type) [Group G] [Countable G] : Prop :=
  ∀ (H : Type) [Group H] [Countable H],
    ElemEquiv G H → Nonempty (G ≃* H)

/-- A group `G` is locally nilpotent if every finitely generated subgroup of `G`
is nilpotent. -/
def IsLocallyNilpotent (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, Group.IsNilpotent (Subgroup.closure (S : Set G))

/-- Open Problem MATH-AL-ALGB-0010 (Wilson's conjecture):
Every locally nilpotent countably categorical group is nilpotent. -/
def OpenProblem : Prop :=
  ∀ (G : Type) [Group G] [Countable G],
    IsOmegaCategorical G →
    IsLocallyNilpotent G →
    Group.IsNilpotent G

end Boundless.Curated.MATH_AL_ALGB_0010
