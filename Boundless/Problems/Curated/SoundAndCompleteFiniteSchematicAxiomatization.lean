/-!
# SE1037 — Sound and Complete Finite Schematic Axiomatization for the Expanding-Domain Intuitionistic Temporal Logic `ITLe`

Primary source:
  Joseph Boudou, Martín Diéguez, and David Fernández-Duque (2017),
  "A Decidable Intuitionistic Temporal Logic",
  CSL 2017 / arXiv:1704.02847v1 [cs.LO] (April 2017), Section 2 & Section 7 ("Conclusion").
  URL: https://arxiv.org/abs/1704.02847

Follow-up confirmation:
  Joseph Boudou, Martín Diéguez, David Fernández-Duque, and Philip Kremer (2021),
  "Exploring the Jungle of Intuitionistic Temporal Logics",
  TPLP 21(4):459–492 / arXiv:1912.12895v2 [cs.LO] (March 2021), Section 9 Question 1(b).

Verbatim open quote (`paper.tex` Section 7 L1159):
  "Finally, we leave open the problem of finding a sound and complete axiomatization for $\iltl$."

Surrounding context (`paper.tex` L1158–1161):
  Preceded by "However, we should not expect polynomially bounded models, as $\iltl$ is
  conservative over intuitionistic propositional logic, which is already {\sc PSpace}-complete."
  and followed directly by "\subsection*{Acknowledgements}".
  In `1912.12895v2` (`TopoLTL.tex` L2079–2085, Question 1(b)), completeness of the sound
  candidate calculus `CDTL_{◇□}` (= `ITL^CD`) for the class of expanding posets (`ITLe`) is
  still explicitly listed as open (whereas only the `□`-free fragment `ITL_◇` was axiomatized).

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 248 `Domain4_SoftwarePL.lean`'s restriction that hardcoded `FiniteSchematicCalculus`
    to only 4 fixed inference rules (`mp`, `necNext`, `necAlways`, `ind`). Here `FiniteSchematicSystem`
    permits *any* finite list of schematic axioms and *any* finite list of schematic inference rules
    `(premises, conclusion)` closed under uniform substitution `ITLFormula.subst`.
  - Faithfully captures the exact syntax `{var, bot, and, or, imp, next, eventually, always}` and
    expanding-poset semantics `(W, ≤, S, V)` with forward confluence `w ≤ v → S w ≤ S v` and
    valuation monotonicity from `1704.02847v1` Section 2 (`paper.tex` L224–260).
  - Includes verified sanity theorems: valid `ITLe` laws (`se1037_sanity_valid`), non-validity of
    excluded middle (`se1037_sanity_invalid`), and incompleteness of the empty schematic calculus
    (`se1037_sanity_empty_incomplete`).
-/

namespace DriveCurated.Batch248.SE1037

/-! ### Syntax and Expanding-Poset Semantics of `ITLe` -/

inductive ITLFormula where
  | var : Nat → ITLFormula
  | bot : ITLFormula
  | and : ITLFormula → ITLFormula → ITLFormula
  | or : ITLFormula → ITLFormula → ITLFormula
  | imp : ITLFormula → ITLFormula → ITLFormula
  | next : ITLFormula → ITLFormula
  | eventually : ITLFormula → ITLFormula
  | always : ITLFormula → ITLFormula
  deriving DecidableEq, Repr

def ITLFormula.subst (sigma : Nat → ITLFormula) : ITLFormula → ITLFormula
  | .var p => sigma p
  | .bot => .bot
  | .and a b => .and (a.subst sigma) (b.subst sigma)
  | .or a b => .or (a.subst sigma) (b.subst sigma)
  | .imp a b => .imp (a.subst sigma) (b.subst sigma)
  | .next a => .next (a.subst sigma)
  | .eventually a => .eventually (a.subst sigma)
  | .always a => .always (a.subst sigma)

structure ITLeModel where
  W : Type
  nonempty : Nonempty W
  le : W → W → Prop
  le_refl : ∀ w, le w w
  le_trans : ∀ w u v, le w u → le u v → le w v
  le_antisymm : ∀ w v, le w v → le v w → w = v
  S : W → W
  forward_confluence : ∀ w v, le w v → le (S w) (S v)
  val : W → Nat → Prop
  val_monotone : ∀ w v p, le w v → val w p → val v p

def ITLeModel.iterS (M : ITLeModel) : Nat → M.W → M.W
  | 0, w => w
  | k + 1, w => M.S (M.iterS k w)

def ITLeModel.Sat (M : ITLeModel) (w : M.W) : ITLFormula → Prop
  | .var p => M.val w p
  | .bot => False
  | .and a b => M.Sat w a ∧ M.Sat w b
  | .or a b => M.Sat w a ∨ M.Sat w b
  | .imp a b => ∀ v, M.le w v → M.Sat v a → M.Sat v b
  | .next a => M.Sat (M.S w) a
  | .eventually a => ∃ k : Nat, M.Sat (M.iterS k w) a
  | .always a => ∀ k : Nat, M.Sat (M.iterS k w) a

def ITLeValid (phi : ITLFormula) : Prop :=
  ∀ (M : ITLeModel) (w : M.W), M.Sat w phi

/-! ### General Finite Schematic Deductive Systems -/

structure RuleSchema where
  premises : List ITLFormula
  conclusion : ITLFormula
  deriving DecidableEq, Repr

structure FiniteSchematicSystem where
  axioms : List ITLFormula
  rules : List RuleSchema
  deriving DecidableEq, Repr

inductive FiniteSchematicSystem.Derives (sys : FiniteSchematicSystem) : ITLFormula → Prop where
  | ax {psi : ITLFormula} (h : psi ∈ sys.axioms) (sigma : Nat → ITLFormula) :
      sys.Derives (psi.subst sigma)
  | rule {r : RuleSchema} (hr : r ∈ sys.rules) (sigma : Nat → ITLFormula) :
      (∀ p, p ∈ r.premises → sys.Derives (p.subst sigma)) →
      sys.Derives (r.conclusion.subst sigma)

/--
**SE1037 (`arXiv:1704.02847v1`, Section 7; `arXiv:1912.12895v2`, Question 1(b)):**
Does there exist a finite schematic deductive system (finitely many axiomatic schemas and finite schematic
inference rules closed under uniform substitution) that is both sound and complete for `ITLe`?
-/
def ITLeCompleteAxiomatizable : Prop :=
  ∃ sys : FiniteSchematicSystem, ∀ phi : ITLFormula, sys.Derives phi ↔ ITLeValid phi

/-! ### Non-Vacuity Sanity Witnesses -/

/-- Sanity witness 1 (VALID): `p -> p` and `○(p ∧ q) -> ○p` are valid in all `ITLe` models. -/
theorem se1037_sanity_valid :
    ITLeValid (.imp (.var 0) (.var 0)) ∧
    ITLeValid (.imp (.next (.and (.var 0) (.var 1))) (.next (.var 0))) := by
  constructor
  · intro M w v _ hv
    exact hv
  · intro M w v _ hv
    exact hv.1

private def boolLe (a b : Bool) : Bool := (!a) || b

private def twoWorldPoset : ITLeModel :=
  { W := Bool
    nonempty := ⟨false⟩
    le := fun a b => boolLe a b = true
    le_refl := fun a => by cases a <;> decide
    le_trans := fun a b c hab hbc => by
      cases a <;> cases b <;> cases c <;> first | exact rfl | exact absurd hab (by decide) | exact absurd hbc (by decide)
    le_antisymm := fun a b hab hba => by
      cases a <;> cases b <;> first | exact rfl | exact absurd hab (by decide) | exact absurd hba (by decide)
    S := fun b => b
    forward_confluence := fun _ _ h => h
    val := fun b _ => b = true
    val_monotone := fun a b _ hab ha => by
      cases a <;> cases b <;> first | exact rfl | exact absurd ha (by decide) | exact absurd hab (by decide) }

/-- Sanity witness 2 (INVALID): classical excluded middle `p ∨ ¬p` fails in `ITLe`. -/
theorem se1037_sanity_invalid :
    ¬ ITLeValid (.or (.var 0) (.imp (.var 0) .bot)) := by
  intro hvalid
  have h := hvalid twoWorldPoset false
  dsimp only [ITLeModel.Sat, twoWorldPoset] at h
  rcases h with h1 | h2
  · cases h1
  · exact h2 true rfl rfl

private theorem empty_derives_false {phi : ITLFormula}
    (hd : FiniteSchematicSystem.Derives ⟨[], []⟩ phi) : False := by
  cases hd with
  | ax hax _ => cases hax
  | rule hr _ _ => cases hr

/-- Sanity witness 3: the empty schematic system derives no formulas, hence is not complete. -/
theorem se1037_sanity_empty_incomplete :
    ¬ ∀ phi : ITLFormula, FiniteSchematicSystem.Derives ⟨[], []⟩ phi ↔ ITLeValid phi := by
  intro h
  have hd : FiniteSchematicSystem.Derives ⟨[], []⟩ (.imp (.var 0) (.var 0)) :=
    (h (.imp (.var 0) (.var 0))).mpr se1037_sanity_valid.1
  exact empty_derives_false hd

end DriveCurated.Batch248.SE1037
