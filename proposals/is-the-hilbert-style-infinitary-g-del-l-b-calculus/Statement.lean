/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B138db-SE708): is the
Hilbert-style infinitary Gödel–Löb calculus HGL_ω₁ complete for transitive conversely
well-founded Kripke models?

Source: Mojtahedi, Pakhomov and Soldà, "Infinitary provability logic" (arXiv:2609.24795v1,
Sep 2026), Question 3.3: "Is the Hilbert-style system HGL_ω₁ complete for conversely
well-founded transitive Kripke models?" They prove HK_ω₁ and HK4_ω₁ complete for all resp.
transitive Kripke frames, the non-well-founded deep-inference system SGL^∞_ω₁ sound and complete
for transitive conversely well-founded frames, and HGL_ω₁ only sound for them.

What `Goal` states: every infinitary modal formula valid in all transitive, conversely
well-founded Kripke models is provable in HGL_ω₁.

Formalisation choices:
* Formulas: atoms `p ∈ ℕ`, implication, negation, box, and countable conjunctions/disjunctions.
  A nonempty countable set is given as a family `ℕ → Formula` (repetitions allowed); the empty
  conjunction and disjunction are `top` and `bot`. Formulas are well-founded trees (`inductive`),
  so they have countable rank, i.e. the language L_ω₁ of the source.
* HGL_ω₁: the infinitary classical calculus HCL_ω₁ of the source (axioms 1–6, modus ponens and
  the infinitary rules for conjunction/disjunction, plus `top`/`bot`), with necessitation,
  Barcan's formula `⋀ □X → □⋀X`, K, 4 and Löb. Provability is an inductive predicate, so proofs
  are well-founded, possibly infinitely branching trees.
* Kripke models `(W, R, V)` with `W : Type` (universe 0); transitivity and converse
  well-foundedness (no infinite chain `w₀ R w₁ R w₂ …`). Restricting to universe 0 loses nothing
  for completeness questions of this kind but is a modelling choice.
* The source is freshly posed (Sep 2026) and single-source.
-/
import Mathlib.Order.WellFounded

namespace Boundless.Problems.Curated.InfinitaryGlHilbertCompleteness

/-- Infinitary modal formulas with countable conjunctions and disjunctions. -/
inductive Formula where
  | atom (p : Nat)
  | top
  | bot
  | bigAnd (X : Nat → Formula)
  | bigOr (X : Nat → Formula)
  | imp (A B : Formula)
  | neg (A : Formula)
  | box (A : Formula)

/-- Provability in HGL_ω₁ (HCL_ω₁ plus necessitation, Barcan, K, 4 and Löb). -/
inductive Provable : Formula → Prop where
  | ax1 (A B : Formula) : Provable (.imp A (.imp B A))
  | ax2 (A B : Formula) : Provable (.imp (.imp A (.imp A B)) (.imp A B))
  | ax3 (A B C : Formula) : Provable (.imp (.imp A B) (.imp (.imp B C) (.imp A C)))
  | ax4 (A B : Formula) : Provable (.imp (.imp A B) (.imp (.neg B) (.neg A)))
  | ax5 (A : Formula) : Provable (.imp A (.neg (.neg A)))
  | ax6 (A : Formula) : Provable (.imp (.neg (.neg A)) A)
  | mp {A B : Formula} : Provable A → Provable (.imp A B) → Provable B
  | topIntro (A : Formula) : Provable (.imp A .top)
  | botElim (B : Formula) : Provable (.imp .bot B)
  | bigAndElim (X : Nat → Formula) (n : Nat) : Provable (.imp (.bigAnd X) (X n))
  | bigOrIntro (X : Nat → Formula) (n : Nat) : Provable (.imp (X n) (.bigOr X))
  | bigAndIntro (A : Formula) (X : Nat → Formula) :
      (∀ n, Provable (.imp A (X n))) → Provable (.imp A (.bigAnd X))
  | bigOrElim (X : Nat → Formula) (B : Formula) :
      (∀ n, Provable (.imp (X n) B)) → Provable (.imp (.bigOr X) B)
  | nec {A : Formula} : Provable A → Provable (.box A)
  | barcan (X : Nat → Formula) :
      Provable (.imp (.bigAnd fun n => .box (X n)) (.box (.bigAnd X)))
  | axK (A B : Formula) : Provable (.imp (.box (.imp A B)) (.imp (.box A) (.box B)))
  | ax4Modal (A : Formula) : Provable (.imp (.box A) (.box (.box A)))
  | loeb (A : Formula) : Provable (.imp (.box (.imp (.box A) A)) (.box A))

/-- A Kripke model. -/
structure KripkeModel where
  W : Type
  R : W → W → Prop
  V : W → Nat → Prop

/-- Truth at a world. -/
def Sat (M : KripkeModel) (w : M.W) : Formula → Prop
  | .atom p => M.V w p
  | .top => True
  | .bot => False
  | .bigAnd X => ∀ n, Sat M w (X n)
  | .bigOr X => ∃ n, Sat M w (X n)
  | .imp A B => Sat M w A → Sat M w B
  | .neg A => ¬ Sat M w A
  | .box A => ∀ u, M.R w u → Sat M u A

/-- Valid in every transitive, conversely well-founded Kripke model. -/
def ValidGL (A : Formula) : Prop :=
  ∀ M : KripkeModel, (∀ x y z, M.R x y → M.R y z → M.R x z) →
    WellFounded (fun y x : M.W => M.R x y) → ∀ w, Sat M w A

/-- Question 3.3: HGL_ω₁ is complete for transitive conversely well-founded Kripke models. -/
def Goal : Prop := ∀ A : Formula, ValidGL A → Provable A

end Boundless.Problems.Curated.InfinitaryGlHilbertCompleteness
