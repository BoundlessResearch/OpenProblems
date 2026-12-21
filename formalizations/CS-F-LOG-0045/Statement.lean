import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
Open Problem CS-F-LOG-0045:
Is the first-order theory of the Laurent series field F_p((t)) decidable?

Primary sources:
- Victor Lisinski,
  "Decidability of positive characteristic tame Hahn fields in L_t",
  arXiv:2108.04132.
- Sylvy Anscombe and Arno Fehm,
  "The existential theory of equicharacteristic henselian valued fields",
  arXiv:1501.04522.

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_LOG_0045

/-- First-order terms in the language of rings `{0, 1, +, -, *}` with de Bruijn
variable indices `ℕ`. -/
inductive RingTerm where
  | var : ℕ → RingTerm
  | zero : RingTerm
  | one : RingTerm
  | add : RingTerm → RingTerm → RingTerm
  | neg : RingTerm → RingTerm
  | mul : RingTerm → RingTerm → RingTerm
  deriving DecidableEq

/-- First-order formulas in the language of rings with de Bruijn indices `ℕ`. -/
inductive RingFormula where
  | eq : RingTerm → RingTerm → RingFormula
  | not : RingFormula → RingFormula
  | imp : RingFormula → RingFormula → RingFormula
  | exists_ : RingFormula → RingFormula
  deriving DecidableEq

/-- A ring term has all variable indices strictly below `depth`. -/
def BoundedTerm (depth : ℕ) : RingTerm → Prop
  | RingTerm.var i => i < depth
  | RingTerm.zero => True
  | RingTerm.one => True
  | RingTerm.add s t => BoundedTerm depth s ∧ BoundedTerm depth t
  | RingTerm.neg s => BoundedTerm depth s
  | RingTerm.mul s t => BoundedTerm depth s ∧ BoundedTerm depth t

/-- A ring formula has all free variable indices strictly below `depth`. -/
def BoundedFormula : ℕ → RingFormula → Prop
  | depth, RingFormula.eq s t => BoundedTerm depth s ∧ BoundedTerm depth t
  | depth, RingFormula.not φ => BoundedFormula depth φ
  | depth, RingFormula.imp φ ψ => BoundedFormula depth φ ∧ BoundedFormula depth ψ
  | depth, RingFormula.exists_ φ => BoundedFormula (depth + 1) φ

/-- A closed first-order ring sentence has no free variables (`depth = 0`). -/
def IsSentence (φ : RingFormula) : Prop :=
  BoundedFormula 0 φ

/-- Prepend a newly bound element of `R` to a de Bruijn variable assignment. -/
def extendEnv {R : Type*} (a : R) (env : ℕ → R) : ℕ → R
  | 0 => a
  | k + 1 => env k

/-- Evaluation of a ring term in a ring `R` under assignment `env`. -/
noncomputable def evalTerm {R : Type*} [Ring R] (env : ℕ → R) : RingTerm → R
  | RingTerm.var i => env i
  | RingTerm.zero => 0
  | RingTerm.one => 1
  | RingTerm.add s t => evalTerm env s + evalTerm env t
  | RingTerm.neg s => -evalTerm env s
  | RingTerm.mul s t => evalTerm env s * evalTerm env t

/-- Exact Tarski satisfaction of a first-order ring formula in `R`. -/
def HoldsIn {R : Type*} [Ring R] (env : ℕ → R) : RingFormula → Prop
  | RingFormula.eq s t => evalTerm env s = evalTerm env t
  | RingFormula.not φ => ¬ HoldsIn env φ
  | RingFormula.imp φ ψ => HoldsIn env φ → HoldsIn env ψ
  | RingFormula.exists_ φ => ∃ a : R, HoldsIn (extendEnv a env) φ

/-- Explicit injective Gödel numbering of ring terms into `ℕ`. -/
def encodeTerm : RingTerm → ℕ
  | RingTerm.var i => Nat.pair 0 i
  | RingTerm.zero => Nat.pair 1 0
  | RingTerm.one => Nat.pair 2 0
  | RingTerm.add s t => Nat.pair 3 (Nat.pair (encodeTerm s) (encodeTerm t))
  | RingTerm.neg s => Nat.pair 4 (encodeTerm s)
  | RingTerm.mul s t => Nat.pair 5 (Nat.pair (encodeTerm s) (encodeTerm t))

/-- Explicit injective Gödel numbering of ring formulas into `ℕ`. -/
def encodeFormula : RingFormula → ℕ
  | RingFormula.eq s t => Nat.pair 0 (Nat.pair (encodeTerm s) (encodeTerm t))
  | RingFormula.not φ => Nat.pair 1 (encodeFormula φ)
  | RingFormula.imp φ ψ => Nat.pair 2 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | RingFormula.exists_ φ => Nat.pair 3 (encodeFormula φ)

/-- Open Problem CS-F-LOG-0045: For every prime `p`, is the complete first-order
theory of the formal Laurent series field `𝔽_p((t))` in the language of rings
algorithmically decidable? -/
def OpenProblem : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∃ decide : ℕ → Bool,
      Computable decide ∧
      ∀ φ : RingFormula, IsSentence φ →
        (decide (encodeFormula φ) = true ↔
          HoldsIn (R := LaurentSeries (ZMod p)) (fun _ => 0) φ)

end Boundless.Curated.CS_F_LOG_0045
