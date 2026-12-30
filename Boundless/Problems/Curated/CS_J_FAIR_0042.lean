import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Fair OP-B5. Pointwise simultaneous satisfaction for seven binary
classification criteria. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0042

inductive Rule where
  | D | A | E | F | P | N | T
  deriving DecidableEq
open Rule

-- Within-group probabilities in the order TP, FP, FN, TN.
structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def valid (p : ℝ) (x : Table) : Prop :=
  0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ x.a + x.c = p ∧ x.b + x.d = 1-p

def skill (x : Table) : Prop := x.b*x.c < x.a*x.d

-- Cross products express equality of ratios with positive denominators.
def agrees (x y : Table) : Rule → Prop
  | D => x.a+x.b = y.a+y.b
  | A => x.a+x.d = y.a+y.d
  | E => x.a*y.c = y.a*x.c
  | F => x.b*y.d = y.b*x.d
  | P => x.a*y.b = y.a*x.b
  | N => x.c*y.d = y.c*x.d
  | T => x.b*y.c = y.b*x.c

variable {G : Type}

def possible (p : G → ℝ) (informative : Bool) (S : Finset Rule) : Prop :=
  ∃ x : G → Table, (∀ i, valid (p i) (x i)) ∧
    (informative = true → ∀ i, skill (x i)) ∧
    ∀ i j r, r ∈ S → agrees (x i) (x j) r

def covered (S : Finset Rule) : Prop :=
  S ⊆ {D,A,E} ∨ S ⊆ {D,A,F} ∨ S ⊆ {A,E,F} ∨ S ⊆ {A,P,N} ∨
  S ⊆ {E,P,T} ∨ S ⊆ {F,N,T} ∨ S ⊆ {D,P} ∨ S ⊆ {D,N} ∨
  S ⊆ {D,T} ∨ S ⊆ {A,T} ∨ S ⊆ {E,N} ∨ S ⊆ {F,P}

def OpenProblem : Prop :=
  ∀ (G : Type) [Fintype G], 2 ≤ Fintype.card G →
    ∀ p : G → ℝ, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) →
    ∀ informative : Bool, ∀ S : Finset Rule,
      possible p informative S ↔
        (∀ i j, p i = p j) ∨ covered S ∨ (informative = false ∧ S ⊆ {D,A,E,F})

end Boundless.Curated.CS_J_FAIR_0042
