import Init

/-!
CS-H-CI-0099 (LLM-1). Noisy paired diagnostics for causal question answering.
Bin Huang (@benny108), assisted by OpenAI Codex. Model and sources in README.md.
-/
namespace Boundless.Curated.CS_H_CI_0099

inductive Skill where
  | knowledge | reasoning | prior
  deriving DecidableEq
open Skill

structure State where
  k : Bool
  r : Bool
  p : Bool
  deriving DecidableEq

def read (s : State) : Skill → Bool
  | knowledge => s.k
  | reasoning => s.r
  | prior => s.p

def setBit (s : State) (c : Skill) (v : Bool) : State :=
  match c with
  | knowledge => {s with k := v}
  | reasoning => {s with r := v}
  | prior => {s with p := v}

def sum8 (f : State → Rat) :=
  f ⟨false,false,false⟩ + f ⟨false,false,true⟩ +
  f ⟨false,true,false⟩ + f ⟨false,true,true⟩ +
  f ⟨true,false,false⟩ + f ⟨true,false,true⟩ +
  f ⟨true,true,false⟩ + f ⟨true,true,true⟩

def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def close (d x y : Rat) := x-y ≤ d ∧ y-x ≤ d

/-- A common latent state on a causal QA trial. The two probes for each
skill can have different unknown false-positive and true-positive rates. -/
structure Model where
  mass : State → Rat
  probe : Skill → Bool → Bool → Rat
  correct : State → Rat

def valid (a g : Rat) (m : Model) :=
  sum8 m.mass = 1 ∧ (∀ s, a ≤ m.mass s) ∧ (∀ s, unit (m.correct s)) ∧
  (∀ c j v, unit (m.probe c j v)) ∧
  ∀ c j, m.probe c j false + g ≤ m.probe c j true

/-- None omits a binary readout. Some t uses the observed bit minus t. -/
abbrev Test := Skill → Bool → Option Rat
def allowed (T : Test) :=
  ∀ c j t, T c j = some t → unit t
def factor (x : Rat) : Option Rat → Rat
  | none => 1
  | some t => x-t

def pair (m : Model) (s : State) (T : Test) (c : Skill) :=
  factor (m.probe c false (read s c)) (T c false) *
  factor (m.probe c true (read s c)) (T c true)

/-- Mixed moments of the six observable probes, with or without the
correctness indicator. Conditional independence gives this product. -/
def moment (m : Model) (T : Test) (withAnswer : Bool) :=
  sum8 fun s => m.mass s * pair m s T knowledge * pair m s T reasoning *
    pair m s T prior * (if withAnswer then m.correct s else 1)

def agree (d : Rat) (m l : Model) :=
  ∀ T, allowed T → ∀ b, close d (moment m T b) (moment l T b)

def contribution (m : Model) (c : Skill) (s : State) :=
  m.correct (setBit s c true) - m.correct (setBit s c false)

/-- Stability of the full response surface and all twelve conditional
contributions, and necessity of the second probe for each named skill. -/
def OpenProblem : Prop :=
  (∀ (a g d : Rat), unit a → 0<a → unit g → 0<g → 0≤d →
    ∀ m l, valid a g m → valid a g l → agree d m l →
      (∀ s, close (16*d/(a^4*g^6)) (m.correct s) (l.correct s)) ∧
      (∀ c s, close (32*d/(a^4*g^6)) (contribution m c s) (contribution l c s))) ∧
  (∀ c : Skill, ∃ m l : Model, valid (1/8) (1/2) m ∧ valid (1/8) (1/2) l ∧
    (∀ T, allowed T → T c true = none → ∀ b, moment m T b = moment l T b) ∧
    ∀ s, contribution m c s = 1 ∧ contribution l c s = 1/2)

end Boundless.Curated.CS_H_CI_0099
