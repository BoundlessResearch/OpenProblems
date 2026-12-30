import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Fair OP-E4. Deterministic versus randomized decisions with exact
selection parity for disjoint or overlapping groups.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0029
open Finset
variable {X G : Type} [Fintype X]

def box (q : X → ℝ) : Prop := ∀ i, q i ∈ Set.Icc (0:ℝ) 1
def hard (q : X → ℝ) : Prop := ∀ i, q i = 0 ∨ q i = 1

def mass (w : X → ℝ) (A : G → X → Bool) (g : G) : ℝ :=
  ∑ i, if A g i then w i else 0

def selected (w : X → ℝ) (A : G → X → Bool) (q : X → ℝ) (g : G) : ℝ :=
  ∑ i, if A g i then w i * q i else 0

def fair (w : X → ℝ) (A : G → X → Bool) (q : X → ℝ) : Prop :=
  box q ∧ ∃ t : ℝ, ∀ g, selected w A q g = t * mass w A g

/-- Unnormalized expected number of mistakes. p is the conditional positive rate. -/
def loss (w p q : X → ℝ) := ∑ i, w i * (p i * (1-q i) + (1-p i)*q i)

def optimal (w p : X → ℝ) (A : G → X → Bool) (q : X → ℝ) : Prop :=
  fair w A q ∧ ∀ r, fair w A r → loss w p q ≤ loss w p r

def localTest [Fintype G] (w p : X → ℝ) (A : G → X → Bool) (q : X → ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ Fintype.card G →
    ∀ r, fair w A r → (∀ i, i ∉ S → r i = q i) → loss w p q ≤ loss w p r

/-- Extremal instances have unit weights and binary labels. The switch
is true for a common intersection and false for a partition. -/
def witness (G X : Type) [Fintype X] (shared : Bool) (m : ℕ) (b : ℝ) : Prop :=
  ∃ (A : G → X → Bool) (p q : X → ℝ),
    Function.Injective A ∧ (∀ i, ∃ g, A g i = true) ∧
    (∀ g, (m:ℝ) < mass (fun _ => 1) A g) ∧
    (if shared then ∃ i, ∀ g, A g i = true
     else ∀ i g h, A g i = true → A h i = true → g = h) ∧
    hard p ∧ fair (fun _ => 1) A q ∧
    ∀ r, hard r → fair (fun _ => 1) A r →
      loss (fun _ => 1) p q + b * (Fintype.card X:ℝ) < loss (fun _ => 1) p r

def OpenProblem : Prop :=
  (∀ (X G : Type) [Fintype X] [Fintype G] [Nonempty G]
     (w p : X → ℝ) (A : G → X → Bool),
     (∀ i, 0 < w i) → box p → (∀ g, 0 < mass w A g) →
     (∃ q, optimal w p A q ∧ ∃ S : Finset X, S.card < Fintype.card G ∧
        ∀ i, i ∉ S → q i = 0 ∨ q i = 1) ∧
     (∀ q, fair w A q → (optimal w p A q ↔ localTest w p A q)) ∧
     (∀ q, fair w A q → ∃ r, hard r ∧ fair w A r ∧
       loss w p r < loss w p q + (∑ i, w i)/2)) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ shared : Bool, ∀ m : ℕ, ∀ b : ℝ, b < 1/2 →
     ∃ (X G : Type) (fx : Fintype X) (fg : Fintype G), @Fintype.card G fg = k ∧
       @witness G X fx shared m b)

end Boundless.Curated.CS_J_FAIR_0029
