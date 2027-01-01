import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace Boundless.Curated.CS_H_CI_0005
namespace Orientation
noncomputable section
variable {V D : Type} [Fintype V] [Fintype D] {n : ℕ}
def acyclic (G : V → V → Prop) :=
  ∃ rank : V → ℕ, ∀ i j, G i j → rank i < rank j
def family (G : D → V → V → Prop) :=
  Function.Injective G ∧ (∀ d, acyclic (G d)) ∧
  ∀ d e i j, (G d i j ∨ G d j i) ↔ (G e i j ∨ G e j i)
def standard (G : V → V → Prop) (B : V → V → ℝ) (X : (V → ℝ) → V → ℝ) :=
  (∀ i j, G i j ↔ B i j ≠ 0) ∧
  ∀ z j, X z j = z j + ∑ i, B i j * X z i
def rule (g : (Fin n → V → ℝ) → D → ℝ) :=
  ∀ x, (∀ d, 0 ≤ g x d) ∧ (∑ d, g x d) = 1
variable [DecidableEq V] {A : Type} [Fintype A]
def shocks (p y : V → A → ℝ) :=
  ∀ i, (∀ a, 0 ≤ p i a) ∧ (∑ a, p i a) = 1 ∧
  ∃ a b, 0 < p i a ∧ 0 < p i b ∧ y i a ≠ y i b
def success (g : (Fin n → V → ℝ) → D → ℝ) (d : D)
    (X : (V → ℝ) → V → ℝ) (p y : V → A → ℝ) :=
  ∑ z : Fin n → V → A, (∏ t, ∏ i, p i (z t i)) *
    g (fun t => X (fun i => y i (z t i))) d
end
end Orientation
open Orientation
def OpenProblem : Prop :=
  ∀ {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D]
    (G : D → V → V → Prop), family G →
    ∀ (B : D → V → V → ℝ) (X : D → (V → ℝ) → V → ℝ),
    (∀ d, standard (G d) (B d) (X d)) → ∀ n : ℕ,
    (∃ g : (Fin n → V → ℝ) → D → ℝ, rule g ∧
      ∀ d, ∀ {A : Type} [Fintype A] (p y : V → A → ℝ), shocks p y →
      success g d (X d) p y = 1 / Fintype.card D) ∧
    (∀ g : (Fin n → V → ℝ) → D → ℝ, rule g → ∀ ε : ℝ, 0 < ε →
      ∃ (p y : V → Bool → ℝ), shocks p y ∧ ∃ d,
      success g d (X d) p y ≤ 1 / Fintype.card D + ε)
end Boundless.Curated.CS_H_CI_0005
