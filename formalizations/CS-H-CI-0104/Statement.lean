import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_H_CI_0104
variable {X : Type} [Fintype X]
noncomputable section
open scoped Classical
def avg (q r : X → ℝ) (x : X) := (q x + r x)/2
def test (p q r : X → ℝ) (x : X) : ℝ := if p x < avg q r x then 1 else 0
def rule (f : X → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1
def reject (p f : X → ℝ) := ∑ x, p x * f x
def miss (p f : X → ℝ) := ∑ x, p x * (1-f x)
def loss (p q r f : X → ℝ) := reject p f + max (miss q f) (miss r f)
def overlap (p q r : X → ℝ) := ∑ x, min (p x) (avg q r x)

variable {n : ℕ}
def orient (a b : ℝ) := a*(1-b)/(a*(1-b)+b*(1-a))
def coin (s : ℝ) (u : Bool) := if u then s else 1-s
def signs (s : Fin n → ℝ) (x : Fin n → Bool) := ∏ i, coin (s i) (x i)
def nullLaw (n : ℕ) := signs (fun _ : Fin n => 1/2)
def reverseLaw (s : Fin n → ℝ) := signs (fun i => 1-s i)

/-- Matched dose indicators under a prespecified pattern or its global reversal. -/
def OpenProblem : Prop :=
  (∀ a b : ℝ, 0 < a ∧ a < 1 → 0 < b ∧ b < 1 →
    0 < orient a b ∧ orient a b < 1 ∧ orient b a = 1-orient a b ∧
    (orient a b = 1/2 ↔ a=b)) ∧
  (∀ {n : ℕ} (s : Fin n → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
    let p := nullLaw n
    let q := signs s
    let r := reverseLaw s
    (∑ x, q x = 1) ∧ (∀ x, 0 ≤ q x) ∧
    rule (test p q r) ∧ loss p q r (test p q r) = overlap p q r ∧
    (∀ f, rule f → overlap p q r ≤ loss p q r f) ∧
    (∀ i j, i ≠ j → |(2*s i-1)*(2*s j-1)| ≤ 2*(1-overlap p q r)) ∧
    (overlap p q r < 1 ↔ ∃ i j, i ≠ j ∧ s i ≠ 1/2 ∧ s j ≠ 1/2)) ∧
  (∀ {n : ℕ} (a b : Fin n → ℝ), (∀ i, 0 < a i ∧ a i < 1) →
    (∀ i, 0 < b i ∧ b i < 1) → ∀ α : ℝ, 0 < α → α < 1 →
    let s := fun i => orient (a i) (b i)
    (∃ f, rule f ∧ reject (nullLaw n) f ≤ α ∧ α < reject (signs s) f ∧
      α < reject (reverseLaw s) f) ↔ ∃ i j, i ≠ j ∧ a i ≠ b i ∧ a j ≠ b j)
end
end Boundless.Curated.CS_H_CI_0104
