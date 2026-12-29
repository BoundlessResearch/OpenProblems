import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0060. Causal B7. Width for pre-specified averages of treatment effects.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0060
open Finset
variable {S : Type} [Fintype S]
def missed (l h : S → ℝ) (x : ℝ) (P : S → ℝ) (s : S) :=
  if l s ≤ x ∧ x ≤ h s then 0 else P s
def width (l h P : S → ℝ) := ∑ s, P s * (h s - l s)

def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def row (μ f : S → ℝ) (x : S × Bool) :=
  μ x.1 / 2 * (1 + (if x.2 then f x.1 else -f x.1)/2)
def mean (ν f : S → ℝ) := ∑ x, ν x * f x
def honest (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ) (α : ℝ)
    (l h : (Fin n → S × Bool) → ℝ) :=
  (∀ s, l s ≤ h s) ∧ ∀ f ∈ F, ∑ s, missed l h (mean ν f) (iid n (row μ f)) s ≤ α

def dot (n : ℕ) (μ h f : S → ℝ) := (n:ℝ) * ∑ i, μ i * h i * f i

/-- For any linear average, all local directions bound the null expected
length from below. One local direction suffices for an attainable fixed
width. Set t = 4 / sqrt α for a fixed confidence level. -/
def OpenProblem : Prop :=
  ∀ (S : Type) [Fintype S] (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ) (α t : ℝ),
    (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → (0 : S → ℝ) ∈ F →
    IsCompact F → Convex ℝ F → (∀ f ∈ F, -f ∈ F) →
    (∀ f ∈ F, ∀ s, |f s| ≤ 1) → α ≤ 1/4 → 0 < t → 16 ≤ α*t^2 →
    (∀ f ∈ F, dot n μ f f ≤ 1 → ∀ l u, honest μ ν F n α l u →
      |mean ν f|/8 ≤ width l u (iid n (row μ 0))) ∧
    (∃ h ∈ F, dot n μ h h ≤ 1 ∧ ∃ l u, honest μ ν F n α l u ∧
      ∀ s, u s - l s ≤ 2*(1+t)*|mean ν h|)

end Boundless.Curated.CS_H_CI_0060
