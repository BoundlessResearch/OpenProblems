import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-J-FAIR-0031. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0031
open Finset Real
variable {S : Type} [Fintype S]

def law (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def mean (p z : S → ℝ) := ∑ i, p i*z i
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
def scale (n : ℕ) (r : ℝ) := 0 < r ∧ r ≤ 1 ∧ r * exp (n*r^2) = 1

structure Pair (S X : Type) where
  base : S → X
  path : S → X
  label : S → Bool

namespace Pair
variable {X : Type} (M : Pair S X)
def gain (b : X → ℝ) (i : S) := if M.label i then b (M.base i) else 1 - b (M.base i)
def effect (b : X → ℝ) (i : S) := b (M.path i) - b (M.base i)
def cost (p : S → ℝ) (a b : X → ℝ) :=
  max (mean p (M.gain a) - mean p (M.gain b)) |mean p (M.effect b)|
def valid (K : Set (X → ℝ)) := IsCompact K ∧ (0 : X → ℝ) ∈ K ∧
  ∀ b ∈ K, ∀ x, 0 ≤ b x ∧ b x ≤ 1

end Pair

def flipPair : Pair Bool Bool := ⟨id,Bool.not,id⟩
def allScores := Set.Icc (0 : Bool → ℝ) 1

/-- Paired path-intervention data. At fixed finite row alphabet the
minimax joint cost has order r, with r exp(n r²) = 1. The hard instance
uses two possible rows and permits all probabilistic binary classifiers. -/
def OpenProblem : Prop :=
  Pair.valid allScores ∧
  ∀ n : ℕ, 0 < n → (∃ r, scale n r) ∧ ∀ r, scale n r →
    (∀ (S X : Type) [Fintype S] (M : Pair S X) (K : Set (X → ℝ)), Pair.valid K →
      ∃ L : (Fin n → S) → X → ℝ, (∀ s, L s ∈ K) ∧
        ∀ p, law p → ∀ a ∈ K, mean p (M.effect a) = 0 →
          mean (iid n p) (fun s => M.cost p a (L s)) ≤ 8*Fintype.card S*r) ∧
    (∀ L : (Fin n → Bool) → Bool → ℝ, (∀ s, L s ∈ allScores) →
      ∃ p, law p ∧ ∃ a ∈ allScores, mean p (flipPair.effect a) = 0 ∧
        r/8 ≤ mean (iid n p) (fun s => flipPair.cost p a (L s)))

end Boundless.Curated.CS_J_FAIR_0031
