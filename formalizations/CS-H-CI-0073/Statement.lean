import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0073. Misclassified treatment without validation.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0073
open Finset
abbrev Obs := Bool × Bool
abbrev Law := Obs → ℝ

def prob (p : Law) := (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1
def prevalence (p : Law) := p (true,true) + p (true,false)
def agree (p : Law) := 2*(p (true,true)-p (false,true))+1-2*prevalence p
def cap (p : Law) := min (2*prevalence p) (2-2*prevalence p)
def edge (p : Law) (δ : ℝ) (k : Bool) :=
  if k then min (cap p) (agree p + 2*δ) else max (-cap p) (agree p - 2*δ)

/-- Row masses a,b for reported treated and control. The actual treated
mass x equals reported treated less false positives plus false negatives. -/
def row (a b x u v : ℝ) :=
  0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ x = a-u+v

def effects (p : Law) (δ : ℝ) : Set ℝ :=
  {θ | ∃ x u v w z : ℝ, row (p (true,true)) (p (true,false)) x u v ∧
    row (p (false,true)) (p (false,false)) (1/2-x) w z ∧
    u+v+w+z ≤ δ ∧ θ = 4*x-2*prevalence p}

def design (p : Law) (δ : ℝ) :=
  prob p ∧ |p (true,true) + p (false,true) - 1/2| ≤ δ

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def risk (n : ℕ) (δ : ℝ) (p : Law) (E : (Fin n → Obs) → Bool → ℝ) (k : Bool) :=
  ∑ x, iid n p x * (E x k - edge p δ k)^2

def uniform (n : ℕ) (δ B : ℝ) :=
  ∃ E, ∀ p, design p δ → ∀ k, risk n δ p E k ≤ B

/-- Exact compatibility, sharp binary randomized treatment effects
and minimax endpoint risk without any verified labels. δ is an upper
bound on the population misclassification probability. -/
def OpenProblem : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    (∀ p, prob p →
      (design p δ → edge p δ false ≤ edge p δ true) ∧
      ∀ θ, θ ∈ effects p δ ↔ design p δ ∧ θ ∈ Set.Icc (edge p δ false) (edge p δ true)) ∧
    ∀ n : ℕ, 0 < n → uniform n δ (24/(n:ℝ)) ∧
      ∀ B, uniform n δ B → 1/(512*(n:ℝ)) ≤ B

end Boundless.Curated.CS_H_CI_0073
