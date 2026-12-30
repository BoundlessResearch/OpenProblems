import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! Fair OP-A10. Exact finite-sample rates for group-constrained anomaly detection
with paired features and normal-only training data.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0047
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]
abbrev History (K : Type) := List (K × Bool)
abbrev Rule (K : Type) := History K → K → Bool → ℝ

def law (w : K → ℝ) : Prop := (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1

def valid (f : Rule K) : Prop :=
  ∀ xs k x, f xs k x ∈ Set.Icc (0:ℝ) 1

def train (w : K → ℝ) (θ : K → Bool) : ℕ → (History K → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ i, w i * train w θ n (fun xs => f ((i,θ i)::xs))

def fp (w : K → ℝ) (θ : K → Bool) (n : ℕ) (f : Rule K) (k : K) :=
  train w θ n (fun xs => f xs k (θ k))

def miss (w : K → ℝ) (θ : K → Bool) (n : ℕ) (f : Rule K) (k : K) :=
  train w θ n (fun xs => 1 - f xs k (!(θ k)))

def cost (a r : K → ℝ) := ∑ k, a k*r k

/-- Training draws a group by π and then a normal cell by a g.
The rule sees the cell and its normal bit. A cell can include the group. -/
def mixture {G : Type} [Fintype G] (π : G → ℝ) (a : G → K → ℝ) (k : K) :=
  ∑ g, π g * a g k

/-- Group error caps hold in expectation over training data and rule
randomness, simultaneously for all possible normal bit assignments. -/
def detects {G : Type} (w : K → ℝ) (n : ℕ) (a b : G → K → ℝ) (α β : G → ℝ) :=
  ∃ f, valid f ∧ ∀ θ g, cost (a g) (fp w θ n f) ≤ α g ∧
    cost (b g) (miss w θ n f) ≤ β g

def OpenProblem : Prop :=
  ∀ (K G : Type) [Fintype K] [DecidableEq K] [Fintype G]
    (π : G → ℝ) (a b : G → K → ℝ), law π → (∀ g, law (a g)) → (∀ g, law (b g)) →
    ∀ n : ℕ, let w := mixture π a
    (∀ α β, detects w n a b α β ↔
      ∃ x : K → ℝ, (∀ k, x k ∈ Set.Icc (0:ℝ) ((1-w k)^n)) ∧
        ∀ g, cost (a g) x ≤ α g ∧ cost (b g) (fun k => (1-w k)^n-x k) ≤ β g) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      (detects w n a a (fun _ => α) (fun _ => β) ↔
       ∀ g, cost (a g) (fun k => (1-w k)^n) ≤ α+β))

end Boundless.Curated.CS_J_FAIR_0047
