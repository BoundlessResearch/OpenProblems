import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Fair OP-E2. Exact finite-horizon cost of online prediction relative to
i.i.d. batch decisions under a fixed group parity tolerance.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0045
open Finset

variable {G Ω : Type}

def unitRate (u : ℝ) : Prop := u ∈ Set.Icc (0 : ℝ) 1

def law [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1

def block (y : G → ℝ) : Prop := ∀ i, unitRate (y i)

def Fair (d : ℝ) (q : G → ℝ) : Prop :=
  (∀ i, q i ∈ Set.Icc (0:ℝ) 1) ∧ ∀ i k, q i - q k ≤ d

def avg [Fintype Ω] (μ f : Ω → ℝ) : ℝ := ∑ k, μ k * f k

def pay [Fintype G] (w q x : G → ℝ) : ℝ := avg w (fun i => q i * x i)

def signal (y : G → ℝ) : G → ℝ := fun i => 2*y i - 1

/-- Online cumulative regret budget. x stores cumulative signed labels.
At every node the prediction precedes the next block. -/
def secure [Fintype G] (w : G → ℝ) (d : ℝ) : ℕ → (G → ℝ) → ℝ → Prop
  | 0, x, b => ∀ r, Fair d r → pay w r x ≤ b
  | n+1, x, b => ∃ q, Fair d q ∧ ∀ y, block y →
      secure w d n (fun i => x i + signal y i) (b + pay w q (signal y))

/-- Expected prediction after n independent samples from the same law.
The learner observes each entire block, with no independence across groups. -/
def iid [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → G → ℝ) :
    ℕ → (List (G → ℝ) → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg μ (fun k => iid μ Y n (fun xs => f (Y k :: xs)))

def batch [Fintype G] (w : G → ℝ) (d : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∃ f : List (G → ℝ) → G → ℝ, (∀ xs, Fair d (f xs)) ∧
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), law μ →
    ∀ Y : Ω → G → ℝ, (∀ k, block (Y k)) →
    ∀ r, Fair d r →
      let x := signal (fun i => avg μ (fun k => Y k i))
      pay w r x - pay w (fun i => iid μ Y n (fun xs => f xs i)) x ≤ b

/-- Expected positive part of the symmetric walk from x. -/
def walk : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | n+1, x => (walk n (x+1) + walk n (x-1))/2

/-- Probability that a majority of n future Bernoulli draws, with a
previous positives and b negatives, votes positive. Ties use a fair coin. -/
def vote (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => if b < a then 1 else if a < b then 0 else 1/2
  | n+1, a, b => p * vote p n (a+1) b + (1-p) * vote p n a (b+1)

def risks (n : ℕ) : Set ℝ :=
  {z | ∃ p : ℝ, p ∈ Set.Icc (1/2 : ℝ) 1 ∧ z = (2*p-1) * (1-vote p n 0 0)}

def OpenProblem : Prop :=
  ∀ (G : Type) [Fintype G] [Nonempty G] (w : G → ℝ), law w →
    ∀ d, unitRate d → ∀ n : ℕ, 0 < n →
      (∀ b : ℝ, (secure w d n (fun _ => 0) (n*b) ↔ walk n 0 ≤ n*b) ∧
        (batch w d n b ↔ ∀ p : ℝ, p ∈ Set.Icc (1/2 : ℝ) 1 →
          (2*p-1) * (1-vote p n 0 0) ≤ b)) ∧
      IsLeast {e : ℝ | ∀ b, batch w d n b →
        secure w d n (fun _ => 0) (n*(b+e))} (walk n 0 / n - sSup (risks n))

end Boundless.Curated.CS_J_FAIR_0045
