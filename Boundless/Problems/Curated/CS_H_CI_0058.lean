import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0058. Anytime-valid doubly robust betting.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0058
open Finset
variable {S Z : Type} [Fintype S] [Fintype Z]

def prob (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def mean (p f : S → ℝ) := ∑ i, p i*f i
/-- z records the observed covariate and action. W encodes a linear
contrast over the response regression, e.g. a policy or treatment effect. -/
def direct (W : S → Z → ℝ) (g : Z → ℝ) (i : S) := ∑ j, W i j*g j
def score (z : S → Z) (Y : S → ℝ) (W : S → Z → ℝ) (g a : Z → ℝ) (i : S) :=
  direct W g i + a (z i)*(Y i-g (z i))
def calibrated (p : S → ℝ) (z : S → Z) (Y : S → ℝ) (W : S → Z → ℝ) (m h : Z → ℝ) :=
  (∀ f : Z → ℝ, mean p (fun i => f (z i)*(Y i-m (z i))) = 0) ∧
  ∀ f : Z → ℝ, mean p (direct W f) = mean p (fun i => h (z i)*f (z i))
def remainder (p : S → ℝ) (z : S → Z) (m h g a : Z → ℝ) :=
  mean p (fun i => (h (z i)-a (z i))*(g (z i)-m (z i)))

abbrev Kernel (S : Type) := List S → S → ℝ
abbrev Fit (S Z : Type) := List S → Z → ℝ

/-- History is in reverse time order. Each fit and budget is fixed
before observing the next record. Neither true nuisance enters the bet. -/
def innovation (z : S → Z) (Y : S → ℝ) (W : S → Z → ℝ)
    (g a : Fit S Z) (b : List S → ℝ) (θ M : ℝ) : Kernel S :=
  fun h i => (score z Y W (g h) (a h) i - θ - b h)/M

def valid (P : Kernel S) (z : S → Z) (Y : S → ℝ) (W : S → Z → ℝ)
    (m r g a : Fit S Z) (b : List S → ℝ) :=
  ∀ h, prob (P h) ∧ calibrated (P h) z Y W (m h) (r h) ∧ 0 ≤ b h ∧
    (g h = m h ∨ a h = r h ∨ |remainder (P h) z (m h) (r h) (g h) (a h)| ≤ b h)

def gain (γ x : ℝ) := 1+γ*x/4
def capital (X : Kernel S) (γ : ℝ) : List S → ℝ
  | [] => 1
  | i::h => capital X γ h * gain γ (X h i)

/-- Expected terminal payoff with a history-based stopping decision
and mandatory stopping at the horizon. -/
def stopped (P : Kernel S) (stop : List S → Bool) (F : List S → ℝ) : ℕ → List S → ℝ
  | 0, h => F h
  | n+1, h => if stop h then F h else mean (P h) (fun i => stopped P stop F n (i::h))

/-- Probability of reaching A at or before the horizon, including time zero. -/
def hit (P : Kernel S) (K : List S → ℝ) (A : ℝ) : ℕ → List S → ℝ
  | 0, h => if A ≤ K h then 1 else 0
  | n+1, h => if A ≤ K h then 1 else mean (P h) (fun i => hit P K A n (i::h))

/-- B3 on finite record spaces with history-dependent laws and bounded
normalized scores. Conditional null and separated alternative. -/
def OpenProblem : Prop :=
  ∀ {S Z : Type} [Fintype S] [Fintype Z] (P : Kernel S) (z : S → Z)
    (Y : S → ℝ) (W : S → Z → ℝ) (m r g a : Fit S Z) (b : List S → ℝ)
    (θ M γ : ℝ), valid P z Y W m r g a b → 0 < M → 0 < γ → γ ≤ 1 →
    let X := innovation z Y W g a b θ M
    let K := capital X γ
    let target := fun h => mean (P h) (direct W (m h))
    (∀ h i, |X h i| ≤ 1) →
      K [] = 1 ∧ (∀ h, 0 < K h) ∧
      ((∀ h, target h ≤ θ) →
        (∀ h, mean (P h) (fun i => K (i::h)) ≤ K h) ∧
        (∀ (stop : List S → Bool) (n : ℕ), stopped P stop K n [] ≤ 1) ∧
        ∀ (A : ℝ), 1 ≤ A → ∀ n, A * hit P K A n [] ≤ 1) ∧
      ((∀ h, θ + 2*b h + γ*M ≤ target h) →
        ∀ (A : ℝ), 1 ≤ A → ∀ n, 1-hit P K A n [] ≤ A*(1-γ^2/8)^n)

end Boundless.Curated.CS_H_CI_0058
