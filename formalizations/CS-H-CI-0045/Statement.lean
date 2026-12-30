import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0045. Conditional analysis of orthogonal causal scores.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0045
open Finset
variable {S Z : Type} [Fintype S] [Fintype Z]

def prob (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def mean (p f : S → ℝ) := ∑ i, p i*f i
def mix (ε : ℝ) (p q : S → ℝ) := fun i => (1-ε)*p i + ε*q i
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
def avg (n : ℕ) (D : S → ℝ) (x : Fin n → S) := (∑ i, D (x i))/(n:ℝ)
def se (n : ℕ) (p D : S → ℝ) :=
  Real.sqrt (mean p (fun i => (D i-mean p D)^2)/(n:ℝ))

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

def extremes (D : S → ℝ) (l u : ℝ) :=
  (∀ i, l ≤ D i ∧ D i ≤ u) ∧ (∃ i, D i = l) ∧ ∃ i, D i = u

def breaks (n : ℕ) (p D : S → ℝ) (θ ε : ℝ) :=
  ∃ q, prob q ∧ se n p D < |mean (iid n (mix ε p q)) (avg n D) - θ|

def radius (n : ℕ) (l u α : ℝ) := Real.sqrt ((u-l)^2/((n:ℝ)*α))
def lower (n : ℕ) (l u ε b α v : ℝ) := (v-radius n l u α-ε*u)/(1-ε)-b
def upper (n : ℕ) (l u ε b α v : ℝ) := (v+radius n l u α-ε*l)/(1-ε)+b
def coverage (n : ℕ) (p q D : S → ℝ) (θ ε l u b α : ℝ) :=
  ∑ x, iid n (mix ε p q) x * (if lower n l u ε b α (avg n D x) ≤ θ ∧
    θ ≤ upper n l u ε b α (avg n D x) then (1:ℝ) else 0)

/-- Finite-support specialization of CTR-2, conditional on fixed fits.
m is the true regression and h the representing weight. The target is a
linear functional of m. Both double robustness and orthogonality follow
from the product remainder. Breakdown means worst absolute bias strictly
above one clean standard error, with equality kept on the safe side. -/
def OpenProblem : Prop :=
  ∀ {S Z : Type} [Fintype S] [Fintype Z] (p : S → ℝ) (z : S → Z)
    (Y : S → ℝ) (W : S → Z → ℝ) (m h : Z → ℝ), prob p → calibrated p z Y W m h →
    ∀ (n : ℕ), 0 < n → ∀ (g a : Z → ℝ),
      let θ := mean p (direct W m)
      let D := score z Y W g a
      let r := remainder p z m h g a
      mean (iid n p) (avg n D) - θ = r ∧
      ((g = m ∨ a = h) → r = 0) ∧
      (∀ t : ℝ, mean p (score z Y W (fun j => m j+t*g j) (fun j => h j+t*a j)) - θ =
        -t^2 * mean p (fun i => a (z i)*g (z i))) ∧
      mean (iid n p) (fun x => (avg n D x-mean p D)^2) = (se n p D)^2 ∧
      ∀ l u : ℝ, extremes D l u → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        (breaks n p D θ ε ↔ se n p D-r < ε*(u-mean p D) ∨
          se n p D+r < ε*(mean p D-l)) ∧
        (ε < 1 → ∀ b α : ℝ, |r| ≤ b → 0 < α → α < 1 →
          ∀ q, prob q → 1-α ≤ coverage n p q D θ ε l u b α)

end Boundless.Curated.CS_H_CI_0045
