import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0078. Phase transitions for marginal sensitivity bounds.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0078
open Finset
variable {I : Type} [LinearOrder I]
/-- Increasing upper-tail probabilities, with thresholds in descending
order. The endpoint probabilities 0 and 1 are implicit. -/
def tails (p : I → ℝ) := Monotone p ∧ ∀ i, p i ∈ Set.Icc (0:ℝ) 1
def band (G x y : ℝ) := x/G ≤ y ∧ y ≤ G*x
/-- Every interval mass of the missing law is between 1/G and G
times the corresponding respondent mass, including endpoint masses. -/
def model (G : ℝ) (p q : I → ℝ) :=
  tails q ∧ (∀ i, band G (p i) (q i) ∧ band G (1-p i) (1-q i)) ∧
  ∀ i j, i ≤ j → band G (p j-p i) (q j-q i)

def hi (G x : ℝ) := min (G*x) (1-(1-x)/G)

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def mean (ν f : S → ℝ) := ∑ x, ν x * f x

def emp {n : ℕ} (x : Fin n → Bool) (o : Bool) : ℝ :=
  (∑ i, if x i = o then (1:ℝ) else 0) / n

def bern (x : ℝ) (b : Bool) := if b then x else 1-x
def risk (n : ℕ) (G x : ℝ) (T : (Fin n → Bool) → ℝ) :=
  ∑ s, iid n (bern x) s*(T s-hi G x)^2

def tailAvg {n : ℕ} (z : S → ℝ) (s : Fin n → S) := (∑ i, z (s i))/n
variable [Fintype I]
def endpoint (G : ℝ) (w p : I → ℝ) := ∑ i, w i * hi G (p i)

/-- G1, finite ordered outcomes on the unit scale. Sharp sensitivity
path, switch points and worst-case squared error for estimating the
upper endpoint from n independent respondent records. -/
def OpenProblem : Prop :=
  ∀ G : ℝ, 1 ≤ G →
    (∀ x : ℝ, hi 1 x = x ∧ hi G 0 = 0 ∧
      ((G+1)*x ≤ 1 → hi G x = G*x) ∧
      (1 ≤ (G+1)*x → hi G x = 1-(1-x)/G)) ∧
    (∀ {J : Type} [LinearOrder J] [Fintype J] (p w : J → ℝ),
      tails p → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      model G p (fun i => hi G (p i)) ∧
      (∀ q, model G p q → (∑ i, w i*q i) ≤ endpoint G w p) ∧
      ContinuousOn (fun g => endpoint g w p) (Set.Ici 1) ∧
      endpoint 1 w p = ∑ i, w i*p i ∧
      ((∀ i, 1 ≤ (G+1)*p i) → 1-endpoint G w p = (1-∑ i, w i*p i)/G)) ∧
    ∀ n : ℕ, 0 < n →
      (∀ {J A : Type} [Fintype J] [Fintype A] (p : A → ℝ) (z : J → A → ℝ)
        (w : J → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
        (∀ i j, z i j ∈ Set.Icc (0:ℝ) 1) → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        ∑ s, iid n p s*(endpoint G w (fun i => tailAvg (z i) s) -
          endpoint G w (fun i => mean p (z i)))^2 ≤ min 1 (G/n)) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, risk n G x (fun s => hi G (emp s true)) ≤ min 1 (G/n)) ∧
      ∀ (T : (Fin n → Bool) → ℝ) (R : ℝ),
        (∀ x ∈ Set.Icc (0:ℝ) 1, risk n G x T ≤ R) → 3 * min 1 (G/n) ≤ 65536*R

end Boundless.Curated.CS_H_CI_0078
