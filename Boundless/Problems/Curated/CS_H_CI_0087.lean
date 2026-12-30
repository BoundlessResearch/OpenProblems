import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0087. Adaptive confidence bounds for robust policy values.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0087
open Finset
variable {S A : Type} [Fintype S] [Fintype A]
def prob {I : Type} [Fintype I] (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
abbrev Kernel (S A : Type) := S × A → S → ℝ
def valid (P : Kernel S A) := ∀ i, prob (P i)
def plausible (P Q : Kernel S A) (G : ℝ) :=
  valid Q ∧ ∀ i j, P i j/G ≤ Q i j ∧ Q i j ≤ G*P i j

def step (Q : Kernel S A) (π : S → A) (γ : ℝ) (v : S → ℝ) (i : S) :=
  γ * ∑ j, Q (i,π i) j * v j
def value (Q : Kernel S A) (π : S → A) (γ : ℝ) (r : S × A → ℝ) (v : S → ℝ) :=
  ∀ i, v i = r (i,π i) + step Q π γ v i

variable [DecidableEq S] [DecidableEq A]
abbrev Design (S A : Type) := List S → S × A
def visits (D : Design S A) (i : S × A) : List S → ℝ
  | [] => 0
  | _::h => visits D i h + if D h = i then 1 else 0
def counts (D : Design S A) (i : S × A) (j : S) : List S → ℝ
  | [] => 0
  | x::h => counts D i j h + if D h = i then (if x = j then 1 else 0) else 0

open Classical in
def hit (P : Kernel S A) (D : Design S A) (bad : List S → Prop) : ℕ → List S → ℝ
  | 0, h => if bad h then 1 else 0
  | n+1, h => if bad h then 1 else ∑ x, P (D h) x*hit P D bad n (x::h)

def tilt (G y : ℝ) := min (y/G) (G*y)
def rowBound (D : Design S A) (h : List S) (i : S × A) (B G m t : ℝ) (w : S → ℝ) :=
  if 0 < visits D i h then
    max m (t + (∑ j, (counts D i j h*tilt G (w j-t) - B*|tilt G (w j-t)|))/visits D i h)
  else m

def certified (D : Design S A) (h : List S) (B G γ : ℝ) (π : S → A)
    (r : S × A → ℝ) (w t : S → ℝ) (m : ℝ) :=
  (∀ j, m ≤ w j) ∧ ∀ s, w s ≤ r (s,π s) +
    γ*rowBound D h (s,π s) B G m (t s) w

def unsafeBound (P : Kernel S A) (D : Design S A) (B : ℝ) (h : List S) :=
  ∃ G γ π r w t m Q v, 1 ≤ G ∧ 0 ≤ γ ∧ γ < 1 ∧
    certified D h B G γ π r w t m ∧ plausible P Q G ∧ value Q π γ r v ∧
    ∃ i, v i < w i

def excess (D : Design S A) (h : List S) (B G γ : ℝ) (π : S → A)
    (r : S × A → ℝ) (w t : S → ℝ) (m : ℝ) (s : S) :=
  w s - (r (s,π s) + γ*rowBound D h (s,π s) B G m (t s) w)

def correction [Nonempty S] (D : Design S A) (h : List S) (B G γ : ℝ) (π : S → A)
    (r : S × A → ℝ) (w t : S → ℝ) (m : ℝ) :=
  (univ.sup' univ_nonempty (excess D h B G γ π r w t m))/(1-γ)

/-- B9 for finite discounted models. Monitoring has a fixed cap N.
The failure event ranges over all certified vectors and all admissible
counterfactual kernels, simultaneously over all monitoring times. -/
def OpenProblem : Prop :=
  ∀ {X U : Type} [Fintype X] [Fintype U] [Nonempty X] [DecidableEq X] [DecidableEq U]
    (P : Kernel X U) (D : Design X U) (N : ℕ) (B α : ℝ),
    valid P → 0 < B → 0 < α → α < 1 → (N:ℝ) ≤ α*B^2 →
    (∀ G, 1 ≤ G → plausible P P G) ∧
    (∀ Q : Kernel X U, valid Q → ∀ γ, 0 ≤ γ → γ < 1 →
      ∀ π r, ∃! v, value Q π γ r v) ∧
    (∀ h G γ π r w t m, 1 ≤ G → 0 ≤ γ → γ < 1 → (∀ j, m ≤ w j) →
      let c := correction D h B G γ π r w t m
      certified D h B G γ π r (fun j => w j-c) (fun j => t j-c) (m-c)) ∧
    hit P D (unsafeBound P D B) N [] ≤ α

end Boundless.Curated.CS_H_CI_0087
