import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0044. Binary special case only. Huber contamination with unknown cell probabilities.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0044
open Finset
abbrev Cell := Bool × Bool
abbrev Obs := Cell × Bool
abbrev Law := Obs → ℝ
abbrev Weight := Cell → ℝ

def prob (p : Law) := (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1
def mass (p : Law) (i : Cell) := p (i,true) + p (i,false)
def freq (p : Law) (i : Cell) := p (i,true) / mass p i
def design (p : Law) (κ : ℝ) := prob p ∧ ∀ i, κ ≤ mass p i
def mix (ε : ℝ) (p q : Law) : Law := fun o => (1-ε)*p o + ε*q o
def factor (s : Bool) (p : Law) (x : Bool) :=
  if s then mass p (x,true)+mass p (x,false) else 1
def term (s : Bool) (w : Weight) (p : Law) (i : Cell) :=
  w i * (factor s p i.1 * freq p i)
def value (s : Bool) (w : Weight) (p : Law) := ∑ i, term s w p i
def admissible (w : Weight) := (∀ i, |w i| ≤ 1) ∧ ∃ i, w i = 1

/-- Use population weighting for ATE and policy value. For CATE turn
population weighting off and restrict the contrast to one stratum. -/
def ate : Weight := fun i => if i.2 then 1 else -1
def cate (x : Bool) : Weight := fun i => if i.1 = x then ate i else 0
def policy (π : Bool → Bool) : Weight := fun i => if i.2 = π i.1 then 1 else 0

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)
def risk (n : ℕ) (ε : ℝ) (s : Bool) (w : Weight) (p q : Law) (E : (Fin n → Obs) → ℝ) :=
  ∑ x, iid n (mix ε p q) x * (E x - value s w p)^2
def uniform (n : ℕ) (κ ε : ℝ) (s : Bool) (w : Weight) (R : ℝ) :=
  ∃ E, ∀ p q, design p κ → prob q → risk n ε s w p q E ≤ R
def rate (n : ℕ) (κ ε : ℝ) :=
  min 1 (1/((n:ℝ)*κ)) + min 1 ((ε/κ)^2)

def optimal (n : ℕ) (s : Bool) (w : Weight) :=
  (∃ E, ∀ κ ε : ℝ, 0 < κ → κ ≤ 1/4 → 0 ≤ ε → ε ≤ 1 →
    ∀ p q, design p κ → prob q → risk n ε s w p q E ≤ 1280*rate n κ ε) ∧
  ∀ κ ε : ℝ, 0 < κ → κ ≤ 1/4 → 0 ≤ ε → ε ≤ 1 →
    ∀ R, uniform n κ ε s w R → rate n κ ε / 1536 ≤ R

/-- Special case of CTR-1. The general catalogue question remains open.
Binary covariate, treatment and outcome under conditional exchangeability.
The target is computed under the clean law. Each observed record independently
follows an arbitrary Huber mixture. The upper estimator is independent of the
cell-mass floor κ and the contamination probability ε. -/
def OpenProblem : Prop :=
  ∀ n : ℕ, 0 < n →
    optimal n true ate ∧ (∀ x, optimal n false (cate x)) ∧
    ∀ π, optimal n true (policy π)

end Boundless.Curated.CS_H_CI_0044
