import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0097. Confounding and outcome-dependent sampling.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0097
open Finset
abbrev Obs := Bool × Bool
abbrev Law := Obs → ℝ

def prob (p : Law) := (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1
def mass (p : Law) (y : Bool) := p (y,true) + p (y,false)
def freq (p : Law) (y : Bool) := p (y,true) / mass p y
def discord (p : Law) := p (false,true) + p (true,true)
def design (p : Law) (κ : ℝ) := prob p ∧ ∀ y, κ ≤ mass p y

/-- The second observed bit records disagreement of treatment and outcome.
The completion bit records a positive outcome on the unobserved treatment
or a negative outcome on the unobserved control. -/
def benefit (p u : Law) := (∑ o, p o * u o) - discord p

def allows (pureY : Bool) (p q u v : Law) :=
  prob q ∧ (∀ o, u o ∈ Set.Icc (0:ℝ) 1) ∧ (∀ o, v o ∈ Set.Icc (0:ℝ) 1) ∧
  (pureY = true → (∀ y, q (y,true) = mass q y * freq p y) ∧ u = v)

def effects (pureY : Bool) (r : ℝ) (p : Law) :=
  {t | ∃ q u v, allows pureY p q u v ∧ t = r * benefit p u + (1-r) * benefit q v}

def extreme (pureY : Bool) (p : Law) (k : Bool) :=
  if pureY then (if k then min (freq p false) (freq p true)
    else max (freq p false) (freq p true)) else if k then (0:ℝ) else 1

def edge (pureY : Bool) (r : ℝ) (p : Law) (k : Bool) :=
  (if k then 1 else 0) - (r * discord p + (1-r) * extreme pureY p k)

def spread (s : Bool) (p : Law) := extreme s p false - extreme s p true

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def risk (n : ℕ) (s : Bool) (r : ℝ) (p : Law) (E : (Fin n → Obs) → Bool → ℝ) (k : Bool) :=
  ∑ x, iid n p x * (E x k - edge s r p k)^2

def uniform (n : ℕ) (s : Bool) (r κ B : ℝ) :=
  ∃ E, ∀ p, design p κ → ∀ k, risk n s r p E k ≤ B

def rate (n : ℕ) (s : Bool) (r κ : ℝ) :=
  r^2 / n + (if s then (1-r)^2 * min 1 (1/((n:ℝ)*κ)) else 0)

/-- Sharp causal risk difference intervals, contraction and matching
endpoint MSE bounds for a known sampling fraction without an instrument.
Both models permit unmeasured treatment confounding. The first restricts
selection to the outcome and the second allows latent selection. -/
def OpenProblem : Prop :=
  ∀ (s : Bool) (r : ℝ), 0 < r → r ≤ 1 →
    (∀ p, prob p → (∀ y, 0 < mass p y) →
      effects s r p = Set.Icc (edge s r p false) (edge s r p true) ∧
      0 ≤ spread s p ∧ edge s r p true - edge s r p false = 1 + (1-r)*spread s p) ∧
    ∀ (n : ℕ), 0 < n → ∀ κ : ℝ, 0 < κ → κ ≤ 1/2 →
      uniform n s r κ (8 * rate n s r κ) ∧
      ∀ B, uniform n s r κ B → rate n s r κ / 5120 ≤ B

end Boundless.Curated.CS_H_CI_0097
