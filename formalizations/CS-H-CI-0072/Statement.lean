import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0072. Conventional E-value and directional sharp RR endpoints.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0072
open Finset
abbrev Obs := Bool × Bool
abbrev Law := Obs → ℝ

def prob (p : Law) := (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1
def arm (p : Law) (i : Bool) := if i then p (true,true)+p (true,false)
    else p (true,true)+p (false,true)
def box (x : ℝ) := 1/4 ≤ x ∧ x ≤ 3/4
def design (p : Law) := prob p ∧ ∀ i, box (arm p i)

/-- One response per exposure stratum per pair. Equal target stratum weights.
none denotes the conventional E-value. some false and some true denote
the lower and upper RR endpoints at the respective directional bias factor. -/
def target (k : Option Bool) (B x y : ℝ) :=
  match k with
  | none => let r := max x y / min x y
            r + Real.sqrt (r*(r-1))
  | some false => ((1+1/B)*x)/(y+min (B*y) 1)
  | some true => (x+min (B*x) 1)/((1+1/B)*y)

def value (k : Option Bool) (B : ℝ) (p : Law) := target k B (arm p true) (arm p false)
def scale (k : Option Bool) (n : ℕ) := if k = none then Real.sqrt (n:ℝ) else (n:ℝ)
variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def risk (n : ℕ) (k : Option Bool) (B : ℝ) (p : Law) (E : (Fin n → Obs) → ℝ) :=
  ∑ x, iid n p x * (E x - value k B p)^2

def uniform (n : ℕ) (k : Option Bool) (B R : ℝ) :=
  ∃ E, ∀ p, design p → risk n k B p E ≤ R

def honest (n : ℕ) (k : Option Bool) (B R : ℝ) :=
  ∃ E : (Fin n → Obs) → ℝ, ∀ p, design p → risk n k B p E ≤ R ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      (∑ x, iid n p x * (if |E x - value k B p| ≤ Real.sqrt (R/α) then 1 else 0)) ≥ 1-α

def emp {n : ℕ} (x : Fin n → Obs) (o : Obs) : ℝ :=
  (∑ i, if x i = o then (1:ℝ) else 0) / n

def covers (n : ℕ) (α : ℝ) (p : Law) (x : Fin n → Obs) :=
  ∀ i, |arm (emp x) i - arm p i| ≤ Real.sqrt (2/((n:ℝ)*α))

open Classical in
/-- Uniform estimation and honest intervals for E-values and both sharp
RR endpoints. The rectangle covers both underlying risks simultaneously.
The rates concern mean squared error, allowing a null observed contrast. -/
def OpenProblem : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ (k : Option Bool) (B : ℝ), 1 ≤ B →
      honest n k B (291600/scale k n) ∧
      ∀ R, uniform n k B R → 1/(2048*scale k n) ≤ R) ∧
    ∀ p, design p → ∀ α : ℝ, 0 < α → α < 1 →
      (∑ x, iid n p x * (if covers n α p x then (1:ℝ) else 0)) ≥ 1-α

end Boundless.Curated.CS_H_CI_0072
