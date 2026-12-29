import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0012. Two-phase outcome sampling.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0012
open Finset
abbrev Law := Bool → Bool → Bool → ℝ
abbrev Obs := Bool × Bool × Option Bool

def sign (w : Bool) : ℝ := if w then 1 else -1
def row (p : Law) (y : Bool) := ∑ w, sign w * (p y w false - p y w true)
def ate (p : Law) := row p true + row p false
def err (p : Law) := ∑ y, ∑ w, p y w true

/-- y is outcome, w predicts treatment-outcome agreement, e flags a wrong
prediction. Equality of signed rows encodes fair treatment assignment. -/
def model (p : Law) (δ : ℝ) :=
  (∀ y w e, 0 ≤ p y w e) ∧ (∑ y, ∑ w, ∑ e, p y w e) = 1 ∧
    row p true = row p false ∧ err p ≤ δ

def data (r b : ℝ) (p : Law) (o : Obs) :=
  let a := if o.1 then r else b
  match o.2.2 with
  | none => (1-a)*(p o.1 o.2.1 false + p o.1 o.2.1 true)
  | some e => a*p o.1 o.2.1 e

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def risk (n : ℕ) (r b : ℝ) (p : Law) (E : (Fin n → Obs) → ℝ) :=
  ∑ x, iid n (data r b p) x * (E x - ate p)^2

def uniform (n : ℕ) (r b δ B : ℝ) :=
  ∃ E, ∀ p, model p δ → risk n r b p E ≤ B

def rate (n : ℕ) (r δ : ℝ) := 1/(n:ℝ) + min (δ^2) (δ/((n:ℝ)*r))

/-- Minimax squared error for the binary randomized ATE. The two outcome
strata have known validation probabilities r and b, with r the larger.
The phase-one treatment proxy has error probability at most δ. -/
def OpenProblem : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r b δ : ℝ, 0 < r → 0 ≤ b → b ≤ r → r ≤ 1 →
    0 ≤ δ → δ ≤ 1/2 →
    uniform n r b δ (32*rate n r δ) ∧
    ∀ B, uniform n r b δ B → rate n r δ / 512 ≤ B

end Boundless.Curated.CS_H_CI_0012
