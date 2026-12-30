import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
namespace Boundless.Curated.CS_H_CI_0018
namespace Unconditional
noncomputable section
variable {X Y Θ : Type} [Fintype X] [Fintype Y]
structure Study (X Y Θ : Type) [Fintype X] [Fintype Y] where
  y : Y → ℝ
  unit : ∀ j, 0 ≤ y j ∧ y j ≤ 1
  q : Θ → X → ℝ
  nn : ∀ i x, 0 ≤ q i x
  norm : ∀ i, ∑ x, q i x = 1
  e : Θ → X → ℝ
  overlap : ∀ i x, 0 < e i x ∧ e i x < 1
  law : Θ → X → Bool → Y → ℝ
  pos : ∀ i x a j, 0 ≤ law i x a j
  one : ∀ i x a, ∑ j, law i x a j = 1
variable (M : Study X Y Θ)
def mu (i : Θ) (x : X) (a : Bool) := ∑ j, M.law i x a j * M.y j
def ate (i : Θ) := ∑ x, M.q i x * (mu M i x true - mu M i x false)
def obs (i : Θ) (o : X × Bool × Y) :=
  M.q i o.1 * ((if o.2.1 then M.e i o.1 else 1-M.e i o.1) * M.law i o.1 o.2.1 o.2.2)

def likelihood (n : ℕ) (i : Θ) (z : Fin n → X × Bool × Y) := ∏ l, obs M i (z l)
def mse (n : ℕ) (i : Θ) (k : (Fin n → X × Bool × Y) → ℝ) :=
  ∑ z, likelihood M n i z * (k z - ate M i)^2
def posterior (n : ℕ) (F : Finset Θ) (w : F → ℝ) (z : Fin n → X × Bool × Y) :=
  (∑ i, w i * likelihood M n i.val z * ate M i.val) /
    (∑ i, w i * likelihood M n i.val z)
end
end Unconditional
namespace Clip
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def draws (n : ℕ) (p : Ω → ℝ) (x : Fin n → Ω) := ∏ i, p (x i)
end
end Clip
namespace SharpATE
noncomputable section
abbrev Cell := Bool × Bool
end
end SharpATE
namespace SharpATE
open Clip Real
noncomputable section
variable {Ω : Type} [Fintype Ω] {n : ℕ}
def estimate (z : Ω → ℝ) (x : Fin n → Ω) := (∑ i, z (x i)) / (n+√n)
def constantRisk (n : ℕ) := 1/(1+√n)^2
end
end SharpATE
namespace SharpATE
open Clip
noncomputable section
variable {Ω : Type} [Fintype Ω]
def arm (a : Ω → Bool) (o : Ω) : ℝ := if a o then 1 else -1
def signal (a : Ω → Bool) (y : Ω → ℝ) (o : Ω) := arm a o * (2*y o-1)
def ate (p : Ω → ℝ) (a : Ω → Bool) (y : Ω → ℝ) :=
  2 * ∑ o, p o * (arm a o * y o)
def trial (p : Ω → ℝ) (a : Ω → Bool) (y : Ω → ℝ) :=
  (∀ o, 0 ≤ p o) ∧ ∑ o, p o = 1 ∧ (∑ o, p o * arm a o) = 0 ∧
  ∀ o, 0 ≤ y o ∧ y o ≤ 1
def outcome (x : Cell) : ℝ := if x.2 then 1 else 0
end
end SharpATE

open Clip SharpATE
/-- B1. Finite-alphabet random design and the balanced randomized benchmark. -/
def OpenProblem : Prop :=
  (∀ {X Y Θ : Type} [Fintype X] [Fintype Y] (M : Unconditional.Study X Y Θ)
    (n : ℕ) (r : ℝ),
    (∃ k, ∀ i, Unconditional.mse M n i k ≤ r) ↔
    (∀ (F : Finset Θ) (w : F → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∑ i, w i * Unconditional.mse M n i.val (Unconditional.posterior M n F w) ≤ r)) ∧
  (∀ {Ω : Type} [Fintype Ω] (a : Ω → Bool) (y p : Ω → ℝ), trial p a y → ∀ n : ℕ, 0 < n →
    ∑ x, draws n p x * (estimate (signal a y) x-ate p a y)^2 ≤ constantRisk n) ∧
  (∀ n : ℕ, 0 < n → ∀ g : (Fin n → Cell) → ℝ,
    ∃ p, trial p Prod.fst outcome ∧ constantRisk n ≤
      ∑ x, draws n p x * (g x-ate p Prod.fst outcome)^2)
end Boundless.Curated.CS_H_CI_0018
