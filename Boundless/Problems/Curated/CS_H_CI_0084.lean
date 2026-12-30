import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Boundless.Curated.CS_H_CI_0084
namespace Clip
open Real
noncomputable section
variable {X : Type} [Fintype X]
def err (p g : X → ℝ) (x : ℝ) := ∑ i, p i * (g i-x)^2
end
end Clip
-- Bin Huang, ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
namespace RD
noncomputable section
open Real Clip
abbrev Cell := Bool × Bool
variable {n : ℕ}
def joint (p : Fin n → Cell → ℝ) (x : Fin n → Cell) := ∏ i, p i (x i)
def takeup (d x : ℝ) := if x < 0 then 0 else d
def localCount (X : Fin n → ℝ) (h : ℝ) : ℝ :=
  ∑ i, if 0 ≤ X i ∧ X i < h then (1:ℝ) else 0
open Filter Topology
def meanY (K : ℝ → Cell → ℝ) (x : ℝ) := K x (true,true) + K x (false,true)
def meanD (K : ℝ → Cell → ℝ) (x : ℝ) := K x (true,true) + K x (true,false)
def sides (m : ℝ → ℝ) (l r : ℝ) :=
  Tendsto m (𝓝[<] 0) (𝓝 l) ∧ Tendsto m (𝓝[>] 0) (𝓝 r)
def regularSide (m : ℝ → ℝ) :=
  ∃ slope : ℝ → ℝ, ∀ x y, 0 ≤ x → 0 ≤ y →
    |m y - m x - slope x * (y-x)| ≤ (y-x)^2/4
def piece (m : ℝ → ℝ) (l r : ℝ) :=
  sides m l r ∧ regularSide m ∧ regularSide (fun x => if x = 0 then l else m (-x))
def admissible (K : ℝ → Cell → ℝ) (d t : ℝ) :=
  (∀ x c, 0 ≤ K x c) ∧ (∀ x, ∑ c, K x c = 1) ∧
  ∃ yl yr dl dr, piece (meanY K) yl yr ∧ piece (meanD K) dl dr ∧
    dr - dl = d ∧ (yr - yl)/(dr-dl) = t
end
end RD
open RD
/-- A14. Fixed real scores, binary treatment and outcome, one-sided quadratic remainders. -/
def OpenProblem : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (X : Fin n → ℝ) (d : ℝ), 0 < d → d ≤ 1 →
    (let h := (n:ℝ)^(-1/5:ℝ); localCount X h ≤ 2*n*h) →
    ∀ g : (Fin n → Cell) → ℝ,
    ∃ K t, admissible K d t ∧ (∀ x, meanD K x = takeup d x) ∧ (n:ℝ)^(-4/5:ℝ)/128 ≤
      Clip.err (joint (fun i => K (X i))) g t
end Boundless.Curated.CS_H_CI_0084
