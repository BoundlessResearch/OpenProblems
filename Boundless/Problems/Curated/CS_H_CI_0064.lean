import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0064. Mean shifts under marginal response odds bounds.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0064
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
def lo (G x : ℝ) := 1-hi G (1-x)
variable [Fintype I]
/-- w consists of the gaps between successive outcome levels. -/
def shift (w p q : I → ℝ) := ∑ i, w i*(q i-p i)
def lower (w p : I → ℝ) (G : ℝ) := shift w p (fun i => lo G (p i))
def upper (w p : I → ℝ) (G : ℝ) := shift w p (fun i => hi G (p i))
def width (w p : I → ℝ) (G : ℝ) := upper w p G - lower w p G
def covers (w p : I → ℝ) (a b G : ℝ) :=
  1 ≤ G ∧ lower w p G ≤ a ∧ b ≤ upper w p G

/-- C9, additive mean adjustment within a stratum, finite ordered
outcomes. Includes calibrated selection and the obstruction to choosing
a universally valid finite sensitivity factor from observed tails. -/
def OpenProblem : Prop :=
  (∀ G x y : ℝ, 1 ≤ G → 0 < y → (band G x y ↔ 1/G ≤ x/y ∧ x/y ≤ G)) ∧
  ∀ {J : Type} [LinearOrder J] [Fintype J] (w p : J → ℝ),
    tails p → (∀ i, 0 ≤ w i) →
    (∀ G : ℝ, 1 ≤ G →
      model G p (fun i => lo G (p i)) ∧ model G p (fun i => hi G (p i)) ∧
      ∀ d : ℝ, (∃ q, model G p q ∧ shift w p q = d) ↔
        lower w p G ≤ d ∧ d ≤ upper w p G) ∧
    width w p 1 = 0 ∧
    (∀ G H : ℝ, 1 ≤ G → G ≤ H → width w p G ≤ width w p H) ∧
    (∀ a b : ℝ, a ≤ b → (∃ G, covers w p a b G) →
      ∃ G, covers w p a b G ∧
        (∀ d ∈ Set.Icc a b, ∃ q, model G p q ∧ shift w p q = d) ∧
        ∀ H, covers w p a b H → G ≤ H ∧ width w p G ≤ width w p H) ∧
    ((∃ i, 0 < w i ∧ 0 < p i ∧ p i < 1) →
      ∀ G H : ℝ, 1 ≤ G → G < H →
        ∃ q, model H p q ∧ upper w p G < shift w p q)

end Boundless.Curated.CS_H_CI_0064
