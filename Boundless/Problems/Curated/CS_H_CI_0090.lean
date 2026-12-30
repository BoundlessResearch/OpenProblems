import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0090. Minimax width for two-phase causal audits.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0090
open Finset
variable {I : Type} [Fintype I]

def cost (c a : I → ℝ) := ∑ i, c i*a i
def feasible (c : I → ℝ) (B : ℝ) (a : I → ℝ) :=
  (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ cost c a ≤ B
def allocation (r : I → ℝ) (t u : ℝ) (i : I) :=
  if t < r i then 1 else if r i = t then u else 0

def gain (d a : I → ℝ) := ∑ i, d i*a i
def dual (c d : I → ℝ) (B t : ℝ) := t*B + ∑ i, max 0 (d i-t*c i)

/-- A phase-one record contains treatment and the factual response.
Validation reveals the latent stratum, narrowing the range of the
unobserved potential response. -/
structure Audit (I Z : Type) where
  treated : I → Bool
  factual : I → ℝ
  weight : I → ℝ
  low : I → Z → ℝ
  high : I → Z → ℝ
  priorL : I → ℝ
  priorH : I → ℝ

variable {Z : Type}
def valid (D : Audit I Z) :=
  (∀ i, 0 ≤ D.weight i) ∧ (∑ i, D.weight i) = 1 ∧
  (∀ i z, D.priorL i ≤ D.low i z ∧ D.low i z ≤ D.high i z ∧ D.high i z ≤ D.priorH i) ∧
  (∀ i, ∃ z, D.low i z = D.priorL i) ∧ (∀ i, ∃ z, D.high i z = D.priorH i)
def effect (D : Audit I Z) (q : I → ℝ) :=
  ∑ i, D.weight i * (if D.treated i then D.factual i-q i else q i-D.factual i)
def possible (D : Audit I Z) (z : I → Z) (s : I → Bool) (q : I → ℝ) :=
  ∃ u : I → Z, (∀ i, s i = true → u i = z i) ∧
    ∀ i, q i ∈ Set.Icc (D.low i (u i)) (D.high i (u i))
def span (D : Audit I Z) (i : I) (z : Z) := D.high i z-D.low i z
def base (D : Audit I Z) (i : I) := D.priorH i-D.priorL i
def realized (D : Audit I Z) (z : I → Z) (s : I → Bool) :=
  ∑ i, D.weight i * (if s i then span D i (z i) else base D i)
def expected (D : Audit I Z) (z : I → Z) (a : I → ℝ) :=
  ∑ i, D.weight i * ((1-a i)*base D i + a i*span D i (z i))
def savings (D : Audit I Z) (z : I → Z) (i : I) :=
  D.weight i * (base D i-span D i (z i))
def baseline (D : Audit I Z) := ∑ i, D.weight i * base D i

def marginal {K : Type} [Fintype K] (p : K → ℝ) (s : K → I → Bool) (i : I) :=
  ∑ k, p k*(if s k i then 1 else 0 : ℝ)

def coin (u : ℝ) (b : Bool) := if b then u else 1-u
def masks (r : I → ℝ) (t : ℝ) (b : Bool) (i : I) :=
  if t < r i then true else if r i = t then b else false

/-- C12 for a finite cohort with unrestricted combinations of latent
strata, known counterfactual ranges, and a budget in expectation.
The objective is worst-case expected sharp ATE interval width. -/
def OpenProblem : Prop :=
  ∀ {J L : Type} [Fintype J] [Fintype L] [Nonempty L]
    (D : Audit J L) (c : J → ℝ) (B : ℝ), valid D → (∀ i, 0 < c i) →
    0 ≤ B → B ≤ (∑ i, c i) →
    (∀ z s, (∃ l r, possible D z s l ∧ possible D z s r ∧
      effect D r - effect D l = realized D z s) ∧
      ∀ l r, possible D z s l → possible D z s r →
        effect D r - effect D l ≤ realized D z s) ∧
    (∀ {K : Type} [Fintype K] (p : K → ℝ) (s : K → J → Bool),
      (∀ k, 0 ≤ p k) → (∑ k, p k) = 1 → ∀ z,
      ∑ k, p k*realized D z (s k) = expected D z (marginal p s)) ∧
    ∃ z : J → L, (∀ i v, span D i v ≤ span D i (z i)) ∧
      let d := savings D z
      let r := fun i => d i / c i
      ∃ t u : ℝ, 0 ≤ t ∧ u ∈ Set.Icc (0:ℝ) 1 ∧
        let a := allocation r t u
        let V := baseline D - dual c d B t
        feasible c B a ∧ cost c a = B ∧
        (∀ k, 0 ≤ coin u k) ∧ (∑ k, coin u k) = 1 ∧
        marginal (coin u) (masks r t) = a ∧
        expected D z a = V ∧ (∀ v, expected D v a ≤ V) ∧
        (∀ b, feasible c B b → V ≤ expected D z b) ∧
        ∀ f b, feasible c B b → (∀ g, feasible c B g → gain f g ≤ gain f b) →
          ∀ v, expected D v b ≤ V + ∑ i, |d i-f i|

end Boundless.Curated.CS_H_CI_0090
