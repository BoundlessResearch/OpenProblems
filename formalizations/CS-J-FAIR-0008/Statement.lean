import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! CS-J-FAIR-0008. Sharp transfer under covariate and label shifts.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0008
open Finset
variable {S : Type} [Fintype S]

def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def interior (x : ℝ) := 0 < x ∧ x < 1
def law (P : S → ℝ) := (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1

/-- P is the source law, w the likelihood ratio, y the conditional
probability of membership in the evaluation stratum, f the fixed score. -/
def shift (P w y f : S → ℝ) (m p q B : ℝ) :=
  law P ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, P i*w i) = 1 ∧
  (∀ i, unit (y i)) ∧ (∀ i, unit (f i)) ∧
  (∑ i, P i*y i) = m ∧ (∑ i, P i*y i*f i) = m*p ∧
  0 < ∑ i, P i*w i*y i ∧ (∑ i, P i*w i*y i*(f i-q)) = 0 ∧
  (∑ i, P i*(w i-1)^2) ≤ B

def den (m p q : ℝ) := p*(1-p)+(1-m)*(q-p)^2
def inside (m p q B : ℝ) := m*(q-p)^2 ≤ B*den m p q

abbrev Atom := Option Bool
def src (m p : ℝ) : Atom → ℝ
  | none => 1-m
  | some true => m*p
  | some false => m*(1-p)
def stratum : Atom → ℝ
  | none => 0
  | some _ => 1
def score : Atom → ℝ
  | some true => 1
  | _ => 0

def reachable (m p q B : ℝ) := ∃ w, shift (src m p) w stratum score m p q B

def spread (m B g : ℝ) :=
  ∃ q t, unit q ∧ unit t ∧ reachable m (1/2) q B ∧ reachable m (1/2) t B ∧ |q-t| = g

def hard (x : ℝ) := x = 0 ∨ x = 1

def labelMean (a b x : ℝ) := x*a+(1-x)*b
def disparity (a b c d x y : ℝ) := |labelMean a b x - labelMean c d y|
def radius (x t u : ℝ) := unit t ∧ |t-x| ≤ u

def conditionalGap (x y a b : ℝ) := |x*a/x-y*b/y|

/-- B bounds variance of the likelihood ratio. Stratum mass m = 1
gives demographic parity, and conditioning on positives gives equal
opportunity. Label-shift radii bound absolute prevalence changes. -/
def OpenProblem : Prop :=
  (∀ (S : Type) [Fintype S] (P w y f : S → ℝ) (m p q B : ℝ),
    0 < m → m ≤ 1 → interior p → shift P w y f m p q B → inside m p q B) ∧
  (∀ (S : Type) [Fintype S] (P y f : S → ℝ) (m p q B : ℝ),
    law P → (∀ i, hard (y i)) → (∀ i, hard (f i)) →
    (∑ i, P i*y i) = m → (∑ i, P i*y i*f i) = m*p →
    0 < m → m ≤ 1 → interior p → unit q →
    ((∃ w, shift P w y f m p q B) ↔ inside m p q B)) ∧
  (∀ m B g : ℝ, 0 < m → m ≤ 1 → 0 ≤ B → unit g →
    (spread m B g ↔ m*g^2 ≤ B*(1+(1-m)*g^2))) ∧
  (∀ a b c d x y s t u v : ℝ, radius x s u → radius y t v →
    disparity a b c d s t ≤ disparity a b c d x y + u*|a-b| + v*|c-d|) ∧
  (∀ a b u v : ℝ, unit a → unit b → unit u → unit v →
    (∀ x s t, radius x s u → radius x t v →
      disparity a b a b s t ≤ min 1 (u+v) * |a-b|) ∧
    (∃ x s t, unit x ∧ radius x s u ∧ radius x t v ∧ disparity a b a b x x = 0 ∧
      disparity a b a b s t = min 1 (u+v) * |a-b|)) ∧
  (∀ x y a b c d : ℝ, interior x → interior y →
    conditionalGap x y a c = |a-c| ∧ conditionalGap (1-x) (1-y) b d = |b-d|)

end Boundless.Curated.CS_J_FAIR_0008
