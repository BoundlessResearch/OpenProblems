import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0035. Transport rates under subgroup reweighting.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0035
open Finset
variable {I : Type} [Fintype I]

def prob (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def valid (p r : I → ℝ) := prob p ∧ (∀ i, 0 ≤ r i) ∧ ∑ i, p i*r i = 1
def energy (p d : I → ℝ) := ∑ i, p i*(d i)^2
def mass (p r d : I → ℝ) := ∑ i, p i*r i*d i
def direction (r : I → ℝ) (t : ℝ) (i : I) := min 1 (t*r i)
def admissible (n : ℕ) (p d : I → ℝ) :=
  (∀ i, d i ∈ Set.Icc (0:ℝ) 1) ∧ n*energy p d ≤ 1

def trim (r d : I → ℝ) (i : I) := r i*(1-d i)

def tuned (n : ℕ) (p r d : I → ℝ) :=
  admissible n p d ∧ energy p (trim r d) ≤ n*(mass p r d)^2

variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

abbrev Obs (I : Type) := I × Bool × Bool
abbrev Response (I : Type) := I → Bool → ℝ
def allowed (m : Response I) := ∀ i b, m i b ∈ Set.Icc (0:ℝ) 1
def law (p : I → ℝ) (m : Response I) (o : Obs I) :=
  p o.1/2 * (if o.2.2 then m o.1 o.2.1 else 1-m o.1 o.2.1)
def target (p r : I → ℝ) (m : Response I) :=
  ∑ i, p i*r i*(m i true-m i false)
def score (r d : I → ℝ) (o : Obs I) :=
  if o.2.1 = o.2.2 then trim r d o.1 else -trim r d o.1
def estimator (n : ℕ) (r d : I → ℝ) (x : Fin n → Obs I) :=
  (∑ j, score r d (x j))/n
def risk (n : ℕ) (p r : I → ℝ) (m : Response I) (T : (Fin n → Obs I) → ℝ) :=
  ∑ x, iid n (law p m) x*(T x-target p r m)^2

/-- G6, finite covariate shift. The source trial randomizes equally
between two arms. Binary response laws conditional on stratum and arm
transport to the target. Both stratum distributions are known. -/
def OpenProblem : Prop :=
  ∀ {J : Type} [Fintype J] (n : ℕ) (p r : J → ℝ), 0 < n → valid p r →
    (∃ t : ℝ, 0 ≤ t ∧ tuned n p r (direction r t)) ∧
    (∀ d, tuned n p r d →
      (∀ m, allowed m → risk n p r m (estimator n r d) ≤ 4*(mass p r d)^2) ∧
      (∀ T R, (∀ m, allowed m → risk n p r m T ≤ R) → 3*(mass p r d)^2 ≤ 256*R) ∧
      ∀ s L U, valid p s → 0 ≤ L → 0 ≤ U → (∀ i, L*r i ≤ s i ∧ s i ≤ U*r i) →
        (∀ m, allowed m → risk n p s m (estimator n s d) ≤ 4*(U*mass p r d)^2) ∧
        ∀ T R, (∀ m, allowed m → risk n p s m T ≤ R) → 3*(L*mass p r d)^2 ≤ 256*R) ∧
    ∀ a : ℝ, 0 < a → (∀ i, r i = 0 ∨ r i = 1/a) →
      (∃ T, ∀ m, allowed m → risk n p r m T ≤ 4*min 1 (1/(n*a))) ∧
      ∀ T R, (∀ m, allowed m → risk n p r m T ≤ R) → 3*min 1 (1/(n*a)) ≤ 256*R

end Boundless.Curated.CS_H_CI_0035
