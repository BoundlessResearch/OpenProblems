import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Fair OP-E1. Exact population accuracy cost of adding false positive
parity to equal opportunity. Bin Huang (@benny108) with OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0049
open Finset
variable {G : Type}

def rate (x : ℝ) : Prop := x ∈ Set.Icc (0:ℝ) 1

/-- R i t f means that group i can realize TPR t and FPR f.
The attained lower ROC boundary is a. Mixing with a coin and scaling
toward the zero predictor give the last two conditions. -/
def model (R : G → ℝ → ℝ → Prop) (a : G → ℝ → ℝ) : Prop :=
  ∀ i t, rate t →
    0 ≤ a i t ∧ a i t ≤ t ∧
    (∀ f, R i t f → a i t ≤ f ∧ f ≤ 1) ∧
    (∀ f, a i t ≤ f → f ≤ t → R i t f) ∧
    (∀ u, rate u → a i (u*t) ≤ u*a i t)

def loss [Fintype G] (P : ℝ) (n : G → ℝ) (t : ℝ) (f : G → ℝ) :=
  P*(1-t) + ∑ i, n i * f i

/-- e = 1 imposes only equal opportunity. e = 0 gives equalized odds. -/
def feasible [Fintype G] (P : ℝ) (n : G → ℝ) (R : G → ℝ → ℝ → Prop)
    (e b : ℝ) : Prop :=
  ∃ t, rate t ∧ ∃ f, (∀ i, R i t (f i)) ∧
    (∀ i k, f i - f k ≤ e) ∧ loss P n t f ≤ b

def uniformCost [Fintype G] (P : ℝ) (n : G → ℝ) (e c : ℝ) : Prop :=
  ∀ R a, model R a → ∀ b, feasible P n R 1 b → feasible P n R e (b+c)

def OpenProblem : Prop :=
  ∀ (G : Type) [Fintype G] (P : ℝ) (n : G → ℝ) (j : G),
    0 < P → (∀ i, 0 < n i) → P + ∑ i, n i = 1 → (∀ i, n j ≤ n i) →
    let N := ∑ i, n i
    (∀ R a, model R a → ∀ e, rate e → ∀ b,
      feasible P n R e b ↔
      ∃ t, rate t ∧ ∃ k, (∀ i, a i t ≤ a k t) ∧
        loss P n t (fun i => max (a i t) (a k t - e)) ≤ b) ∧
    (∀ e, rate e → ∀ c, uniformCost P n e c ↔
      0 ≤ c ∧ ∀ F, e ≤ F → F ≤ 1 → n j*F ≤ P →
        (N-n j)*(F-e) ≤ c ∨ (P-n j*F)*(F-e) ≤ c*F) ∧
    (∀ c, uniformCost P n 0 c ↔ (N-n j) * (min P N / N) ≤ c)

end Boundless.Curated.CS_J_FAIR_0049
