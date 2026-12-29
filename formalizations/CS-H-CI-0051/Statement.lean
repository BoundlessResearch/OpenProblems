import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0051. Calibration from a binary proxy.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0051
open Finset
variable {S : Type} [Fintype S]
def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def mean (ν f : S → ℝ) := ∑ x, ν x * f x

abbrev Obs := Bool × Bool
def sign (o : Obs) : ℝ := if o.1 = o.2 then 1 else -1
def channel (a : ℝ) (u b : Bool) : ℝ := (1+a*sign (u,b))/2
def law (d t : ℝ) (o : Obs) := ∑ u : Bool, channel t u o.1 * channel d u o.2 / 2
def gamma (t : ℝ) := (1+t)/(1-t)

def odds (t : ℝ) (u : Bool) := channel t u true / channel t u false
def estimate {n : ℕ} (d M ε : ℝ) (x : Fin n → Obs) :=
  min M (max 0 ((∑ i, sign (x i))/((n:ℝ)*d)+ε))
def selectGamma {n : ℕ} (d M ε : ℝ) (x : Fin n → Obs) := gamma (estimate d M ε x)
def failure {n : ℕ} (d M ε t : ℝ) (x : Fin n → Obs) : ℝ :=
  if gamma t ≤ selectGamma d M ε x ∧ selectGamma d M ε x ≤ gamma (min M (t+2*ε))
  then 0 else 1

/-- F6 in a single stratum with a binary calibration proxy.
The sample consists of treatment and proxy pairs. The hidden bit is
integrated out. The testing clauses give necessary sample sizes. The final clause bounds
the diameter when two proxy strengths are unknown and bounded below. -/
def OpenProblem : Prop :=
  (∀ t b, (∑ u, channel t u b / 2) = 1/2) ∧
  (∀ d t : ℝ, 0 ≤ d → d ≤ 1 → 0 ≤ t → t < 1 →
    (∀ x, 0 ≤ law d t x) ∧ ∑ x, law d t x = 1) ∧
  (∀ t G : ℝ, 0 ≤ t → t < 1 → 1 ≤ G →
    ((∀ u, 1/G ≤ odds t u ∧ odds t u ≤ G) ↔ gamma t ≤ G)) ∧
  (∀ d t a b : ℝ, d*t = a*b → law d t = law a b) ∧
  (∀ (n : ℕ) (d M ε t α : ℝ), 0 < d → d ≤ 1 → 0 ≤ t → t ≤ M → M < 1 →
    0 < ε → 0 < α → α < 1 → 0 < (n:ℝ) → 1 ≤ α*n*(d*ε)^2 →
    mean (iid n (law d t)) (failure d M ε t) ≤ α) ∧
  (∀ (n : ℕ) (d M ε t α β : ℝ), 0 ≤ d → d ≤ 1 → 0 < ε → 2*ε < t → t ≤ M →
    M < 1 → 0 ≤ α → 0 ≤ β → α+β < 3/4 → ∀ T : (Fin n → Obs) → ℝ,
    mean (iid n (law d 0)) (fun x => if T x ≤ gamma (2*ε) then 0 else 1) ≤ α →
    mean (iid n (law d t)) (fun x => if T x < gamma t then 1 else 0) ≤ β →
    1/16 < (n:ℝ)*(d*t)^2) ∧
  (∀ (d t : ℝ) (n : ℕ) (α β : ℝ), 0 ≤ d → d ≤ 1 → 0 < t → t < 1 →
    0 ≤ α → 0 ≤ β → α+β < 3/4 →
    ∀ test : (Fin n → Obs) → ℝ, (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
    mean (iid n (law d 0)) test ≤ α →
    mean (iid n (law d t)) (fun x => 1-test x) ≤ β →
    1/16 < (n:ℝ)*(d*t)^2) ∧
  (∀ {l a b A B t s δ η : ℝ}, 0 < l → l ≤ A → l ≤ B →
    0 ≤ t → 0 ≤ δ → 0 ≤ η → s*A ≤ t*a+δ → s*B ≤ t*b+δ →
    a*b ≤ A*B+η → s ≤ t + δ/l + t*η/l^2)

end Boundless.Curated.CS_H_CI_0051
