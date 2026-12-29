import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! CS-J-FAIR-0012. Online regret with cumulative parity deadlines.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0012
open Finset
variable {X G : Type} [Fintype X]

def law (w : X → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
def avg (w f : X → ℝ) := ∑ i, w i*f i
def pay (w q z : X → ℝ) := avg w (fun i => q i*z i)
def box (q : X → ℝ) := ∀ i, |q i| ≤ 1

/-- Two of the monitored groups form an equal-mass partition.
Additional monitored groups may overlap. -/
def balanced (w : X → ℝ) (A : G → X → ℝ) :=
  ∃ a b : G, ∃ v : X → ℝ, (∀ i, |v i| = 1) ∧
    ∀ i, A a i - A b i = 2*w i*v i

def allowed (A : G → X → ℝ) (q : X → ℝ) (d : ℝ) :=
  box q ∧ 0 ≤ d ∧ ∀ a b, avg (A a) q - avg (A b) q ≤ 2*d

/-- cap k bounds cumulative disparity with k rounds remaining.
q and z are signed probabilities. b is twice the regret budget
plus accumulated signed payoff. -/
def play (w : X → ℝ) (A : G → X → ℝ) (cap : ℕ → ℝ) :
    ℕ → (X → ℝ) → ℝ → ℝ → Prop
  | 0,x,s,b => s ≤ cap 0 ∧ ∀ r, box r → pay w r x ≤ b
  | n+1,x,s,b => s ≤ cap (n+1) ∧ ∃ q d, allowed A q d ∧ ∀ z, box z →
      play w A cap n (fun i => x i + z i) (s+d) (b + pay w q z)

def walk : ℕ → ℝ → ℝ
  | 0,t => |t|
  | n+1,t => (walk n (t+1)+walk n (t-1))/2

def level (cap : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0,t => walk 0 t - cap 0
  | n+1,t => max (walk (n+1) t - cap (n+1)) (level cap n (t+1))

def totalCap (n : ℕ) (g : ℝ) (k : ℕ) := if k < n then g else 0

def linearCap (n : ℕ) (g : ℝ) (k : ℕ) := ((n:ℝ)-k)*g

def delay (k : ℕ) : ℝ := if k < 2 then 5/2 else 0

/-- Exact minimax threshold against unrestricted fixed predictions
under simultaneous cumulative demographic parity constraints.
The group collection includes one balanced partition. -/
def OpenProblem : Prop :=
  ∀ (X G : Type) [Fintype X] (w : X → ℝ) (A : G → X → ℝ),
    law w → (∀ a, law (A a)) → balanced w A →
    (∀ (n : ℕ) (cap : ℕ → ℝ) (R : ℝ), Antitone cap → cap n = 0 →
      (play w A cap n 0 0 (2*R) ↔ level cap n 0 ≤ 2*R)) ∧
    (∀ (n : ℕ) (g R : ℝ), 0 ≤ g →
      (play w A (totalCap n g) n 0 0 (2*R) ↔ max (walk n 0) ((n:ℝ)-g) ≤ 2*R)) ∧
    (∀ (n : ℕ) (g R : ℝ), 0 ≤ g →
      (play w A (linearCap n g) n 0 0 (2*R) ↔ max (walk n 0) ((n:ℝ)-n*g) ≤ 2*R)) ∧
    (∀ R : ℝ, (play w A (totalCap 4 (5/2)) 4 0 0 (2*R) ↔ 3/4 ≤ R) ∧
      (play w A delay 4 0 0 (2*R) ↔ 1 ≤ R))

end Boundless.Curated.CS_J_FAIR_0012
