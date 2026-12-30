import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-! Fair OP-D4. Robust group floors in dynamical systems.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0033
variable {X A W G : Type}
abbrev State (X G : Type) := X × (G → ℝ) × ℝ

structure Model (X A W G : Type) where
  next : X → A → W → X
  earn : X → A → W → G → ℝ

variable (m : Model X A W G)

def step (y : State X G) (a : A) (w : W) : State X G :=
  (m.next y.1 a w, fun g => y.2.1 g + m.earn y.1 a w g - y.2.2, y.2.2)

def fair (y : State X G) := ∀ g, 0 ≤ y.2.1 g

def viable : ℕ → Set (State X G)
  | 0 => {y | fair y}
  | n+1 => {y | fair y ∧ ∃ a, ∀ w, step m y a w ∈ viable n}

def kernel := ⋂ n, viable m n

abbrev Policy (X A W G : Type) := List W → State X G → A

def run (π : Policy X A W G) (y : State X G) : List W → State X G
  | [] => y
  | w :: h => step m (run π y h) (π h (run π y h)) w

def wins (π : Policy X A W G) (y : State X G) :=
  ∀ h, fair (run m π y h)

def rates (x : X) (b : G → ℝ) := {r : ℝ | ∃ π, wins m π (x,b,r)}

def horizon (x : X) (b : G → ℝ) (n : ℕ) := {r : ℝ | (x,b,r) ∈ viable m (n+1)}

variable [TopologicalSpace X] [TopologicalSpace A]

def regular :=
  ∀ w : W, Continuous (fun p : X × A => m.next p.1 p.2 w) ∧
    ∀ g, Continuous (fun p : X × A => m.earn p.1 p.2 w g)

namespace Trap

def system : Model (Option Bool) Bool Unit Bool where
  next x a _ := some (x.getD a)
  earn x a _ g := match x with
    | none => if a && g then 1 else 2
    | some t => if t then 1 else 0

def initial (r : ℝ) : State (Option Bool) Bool := (none,fun _ => 0,r)

end Trap

/-- Maximize the common cumulative group reward floor with given initial
credits, after every history of disturbances. Policies may use the whole
history (newest disturbance first). One stationary rule on the augmented
state realizes every feasible guarantee. The final example separates
maximizing the immediate minimum from protecting the long run. -/
def OpenProblem : Prop :=
  (∀ (X A W G : Type) [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] [Nonempty W] [Nonempty G] (m : Model X A W G), regular m →
    (∀ n y, y ∈ viable m n ↔ ∃ π, ∀ h : List W, h.length ≤ n → fair (run m π y h)) ∧
    (∀ π y, wins m π y ↔ ∀ h, run m π y h ∈ kernel m) ∧
    (∃ f : State X G → A, ∀ y, wins m (fun _ => f) y ↔ y ∈ kernel m) ∧
    (∀ x b, rates m x b = ⋂ n, horizon m x b n) ∧
    (∀ x b, (∀ g, 0 ≤ b g) → ∀ L U : ℝ,
      (∀ z a w g, L ≤ m.earn z a w g ∧ m.earn z a w g ≤ U) →
      (∀ n, IsGreatest (horizon m x b n) (sSup (horizon m x b n))) ∧
      IsGreatest (rates m x b) (sInf (Set.range fun n => sSup (horizon m x b n))))) ∧
  IsGreatest (rates Trap.system none (fun _ => 0)) 1 ∧
  (∀ π r, wins Trap.system π (Trap.initial r) → 0 < r → π [] (Trap.initial r) = true)

end Boundless.Curated.CS_J_FAIR_0033
