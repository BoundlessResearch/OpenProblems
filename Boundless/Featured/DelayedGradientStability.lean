import Std

namespace DelayedGradientStability

def Trajectory (g : Rat) (x : Nat → Rat) : Prop :=
  ∀ t, x (t + 2) = x (t + 1) - g * x t

def Stable (g : Rat) : Prop :=
  ∀ x, Trajectory g x → ∀ e : Rat, 0 < e →
    ∃ N, ∀ t, N ≤ t → -e < x t ∧ x t < e

def StabilityThreshold : Prop :=
  ∀ g : Rat, Stable g ↔ 0 < g ∧ g < 1

end DelayedGradientStability
