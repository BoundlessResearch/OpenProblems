import Std

namespace FiniteTreatmentEffect

-- x counts successes under treatment among controls; y counts
-- successes under control among treated units.
def Compatible (t c : Nat) (x y : Nat) : Prop := x ≤ c ∧ y ≤ t

def effectSum (a b x y : Nat) : Int :=
  (a : Int) + (x : Int) - (b : Int) - (y : Int)

def SharpInterval (t c a b : Nat) (lo hi : Int) : Prop :=
  (∀ x y, Compatible t c x y →
    lo ≤ effectSum a b x y ∧ effectSum a b x y ≤ hi) ∧
  (∃ x y, Compatible t c x y ∧ effectSum a b x y = lo) ∧
  (∃ x y, Compatible t c x y ∧ effectSum a b x y = hi)

theorem sharp (t c a b : Nat) (_ha : a ≤ t) (_hb : b ≤ c)
    (_nonempty : 0 < t + c) :
    SharpInterval t c a b ((a : Int) - b - t) ((a : Int) - b + c) := by
  unfold SharpInterval Compatible effectSum
  refine ⟨?_, ⟨0, t, ?_, ?_⟩, ⟨c, 0, ?_, ?_⟩⟩
  · intro x y h
    omega
  all_goals omega

end FiniteTreatmentEffect
