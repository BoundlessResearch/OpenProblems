import Std

namespace BoundlessResearch.LineSearchRobot

def Target : Prop :=
  ∃ pos : Nat → Int, pos 0 = 0 ∧
    (∀ t, (pos (t+1) - pos t).natAbs = 1) ∧
    ∀ x : Int, x ≠ 0 →
      ∃ t, t ≤ 9*x.natAbs ∧ pos t = x

end BoundlessResearch.LineSearchRobot
