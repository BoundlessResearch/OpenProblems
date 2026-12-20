import Std

namespace BoundlessResearch.TwoPixelCut

def representable (e : Bool → Bool → Int) : Prop :=
  ∃ (u v : Bool → Int) (cap : Nat), ∀ x y,
    e x y = u x + v y + (if x && !y then Int.ofNat cap else 0)

def Target : Prop :=
  ∀ e : Bool → Bool → Int, representable e ↔
    e false false + e true true ≤ e false true + e true false

end BoundlessResearch.TwoPixelCut
