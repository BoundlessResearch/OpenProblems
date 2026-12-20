import Std

namespace BoundlessResearch.RasterLineError

def pixel (w h : Int) : Nat → Int × Int
  | 0 => (0, 0)
  | x+1 =>
    let prev := pixel w h x
    let e := prev.2 + 2*h
    if w ≤ e then (prev.1 + 1, e - 2*w) else (prev.1, e)

def Target : Prop :=
  ∀ w h x : Nat, 0 < w → h ≤ w → x ≤ w →
    let y := (pixel (Int.ofNat w) (Int.ofNat h) x).1
    (2 * (Int.ofNat w * y - Int.ofNat x * Int.ofNat h)).natAbs ≤ w

end BoundlessResearch.RasterLineError
