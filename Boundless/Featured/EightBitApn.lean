import Std

namespace BoundlessResearch.APNByte

abbrev ByteValue := BitVec 8

def differenceCount (f : ByteValue → ByteValue) (a b : ByteValue) : Nat :=
  ((List.range 256).filter fun k =>
    let x := BitVec.ofNat 8 k
    (f x ^^^ f (x ^^^ a)) == b).length

def Attainable (bound : Nat) : Prop :=
  ∃ f : ByteValue → ByteValue,
    (∀ x y, f x = f y → x = y) ∧
    ∀ a b, a ≠ 0 → differenceCount f a b ≤ bound

def Goal : Prop := Attainable 2

end BoundlessResearch.APNByte
