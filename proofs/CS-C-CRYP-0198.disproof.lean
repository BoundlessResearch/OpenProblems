import Boundless.Problems.Curated.SwappedInverseCBoomerangFive
import Mathlib.Tactic.Ring

namespace SwappedInverseDisproof

open Boundless.Problems.Curated.SwappedInverseCBoomerangFive

private structure GF128 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
deriving DecidableEq

private def GF128.zero : GF128 := ⟨false, false, false, false, false, false, false⟩

private def GF128.one : GF128 := ⟨true, false, false, false, false, false, false⟩

private def GF128.add (x y : GF128) : GF128 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3,
   xor x.b4 y.b4, xor x.b5 y.b5, xor x.b6 y.b6⟩

private def GF128.mulT (x : GF128) : GF128 :=
  ⟨x.b6, xor x.b0 x.b6, x.b1, x.b2, x.b3, x.b4, x.b5⟩

private def GF128.scale (c : Bool) (x : GF128) : GF128 :=
  if c then x else GF128.zero

private def GF128.mul (x y : GF128) : GF128 :=
  let y1 := GF128.mulT y
  let y2 := GF128.mulT y1
  let y3 := GF128.mulT y2
  let y4 := GF128.mulT y3
  let y5 := GF128.mulT y4
  let y6 := GF128.mulT y5
  GF128.add (GF128.scale x.b0 y)
    (GF128.add (GF128.scale x.b1 y1)
      (GF128.add (GF128.scale x.b2 y2)
        (GF128.add (GF128.scale x.b3 y3)
          (GF128.add (GF128.scale x.b4 y4)
            (GF128.add (GF128.scale x.b5 y5) (GF128.scale x.b6 y6))))))

private def GF128.sq (x : GF128) : GF128 :=
  ⟨x.b0, x.b4, xor x.b1 x.b4, x.b5, xor x.b2 x.b5, x.b6, xor x.b3 x.b6⟩


private def GF128.inv : GF128 → GF128
  | ⟨false, false, false, false, false, false, false⟩ =>
    ⟨false, false, false, false, false, false, false⟩
  | ⟨true, false, false, false, false, false, false⟩ =>
    ⟨true, false, false, false, false, false, false⟩
  | ⟨false, true, false, false, false, false, false⟩ =>
    ⟨true, false, false, false, false, false, true⟩
  | ⟨true, true, false, false, false, false, false⟩ =>
    ⟨false, true, true, true, true, true, true⟩
  | ⟨false, false, true, false, false, false, false⟩ =>
    ⟨true, false, false, false, false, true, true⟩
  | ⟨true, false, true, false, false, false, false⟩ =>
    ⟨false, true, false, true, false, true, false⟩
  | ⟨false, true, true, false, false, false, false⟩ =>
    ⟨true, true, true, true, true, true, false⟩
  | ⟨true, true, true, false, false, false, false⟩ =>
    ⟨false, true, true, false, true, true, false⟩
  | ⟨false, false, false, true, false, false, false⟩ =>
    ⟨true, false, false, false, true, true, true⟩
  | ⟨true, false, false, true, false, false, false⟩ =>
    ⟨false, true, false, false, true, false, false⟩
  | ⟨false, true, false, true, false, false, false⟩ =>
    ⟨true, false, true, false, true, false, false⟩
  | ⟨true, true, false, true, false, false, false⟩ =>
    ⟨false, true, false, true, false, false, true⟩
  | ⟨false, false, true, true, false, false, false⟩ =>
    ⟨false, true, true, true, true, false, true⟩
  | ⟨true, false, true, true, false, false, false⟩ =>
    ⟨true, true, true, true, false, false, true⟩
  | ⟨false, true, true, true, false, false, false⟩ =>
    ⟨true, true, false, true, true, false, false⟩
  | ⟨true, true, true, true, false, false, false⟩ =>
    ⟨true, true, true, false, false, true, true⟩
  | ⟨false, false, false, false, true, false, false⟩ =>
    ⟨true, false, false, true, true, true, true⟩
  | ⟨true, false, false, false, true, false, false⟩ =>
    ⟨false, false, true, true, true, false, true⟩
  | ⟨false, true, false, false, true, false, false⟩ =>
    ⟨true, false, false, true, false, false, false⟩
  | ⟨true, true, false, false, true, false, false⟩ =>
    ⟨false, false, false, false, true, true, true⟩
  | ⟨false, false, true, false, true, false, false⟩ =>
    ⟨true, true, false, true, false, false, true⟩
  | ⟨true, false, true, false, true, false, false⟩ =>
    ⟨false, true, false, true, false, false, false⟩
  | ⟨false, true, true, false, true, false, false⟩ =>
    ⟨true, false, true, false, false, true, false⟩
  | ⟨true, true, true, false, true, false, false⟩ =>
    ⟨false, false, true, false, false, false, true⟩
  | ⟨false, false, false, true, true, false, false⟩ =>
    ⟨true, true, true, true, false, true, false⟩
  | ⟨true, false, false, true, true, false, false⟩ =>
    ⟨true, true, false, false, false, true, false⟩
  | ⟨false, true, false, true, true, false, false⟩ =>
    ⟨false, true, true, false, false, true, true⟩
  | ⟨true, true, false, true, true, false, false⟩ =>
    ⟨false, true, true, true, false, false, false⟩
  | ⟨false, false, true, true, true, false, false⟩ =>
    ⟨false, false, true, true, false, false, true⟩
  | ⟨true, false, true, true, true, false, false⟩ =>
    ⟨true, true, true, false, false, false, true⟩
  | ⟨false, true, true, true, true, false, false⟩ =>
    ⟨false, true, false, false, true, true, true⟩
  | ⟨true, true, true, true, true, false, false⟩ =>
    ⟨false, true, true, true, false, true, true⟩
  | ⟨false, false, false, false, false, true, false⟩ =>
    ⟨true, false, true, true, true, true, true⟩
  | ⟨true, false, false, false, false, true, false⟩ =>
    ⟨true, true, false, true, true, false, true⟩
  | ⟨false, true, false, false, false, true, false⟩ =>
    ⟨false, true, true, true, false, true, false⟩
  | ⟨true, true, false, false, false, true, false⟩ =>
    ⟨true, false, false, true, true, false, false⟩
  | ⟨false, false, true, false, false, true, false⟩ =>
    ⟨true, false, true, false, false, false, true⟩
  | ⟨true, false, true, false, false, true, false⟩ =>
    ⟨false, true, true, false, true, false, false⟩
  | ⟨false, true, true, false, false, true, false⟩ =>
    ⟨false, false, false, true, true, true, false⟩
  | ⟨true, true, true, false, false, true, false⟩ =>
    ⟨true, false, true, true, true, true, false⟩
  | ⟨false, false, false, true, false, true, false⟩ =>
    ⟨false, false, true, false, false, true, true⟩
  | ⟨true, false, false, true, false, true, false⟩ =>
    ⟨true, true, true, false, true, true, true⟩
  | ⟨false, true, false, true, false, true, false⟩ =>
    ⟨true, false, true, false, false, false, false⟩
  | ⟨true, true, false, true, false, true, false⟩ =>
    ⟨false, false, false, false, false, true, true⟩
  | ⟨false, false, true, true, false, true, false⟩ =>
    ⟨true, true, false, false, true, false, true⟩
  | ⟨true, false, true, true, false, true, false⟩ =>
    ⟨true, true, false, true, true, true, true⟩
  | ⟨false, true, true, true, false, true, false⟩ =>
    ⟨false, true, false, false, false, true, false⟩
  | ⟨true, true, true, true, false, true, false⟩ =>
    ⟨false, false, false, true, true, false, false⟩
  | ⟨false, false, false, false, true, true, false⟩ =>
    ⟨false, true, true, false, true, false, true⟩
  | ⟨true, false, false, false, true, true, false⟩ =>
    ⟨false, false, true, false, true, true, true⟩
  | ⟨false, true, false, false, true, true, false⟩ =>
    ⟨false, false, false, false, true, false, true⟩
  | ⟨true, true, false, false, true, true, false⟩ =>
    ⟨false, false, true, false, true, true, false⟩
  | ⟨false, false, true, false, true, true, false⟩ =>
    ⟨true, true, false, false, true, true, false⟩
  | ⟨true, false, true, false, true, true, false⟩ =>
    ⟨true, false, false, false, true, false, true⟩
  | ⟨false, true, true, false, true, true, false⟩ =>
    ⟨true, true, true, false, false, false, false⟩
  | ⟨true, true, true, false, true, true, false⟩ =>
    ⟨false, true, true, true, true, true, false⟩
  | ⟨false, false, false, true, true, true, false⟩ =>
    ⟨false, true, true, false, false, true, false⟩
  | ⟨true, false, false, true, true, true, false⟩ =>
    ⟨false, false, true, true, true, true, false⟩
  | ⟨false, true, false, true, true, true, false⟩ =>
    ⟨false, true, false, false, false, true, true⟩
  | ⟨true, true, false, true, true, true, false⟩ =>
    ⟨true, false, false, true, false, false, true⟩
  | ⟨false, false, true, true, true, true, false⟩ =>
    ⟨true, false, false, true, true, true, false⟩
  | ⟨true, false, true, true, true, true, false⟩ =>
    ⟨true, true, true, false, false, true, false⟩
  | ⟨false, true, true, true, true, true, false⟩ =>
    ⟨true, true, true, false, true, true, false⟩
  | ⟨true, true, true, true, true, true, false⟩ =>
    ⟨false, true, true, false, false, false, false⟩
  | ⟨false, false, false, false, false, false, true⟩ =>
    ⟨true, true, true, true, true, true, true⟩
  | ⟨true, false, false, false, false, false, true⟩ =>
    ⟨false, true, false, false, false, false, false⟩
  | ⟨false, true, false, false, false, false, true⟩ =>
    ⟨false, false, true, true, false, true, true⟩
  | ⟨true, true, false, false, false, false, true⟩ =>
    ⟨false, false, true, false, true, false, true⟩
  | ⟨false, false, true, false, false, false, true⟩ =>
    ⟨true, true, true, false, true, false, false⟩
  | ⟨true, false, true, false, false, false, true⟩ =>
    ⟨false, false, true, false, false, true, false⟩
  | ⟨false, true, true, false, false, false, true⟩ =>
    ⟨true, false, true, true, false, false, true⟩
  | ⟨true, true, true, false, false, false, true⟩ =>
    ⟨true, false, true, true, true, false, false⟩
  | ⟨false, false, false, true, false, false, true⟩ =>
    ⟨true, true, false, false, false, true, true⟩
  | ⟨true, false, false, true, false, false, true⟩ =>
    ⟨true, true, false, true, true, true, false⟩
  | ⟨false, true, false, true, false, false, true⟩ =>
    ⟨true, true, false, true, false, false, false⟩
  | ⟨true, true, false, true, false, false, true⟩ =>
    ⟨false, false, true, false, true, false, false⟩
  | ⟨false, false, true, true, false, false, true⟩ =>
    ⟨false, false, true, true, true, false, false⟩
  | ⟨true, false, true, true, false, false, true⟩ =>
    ⟨false, true, true, false, false, false, true⟩
  | ⟨false, true, true, true, false, false, true⟩ =>
    ⟨true, true, true, true, true, false, true⟩
  | ⟨true, true, true, true, false, false, true⟩ =>
    ⟨true, false, true, true, false, false, false⟩
  | ⟨false, false, false, false, true, false, true⟩ =>
    ⟨false, true, false, false, true, true, false⟩
  | ⟨true, false, false, false, true, false, true⟩ =>
    ⟨true, false, true, false, true, true, false⟩
  | ⟨false, true, false, false, true, false, true⟩ =>
    ⟨false, true, false, true, true, true, true⟩
  | ⟨true, true, false, false, true, false, true⟩ =>
    ⟨false, false, true, true, false, true, false⟩
  | ⟨false, false, true, false, true, false, true⟩ =>
    ⟨true, true, false, false, false, false, true⟩
  | ⟨true, false, true, false, true, false, true⟩ =>
    ⟨true, false, true, true, false, true, true⟩
  | ⟨false, true, true, false, true, false, true⟩ =>
    ⟨false, false, false, false, true, true, false⟩
  | ⟨true, true, true, false, true, false, true⟩ =>
    ⟨true, false, true, false, true, true, true⟩
  | ⟨false, false, false, true, true, false, true⟩ =>
    ⟨false, false, false, true, false, true, true⟩
  | ⟨true, false, false, true, true, false, true⟩ =>
    ⟨true, true, false, true, false, true, true⟩
  | ⟨false, true, false, true, true, false, true⟩ =>
    ⟨false, false, true, true, true, true, true⟩
  | ⟨true, true, false, true, true, false, true⟩ =>
    ⟨true, false, false, false, false, true, false⟩
  | ⟨false, false, true, true, true, false, true⟩ =>
    ⟨true, false, false, false, true, false, false⟩
  | ⟨true, false, true, true, true, false, true⟩ =>
    ⟨false, false, false, true, true, true, true⟩
  | ⟨false, true, true, true, true, false, true⟩ =>
    ⟨false, false, true, true, false, false, false⟩
  | ⟨true, true, true, true, true, false, true⟩ =>
    ⟨false, true, true, true, false, false, true⟩
  | ⟨false, false, false, false, false, true, true⟩ =>
    ⟨true, true, false, true, false, true, false⟩
  | ⟨true, false, false, false, false, true, true⟩ =>
    ⟨false, false, true, false, false, false, false⟩
  | ⟨false, true, false, false, false, true, true⟩ =>
    ⟨false, true, false, true, true, true, false⟩
  | ⟨true, true, false, false, false, true, true⟩ =>
    ⟨false, false, false, true, false, false, true⟩
  | ⟨false, false, true, false, false, true, true⟩ =>
    ⟨false, false, false, true, false, true, false⟩
  | ⟨true, false, true, false, false, true, true⟩ =>
    ⟨false, true, true, false, true, true, true⟩
  | ⟨false, true, true, false, false, true, true⟩ =>
    ⟨false, true, false, true, true, false, false⟩
  | ⟨true, true, true, false, false, true, true⟩ =>
    ⟨true, true, true, true, false, false, false⟩
  | ⟨false, false, false, true, false, true, true⟩ =>
    ⟨false, false, false, true, true, false, true⟩
  | ⟨true, false, false, true, false, true, true⟩ =>
    ⟨false, true, false, true, false, true, true⟩
  | ⟨false, true, false, true, false, true, true⟩ =>
    ⟨true, false, false, true, false, true, true⟩
  | ⟨true, true, false, true, false, true, true⟩ =>
    ⟨true, false, false, true, true, false, true⟩
  | ⟨false, false, true, true, false, true, true⟩ =>
    ⟨false, true, false, false, false, false, true⟩
  | ⟨true, false, true, true, false, true, true⟩ =>
    ⟨true, false, true, false, true, false, true⟩
  | ⟨false, true, true, true, false, true, true⟩ =>
    ⟨true, true, true, true, true, false, false⟩
  | ⟨true, true, true, true, false, true, true⟩ =>
    ⟨true, true, false, false, true, true, true⟩
  | ⟨false, false, false, false, true, true, true⟩ =>
    ⟨true, true, false, false, true, false, false⟩
  | ⟨true, false, false, false, true, true, true⟩ =>
    ⟨false, false, false, true, false, false, false⟩
  | ⟨false, true, false, false, true, true, true⟩ =>
    ⟨false, true, true, true, true, false, false⟩
  | ⟨true, true, false, false, true, true, true⟩ =>
    ⟨true, true, true, true, false, true, true⟩
  | ⟨false, false, true, false, true, true, true⟩ =>
    ⟨true, false, false, false, true, true, false⟩
  | ⟨true, false, true, false, true, true, true⟩ =>
    ⟨true, true, true, false, true, false, true⟩
  | ⟨false, true, true, false, true, true, true⟩ =>
    ⟨true, false, true, false, false, true, true⟩
  | ⟨true, true, true, false, true, true, true⟩ =>
    ⟨true, false, false, true, false, true, false⟩
  | ⟨false, false, false, true, true, true, true⟩ =>
    ⟨true, false, true, true, true, false, true⟩
  | ⟨true, false, false, true, true, true, true⟩ =>
    ⟨false, false, false, false, true, false, false⟩
  | ⟨false, true, false, true, true, true, true⟩ =>
    ⟨false, true, false, false, true, false, true⟩
  | ⟨true, true, false, true, true, true, true⟩ =>
    ⟨true, false, true, true, false, true, false⟩
  | ⟨false, false, true, true, true, true, true⟩ =>
    ⟨false, true, false, true, true, false, true⟩
  | ⟨true, false, true, true, true, true, true⟩ =>
    ⟨false, false, false, false, false, true, false⟩
  | ⟨false, true, true, true, true, true, true⟩ =>
    ⟨true, true, false, false, false, false, false⟩
  | ⟨true, true, true, true, true, true, true⟩ =>
    ⟨false, false, false, false, false, false, true⟩


private def GF128.equiv :
    GF128 ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun x := (x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨b0, b1, b2, b3, b4, b5, b6⟩; rfl

private instance : Fintype GF128 := Fintype.ofEquiv _ GF128.equiv.symm

private lemma GF128.card_eq : Fintype.card GF128 = 2 ^ 7 := by
  rw [Fintype.card_congr GF128.equiv]
  simp only [Fintype.card_prod, Fintype.card_bool]
  rfl

private lemma bxor_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma GF128.add_assoc (x y z : GF128) :
    GF128.add (GF128.add x y) z = GF128.add x (GF128.add y z) := by
  cases x; cases y; cases z
  simp only [GF128.add, Bool.xor_assoc]

private lemma GF128.add_comm (x y : GF128) : GF128.add x y = GF128.add y x := by
  cases x; cases y
  simp only [GF128.add, Bool.xor_comm]

private lemma GF128.zero_add (x : GF128) : GF128.add GF128.zero x = x := by
  cases x
  simp only [GF128.add, GF128.zero, Bool.false_xor]

private lemma GF128.add_zero (x : GF128) : GF128.add x GF128.zero = x := by
  cases x
  simp only [GF128.add, GF128.zero, Bool.xor_false]

private lemma GF128.add_self (x : GF128) : GF128.add x x = GF128.zero := by
  cases x
  simp only [GF128.add, GF128.zero, Bool.xor_self]

private lemma GF128.mulT_add (x y : GF128) :
    GF128.mulT (GF128.add x y) = GF128.add (GF128.mulT x) (GF128.mulT y) := by
  cases x; cases y
  simp only [GF128.mulT, GF128.add, bxor_swap]

private lemma GF128.scale_add (c : Bool) (x y : GF128) :
    GF128.scale c (GF128.add x y) = GF128.add (GF128.scale c x) (GF128.scale c y) := by
  cases c
  · exact (GF128.add_zero _).symm
  · rfl

private lemma GF128.scale_xor (c1 c2 : Bool) (x : GF128) :
    GF128.scale (xor c1 c2) x = GF128.add (GF128.scale c1 x) (GF128.scale c2 x) := by
  cases c1 <;> cases c2
  · exact (GF128.add_zero _).symm
  · exact (GF128.zero_add _).symm
  · exact (GF128.add_zero _).symm
  · exact (GF128.add_self _).symm

private lemma GF128.add_swap (a b c d : GF128) :
    GF128.add (GF128.add a b) (GF128.add c d) =
      GF128.add (GF128.add a c) (GF128.add b d) := by
  rw [GF128.add_assoc, ← GF128.add_assoc b c d, GF128.add_comm b c,
    GF128.add_assoc c b d, ← GF128.add_assoc]

private lemma GF128.add7_dist (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : GF128) :
    GF128.add (GF128.add a0 b0)
      (GF128.add (GF128.add a1 b1)
        (GF128.add (GF128.add a2 b2)
          (GF128.add (GF128.add a3 b3)
            (GF128.add (GF128.add a4 b4)
              (GF128.add (GF128.add a5 b5) (GF128.add a6 b6)))))) =
    GF128.add
      (GF128.add a0 (GF128.add a1 (GF128.add a2 (GF128.add a3
        (GF128.add a4 (GF128.add a5 a6))))))
      (GF128.add b0 (GF128.add b1 (GF128.add b2 (GF128.add b3
        (GF128.add b4 (GF128.add b5 b6)))))) := by
  rw [GF128.add_swap a5 b5 a6 b6]
  rw [GF128.add_swap a4 b4]
  rw [GF128.add_swap a3 b3]
  rw [GF128.add_swap a2 b2]
  rw [GF128.add_swap a1 b1]
  rw [GF128.add_swap a0 b0]

private lemma GF128.left_distrib (x y z : GF128) :
    GF128.mul x (GF128.add y z) = GF128.add (GF128.mul x y) (GF128.mul x z) := by
  simp only [GF128.mul, GF128.mulT_add, GF128.scale_add]
  exact GF128.add7_dist _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma GF128.right_distrib (x y z : GF128) :
    GF128.mul (GF128.add x y) z = GF128.add (GF128.mul x z) (GF128.mul y z) := by
  simp only [GF128.mul, GF128.add, GF128.scale_xor]
  exact GF128.add7_dist _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma GF128.zero_mul (x : GF128) : GF128.mul GF128.zero x = GF128.zero := by
  simp only [GF128.mul, GF128.zero, GF128.scale, Bool.false_eq_true, ↓reduceIte]
  rfl

private lemma GF128.mul_zero (x : GF128) : GF128.mul x GF128.zero = GF128.zero := by
  have h1 : GF128.mulT GF128.zero = GF128.zero := rfl
  simp only [GF128.mul, h1, GF128.scale, ite_self, GF128.add_zero]

private lemma GF128.one_mul (x : GF128) : GF128.mul GF128.one x = x := by
  simp only [GF128.mul, GF128.one, GF128.scale, Bool.false_eq_true, ↓reduceIte, GF128.add_zero]

private lemma GF128.mul_mulT (x y : GF128) :
    GF128.mul x (GF128.mulT y) = GF128.mulT (GF128.mul x y) := by
  have hsc : ∀ c z, GF128.scale c (GF128.mulT z) = GF128.mulT (GF128.scale c z) := by
    intro c z; cases c <;> rfl
  simp only [GF128.mul, GF128.mulT_add, hsc]

private lemma GF128.mulT_mul (x y : GF128) :
    GF128.mul (GF128.mulT x) y = GF128.mulT (GF128.mul x y) := by
  have h7 : GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT
      (GF128.mulT (GF128.mulT (GF128.mulT y)))))) = GF128.add y (GF128.mulT y) := by
    cases y with | mk b0 b1 b2 b3 b4 b5 b6 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl
  have hsc : ∀ c z, GF128.mulT (GF128.scale c z) = GF128.scale c (GF128.mulT z) := by
    intro c z; cases c <;> rfl
  have hL : GF128.mul (GF128.mulT x) y =
      GF128.add (GF128.scale x.b6 y)
        (GF128.add (GF128.add (GF128.scale x.b0 (GF128.mulT y))
            (GF128.scale x.b6 (GF128.mulT y)))
          (GF128.add (GF128.scale x.b1 (GF128.mulT (GF128.mulT y)))
            (GF128.add (GF128.scale x.b2 (GF128.mulT (GF128.mulT (GF128.mulT y))))
              (GF128.add (GF128.scale x.b3 (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT y)))))
                (GF128.add (GF128.scale x.b4
                    (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT y))))))
                  (GF128.scale x.b5 (GF128.mulT (GF128.mulT (GF128.mulT
                    (GF128.mulT (GF128.mulT (GF128.mulT y)))))))))))) := by
    cases x; simp only [GF128.mul, GF128.mulT, GF128.scale_xor]
  have hR : GF128.mulT (GF128.mul x y) =
      GF128.add (GF128.scale x.b0 (GF128.mulT y))
        (GF128.add (GF128.scale x.b1 (GF128.mulT (GF128.mulT y)))
          (GF128.add (GF128.scale x.b2 (GF128.mulT (GF128.mulT (GF128.mulT y))))
            (GF128.add (GF128.scale x.b3 (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT y)))))
              (GF128.add (GF128.scale x.b4
                  (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT y))))))
                (GF128.add (GF128.scale x.b5 (GF128.mulT (GF128.mulT (GF128.mulT
                    (GF128.mulT (GF128.mulT (GF128.mulT y)))))))
                  (GF128.add (GF128.scale x.b6 y) (GF128.scale x.b6 (GF128.mulT y)))))))) := by
    simp only [GF128.mul, GF128.mulT_add, hsc, h7, GF128.scale_add]
  rw [hL, hR]
  have hmove : ∀ (p q r s t u v w : GF128),
      GF128.add p (GF128.add (GF128.add q r)
        (GF128.add s (GF128.add t (GF128.add u (GF128.add v w))))) =
      GF128.add q (GF128.add s (GF128.add t (GF128.add u
        (GF128.add v (GF128.add w (GF128.add p r)))))) := by
    intro p q r s t u v w
    have hsw : ∀ a b c : GF128, GF128.add a (GF128.add b c) = GF128.add b (GF128.add a c) := by
      intro a b c; rw [← GF128.add_assoc, GF128.add_comm a b, GF128.add_assoc]
    rw [← GF128.add_assoc p (GF128.add q r), GF128.add_comm p (GF128.add q r),
      GF128.add_assoc q r p, GF128.add_assoc q]
    congr 1
    rw [GF128.add_comm r p, hsw (GF128.add p r) s, hsw (GF128.add p r) t,
      hsw (GF128.add p r) u, hsw (GF128.add p r) v, GF128.add_comm (GF128.add p r) w]
  exact hmove _ _ _ _ _ _ _ _

private lemma GF128.mul_assoc (x y z : GF128) :
    GF128.mul (GF128.mul x y) z = GF128.mul x (GF128.mul y z) := by
  have hsc : ∀ c a b, GF128.mul (GF128.scale c a) b = GF128.scale c (GF128.mul a b) := by
    intro c a b; cases c
    · exact GF128.zero_mul b
    · rfl
  conv_lhs => arg 1; unfold GF128.mul
  simp only [GF128.right_distrib, hsc, GF128.mulT_mul]
  rfl

private lemma GF128.mul_one (x : GF128) : GF128.mul x GF128.one = x := by
  cases x with | mk b0 b1 b2 b3 b4 b5 b6 =>
  simp only [GF128.mul, GF128.one, GF128.mulT, GF128.scale, GF128.add, GF128.zero]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private lemma GF128.mul_comm (x y : GF128) : GF128.mul x y = GF128.mul y x := by
  have hbasis : ∀ z : GF128,
      z = GF128.add (GF128.scale z.b0 GF128.one)
        (GF128.add (GF128.scale z.b1 (GF128.mulT GF128.one))
          (GF128.add (GF128.scale z.b2 (GF128.mulT (GF128.mulT GF128.one)))
            (GF128.add (GF128.scale z.b3 (GF128.mulT (GF128.mulT (GF128.mulT GF128.one))))
              (GF128.add (GF128.scale z.b4
                  (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT GF128.one)))))
                (GF128.add (GF128.scale z.b5
                    (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT (GF128.mulT GF128.one))))))
                  (GF128.scale z.b6 (GF128.mulT (GF128.mulT (GF128.mulT
                    (GF128.mulT (GF128.mulT (GF128.mulT GF128.one)))))))))))) := by
    intro z; exact (GF128.mul_one z).symm
  have hscR : ∀ c a b, GF128.mul a (GF128.scale c b) = GF128.scale c (GF128.mul a b) := by
    intro c a b; cases c
    · exact GF128.mul_zero a
    · rfl
  conv_lhs => rw [hbasis y]
  simp only [GF128.left_distrib, hscR, GF128.mul_mulT, GF128.mul_one]
  rfl

private lemma GF128.sq_eq_mul (x : GF128) : GF128.mul x x = GF128.sq x := by
  cases x with | mk b0 b1 b2 b3 b4 b5 b6 =>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private lemma GF128.sq7 (x : GF128) :
    x.sq.sq.sq.sq.sq.sq.sq = x := by
  cases x with | mk b0 b1 b2 b3 b4 b5 b6 =>
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> rfl

private lemma GF128.mul_inv_all (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    let x : GF128 := ⟨b0, b1, b2, b3, b4, b5, b6⟩
    x = GF128.zero ∨ GF128.mul x (GF128.inv x) = GF128.one := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    first | exact Or.inl rfl | exact Or.inr rfl

private lemma GF128.mul_inv_cancel_nz (x : GF128) (hx : x ≠ GF128.zero) :
    GF128.mul x (GF128.inv x) = GF128.one := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  rcases GF128.mul_inv_all b0 b1 b2 b3 b4 b5 b6 with h | h
  · exact absurd h hx
  · exact h

private instance : Zero GF128 := ⟨GF128.zero⟩
private instance : One GF128 := ⟨GF128.one⟩
private instance : Add GF128 := ⟨GF128.add⟩
private instance : Neg GF128 := ⟨id⟩
private instance : Sub GF128 := ⟨GF128.add⟩
private instance : Mul GF128 := ⟨GF128.mul⟩

private instance : CommRing GF128 where
  add_assoc := GF128.add_assoc
  zero_add := GF128.zero_add
  add_zero := GF128.add_zero
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_comm := GF128.add_comm
  neg_add_cancel := GF128.add_self
  sub_eq_add_neg _ _ := rfl
  mul_assoc := GF128.mul_assoc
  one_mul := GF128.one_mul
  mul_one := GF128.mul_one
  left_distrib := GF128.left_distrib
  right_distrib := GF128.right_distrib
  zero_mul := GF128.zero_mul
  mul_zero := GF128.mul_zero
  mul_comm := GF128.mul_comm

private instance : Field GF128 where
  inv := GF128.inv
  inv_zero := rfl
  mul_inv_cancel := GF128.mul_inv_cancel_nz
  exists_pair_ne := ⟨GF128.zero, GF128.one, by decide⟩
  nnqsmul := _
  qsmul := _

private lemma GF128.char2 (x : GF128) : x + x = 0 := GF128.add_self x

private lemma GF128.pow127 (x : GF128) (hx : x ≠ 0) : x ^ 127 = 1 := by
  have hsq : ∀ y : GF128, y * y = GF128.sq y := GF128.sq_eq_mul
  have h2 : x ^ 2 = x.sq := by rw [pow_two, hsq]
  have h4 : x ^ 4 = x.sq.sq := by
    calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
      _ = x.sq * x.sq := by rw [h2]
      _ = x.sq.sq := hsq _
  have h8 : x ^ 8 = x.sq.sq.sq := by
    calc x ^ 8 = x ^ 4 * x ^ 4 := by ring
      _ = x.sq.sq * x.sq.sq := by rw [h4]
      _ = x.sq.sq.sq := hsq _
  have h16 : x ^ 16 = x.sq.sq.sq.sq := by
    calc x ^ 16 = x ^ 8 * x ^ 8 := by ring
      _ = x.sq.sq.sq * x.sq.sq.sq := by rw [h8]
      _ = x.sq.sq.sq.sq := hsq _
  have h32 : x ^ 32 = x.sq.sq.sq.sq.sq := by
    calc x ^ 32 = x ^ 16 * x ^ 16 := by ring
      _ = x.sq.sq.sq.sq * x.sq.sq.sq.sq := by rw [h16]
      _ = x.sq.sq.sq.sq.sq := hsq _
  have h64 : x ^ 64 = x.sq.sq.sq.sq.sq.sq := by
    calc x ^ 64 = x ^ 32 * x ^ 32 := by ring
      _ = x.sq.sq.sq.sq.sq * x.sq.sq.sq.sq.sq := by rw [h32]
      _ = x.sq.sq.sq.sq.sq.sq := hsq _
  have h128 : x ^ 128 = x := by
    calc x ^ 128 = x ^ 64 * x ^ 64 := by ring
      _ = x.sq.sq.sq.sq.sq.sq * x.sq.sq.sq.sq.sq.sq := by rw [h64]
      _ = x.sq.sq.sq.sq.sq.sq.sq := hsq _
      _ = x := GF128.sq7 x
  have hmul : x * x ^ 127 = x * 1 := by
    calc x * x ^ 127 = x ^ 128 := by ring
      _ = x := h128
      _ = x * 1 := (mul_one x).symm
  exact mul_left_cancel₀ hx hmul

private lemma neg_eq_self_c2 {F : Type*} [CommRing F] (h2 : ∀ x : F, x + x = 0) (x : F) :
    -x = x := by
  have h := h2 x
  have h1 : x + -x = 0 := add_neg_cancel x
  calc -x = 0 + -x := (zero_add (-x)).symm
    _ = (x + x) + -x := by rw [h]
    _ = x + (x + -x) := add_assoc x x (-x)
    _ = x + 0 := by rw [h1]
    _ = x := add_zero x

private lemma sub_eq_add_c2 {F : Type*} [CommRing F] (h2 : ∀ x : F, x + x = 0) (x y : F) :
    x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_c2 h2]

private lemma add_eq_zero_iff_c2 {F : Type*} [CommRing F] (h2 : ∀ x : F, x + x = 0) (x y : F) :
    x + y = 0 ↔ x = y := by
  rw [← sub_eq_add_c2 h2, sub_eq_zero]

private lemma eq_zero_of_eq_add_two_mul {F : Type*} [CommRing F] (h2 : ∀ x : F, x + x = 0)
    {r s w : F} (hr : r = 0) (heq : s = r + 2 * w) : s = 0 := by
  rw [heq, hr, zero_add, two_mul, h2]

private lemma pow_ne_one_of_127 {F : Type*} [Field F] {c : F}
    (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) :
    c ^ 3 ≠ 1 ∧ c ^ 7 ≠ 1 ∧ c ^ 15 ≠ 1 ∧ c ^ 31 ≠ 1 := by
  have h3 : c ^ 3 ≠ 1 := fun h => by
    have : c = 1 := by
      calc c = 1 ^ 42 * c := by ring
        _ = (c ^ 3) ^ 42 * c := by rw [h]
        _ = c ^ 127 := by ring
        _ = 1 := h127
    exact hc1 this
  have h7 : c ^ 7 ≠ 1 := fun h => by
    have : c = 1 := by
      calc c = 1 ^ 18 * c := by ring
        _ = (c ^ 7) ^ 18 * c := by rw [h]
        _ = c ^ 127 := by ring
        _ = 1 := h127
    exact hc1 this
  have h15 : c ^ 15 ≠ 1 := fun h => by
    have h7' : c ^ 7 = 1 := by
      calc c ^ 7 = 1 ^ 8 * c ^ 7 := by ring
        _ = (c ^ 15) ^ 8 * c ^ 7 := by rw [h]
        _ = c ^ 127 := by ring
        _ = 1 := h127
    exact h7 h7'
  have h31 : c ^ 31 ≠ 1 := fun h => by
    have h3' : c ^ 3 = 1 := by
      calc c ^ 3 = 1 ^ 4 * c ^ 3 := by ring
        _ = (c ^ 31) ^ 4 * c ^ 3 := by rw [h]
        _ = c ^ 127 := by ring
        _ = 1 := h127
    exact h3 h3'
  exact ⟨h3, h7, h15, h31⟩

private def f2 {F : Type*} [CommRing F] (c : F) : F := c ^ 2 + c + 1
private def f3a {F : Type*} [CommRing F] (c : F) : F := c ^ 3 + c + 1
private def f3b {F : Type*} [CommRing F] (c : F) : F := c ^ 3 + c ^ 2 + 1
private def f4a {F : Type*} [CommRing F] (c : F) : F := c ^ 4 + c + 1
private def f4b {F : Type*} [CommRing F] (c : F) : F := c ^ 4 + c ^ 3 + 1
private def f4c {F : Type*} [CommRing F] (c : F) : F := c ^ 4 + c ^ 3 + c ^ 2 + c + 1
private def f5a {F : Type*} [CommRing F] (c : F) : F := c ^ 5 + c ^ 3 + c ^ 2 + c + 1
private def f5b {F : Type*} [CommRing F] (c : F) : F := c ^ 5 + c ^ 4 + c ^ 2 + c + 1
private def f5c {F : Type*} [CommRing F] (c : F) : F := c ^ 5 + c ^ 4 + c ^ 3 + c + 1
private def f5d {F : Type*} [CommRing F] (c : F) : F := c ^ 5 + c ^ 4 + c ^ 3 + c ^ 2 + 1

private lemma f2_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f2 c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 3 + 1 = 0 := by
    have hid : c ^ 3 + 1 =
        f2 c * (c + 1)
        + 2 * (-c ^ 2 - c) := by
      unfold f2; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f3a_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f3a c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 7 + 1 = 0 := by
    have hid : c ^ 7 + 1 =
        f3a c * (c ^ 4 + c ^ 2 + c + 1)
        + 2 * (-c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f3a; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f3b_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f3b c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 7 + 1 = 0 := by
    have hid : c ^ 7 + 1 =
        f3b c * (c ^ 4 + c ^ 3 + c ^ 2 + 1)
        + 2 * (-c ^ 6 - c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2) := by
      unfold f3b; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f4a_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f4a c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 15 + 1 = 0 := by
    have hid : c ^ 15 + 1 =
        f4a c * (c ^ 11 + c ^ 8 + c ^ 7 + c ^ 5 + c ^ 3 + c ^ 2 + c + 1)
        + 2 * (-c ^ 12 - c ^ 11 - c ^ 9 - c ^ 8 - c ^ 7 - c ^ 6 - c ^ 5
        - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f4a; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f4b_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f4b c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 15 + 1 = 0 := by
    have hid : c ^ 15 + 1 =
        f4b c * (c ^ 11 + c ^ 10 + c ^ 9 + c ^ 8 + c ^ 6 + c ^ 4 + c ^ 3 + 1)
        + 2 * (-c ^ 14 - c ^ 13 - c ^ 12 - c ^ 11 - c ^ 10 - c ^ 9 - c ^ 8
        - c ^ 7 - c ^ 6 - c ^ 4 - c ^ 3) := by
      unfold f4b; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f4c_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f4c c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 15 + 1 = 0 := by
    have hid : c ^ 15 + 1 =
        f4c c * (c ^ 11 + c ^ 10 + c ^ 6 + c ^ 5 + c + 1)
        + 2 * (-c ^ 14 - c ^ 13 - c ^ 12 - c ^ 11 - c ^ 10 - c ^ 9 - c ^ 8
        - c ^ 7 - c ^ 6 - c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f4c; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.1 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f5a_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f5a c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 31 + 1 = 0 := by
    have hid : c ^ 31 + 1 =
        f5a c * (c ^ 26 + c ^ 24 + c ^ 23 + c ^ 21 + c ^ 19 + c ^ 15 + c ^ 14
        + c ^ 13 + c ^ 11 + c ^ 10 + c ^ 9 + c ^ 8 + c ^ 7 + c ^ 4 + c + 1)
        + 2 * (-c ^ 29 - c ^ 28 - c ^ 27 - 2 * c ^ 26 - c ^ 25 - 2 * c ^ 24
        - c ^ 23 - c ^ 22 - c ^ 21 - c ^ 20 - c ^ 19 - c ^ 18 - c ^ 17
        - 2 * c ^ 16 - 2 * c ^ 15 - 2 * c ^ 14 - 2 * c ^ 13 - 2 * c ^ 12
        - 2 * c ^ 11 - 2 * c ^ 10 - 2 * c ^ 9 - c ^ 8 - c ^ 7 - c ^ 6
        - c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f5a; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.2 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f5b_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f5b c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 31 + 1 = 0 := by
    have hid : c ^ 31 + 1 =
        f5b c * (c ^ 26 + c ^ 25 + c ^ 24 + c ^ 21 + c ^ 20 + c ^ 18 + c ^ 17
        + c ^ 16 + c ^ 15 + c ^ 14 + c ^ 12 + c ^ 8 + c ^ 5 + c ^ 3 + c
        + 1)
        + 2 * (-c ^ 30 - c ^ 29 - c ^ 28 - c ^ 27 - 2 * c ^ 26 - 2 * c ^ 25
        - c ^ 24 - c ^ 23 - 2 * c ^ 22 - 2 * c ^ 21 - 2 * c ^ 20
        - 2 * c ^ 19 - 2 * c ^ 18 - 2 * c ^ 17 - 2 * c ^ 16 - c ^ 15
        - c ^ 14 - c ^ 13 - c ^ 12 - c ^ 10 - c ^ 9 - c ^ 8 - c ^ 7
        - c ^ 6 - 2 * c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f5b; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.2 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f5c_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f5c c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 31 + 1 = 0 := by
    have hid : c ^ 31 + 1 =
        f5c c * (c ^ 26 + c ^ 25 + c ^ 23 + c ^ 21 + c ^ 18 + c ^ 14 + c ^ 12
        + c ^ 11 + c ^ 10 + c ^ 9 + c ^ 8 + c ^ 6 + c ^ 5 + c ^ 2 + c + 1)
        + 2 * (-c ^ 30 - c ^ 29 - c ^ 28 - c ^ 27 - 2 * c ^ 26 - c ^ 25
        - c ^ 24 - c ^ 23 - c ^ 22 - c ^ 21 - c ^ 19 - c ^ 18 - c ^ 17
        - c ^ 16 - 2 * c ^ 15 - 2 * c ^ 14 - 2 * c ^ 13 - 2 * c ^ 12
        - 2 * c ^ 11 - 2 * c ^ 10 - 2 * c ^ 9 - c ^ 8 - c ^ 7 - 2 * c ^ 6
        - 2 * c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2 - c) := by
      unfold f5c; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.2 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma f5d_ne_zero {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {c : F} (hc1 : c ≠ 1) (h127 : c ^ 127 = 1) : f5d c ≠ 0 := by
  intro hf
  have hp := pow_ne_one_of_127 hc1 h127
  have hck : c ^ 31 + 1 = 0 := by
    have hid : c ^ 31 + 1 =
        f5d c * (c ^ 26 + c ^ 25 + c ^ 22 + c ^ 19 + c ^ 18 + c ^ 17 + c ^ 16
        + c ^ 15 + c ^ 13 + c ^ 12 + c ^ 11 + c ^ 7 + c ^ 5 + c ^ 3
        + c ^ 2 + 1)
        + 2 * (-c ^ 30 - c ^ 29 - c ^ 28 - c ^ 27 - c ^ 26 - c ^ 25
        - c ^ 24 - c ^ 23 - 2 * c ^ 22 - 2 * c ^ 21 - 2 * c ^ 20
        - 2 * c ^ 19 - 2 * c ^ 18 - 2 * c ^ 17 - 2 * c ^ 16 - 2 * c ^ 15
        - c ^ 14 - c ^ 13 - c ^ 12 - c ^ 11 - c ^ 10 - c ^ 9 - c ^ 8
        - 2 * c ^ 7 - c ^ 6 - 2 * c ^ 5 - c ^ 4 - c ^ 3 - c ^ 2) := by
      unfold f5d; ring
    rw [hf, zero_mul, zero_add, two_mul, h2] at hid; exact hid
  exact hp.2.2.2 ((add_eq_zero_iff_c2 h2 _ _).1 hck)

private lemma elim_lin1 {F : Type*} [CommRing F] {x a1 a0 b1 b0 : F}
    (h1 : a1 * x + a0 = 0) (h2 : b1 * x + b0 = 0) :
    b0 * a1 - b1 * a0 = 0 := by
  have h : b0 * a1 - b1 * a0 = a1 * (b1 * x + b0) - b1 * (a1 * x + a0) := by ring
  rw [h, h1, h2, mul_zero, mul_zero, sub_self]

private lemma elim_lin2 {F : Type*} [CommRing F] {x a1 a0 b2 b1 b0 : F}
    (h1 : a1 * x + a0 = 0) (h2 : b2 * x ^ 2 + b1 * x + b0 = 0) :
    b2 * a0 ^ 2 - b1 * a0 * a1 + b0 * a1 ^ 2 = 0 := by
  have h : b2 * a0 ^ 2 - b1 * a0 * a1 + b0 * a1 ^ 2 =
      a1 ^ 2 * (b2 * x ^ 2 + b1 * x + b0) -
        (b2 * a1 * x - b2 * a0 + b1 * a1) * (a1 * x + a0) := by ring
  rw [h, h1, h2, mul_zero, mul_zero, sub_self]

private lemma elim_lin3 {F : Type*} [CommRing F] {x a1 a0 b3 b2 b1 b0 : F}
    (h1 : a1 * x + a0 = 0) (h2 : b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 = 0) :
    -b3 * a0 ^ 3 + b2 * a0 ^ 2 * a1 - b1 * a0 * a1 ^ 2 + b0 * a1 ^ 3 = 0 := by
  have h : -b3 * a0 ^ 3 + b2 * a0 ^ 2 * a1 - b1 * a0 * a1 ^ 2 + b0 * a1 ^ 3 =
      a1 ^ 3 * (b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0) -
        (b3 * a1 ^ 2 * x ^ 2 - b3 * a0 * a1 * x + b3 * a0 ^ 2 +
          b2 * a1 ^ 2 * x - b2 * a0 * a1 + b1 * a1 ^ 2) * (a1 * x + a0) := by ring
  rw [h, h1, h2, mul_zero, mul_zero, sub_self]

private lemma elim_quad1 {F : Type*} [CommRing F] {x u v w b1 b0 : F}
    (h1 : u * x ^ 2 + v * x + w = 0) (h2 : b1 * x + b0 = 0) :
    u * b0 ^ 2 - v * b0 * b1 + w * b1 ^ 2 = 0 :=
  elim_lin2 h2 h1

private lemma elim_quad2 {F : Type*} [CommRing F] {x u v w b2 b1 b0 : F}
    (h1 : u * x ^ 2 + v * x + w = 0) (h2 : b2 * x ^ 2 + b1 * x + b0 = 0) :
    (u * b0 - b2 * w) ^ 2 - (u * b1 - b2 * v) * (v * b0 - b1 * w) = 0 := by
  have h : (u * b0 - b2 * w) ^ 2 - (u * b1 - b2 * v) * (v * b0 - b1 * w) =
      (-(u * b0 - b2 * w) * b2 + (u * b1 - b2 * v) * (b2 * x + b1)) * (u * x ^ 2 + v * x + w) +
        ((u * b0 - b2 * w) * u - (u * b1 - b2 * v) * (u * x + v)) *
          (b2 * x ^ 2 + b1 * x + b0) := by ring
  rw [h, h1, h2, mul_zero, mul_zero, add_zero]

private lemma elim_quad3 {F : Type*} [CommRing F] {x u v w b3 b2 b1 b0 : F}
    (h1 : u * x ^ 2 + v * x + w = 0) (h2 : b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 = 0) :
    let c2 := u * b2 - b3 * v
    let c1 := u * b1 - b3 * w
    let c0 := u * b0
    (u * c0 - c2 * w) ^ 2 - (u * c1 - c2 * v) * (v * c0 - c1 * w) = 0 := by
  intro c2 c1 c0
  have h3 : c2 * x ^ 2 + c1 * x + c0 = 0 := by
    have h : c2 * x ^ 2 + c1 * x + c0 =
        u * (b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0) - b3 * x * (u * x ^ 2 + v * x + w) := by
      dsimp [c2, c1, c0]; ring
    rw [h, h1, h2, mul_zero, mul_zero, sub_self]
  exact elim_quad2 h1 h3

private lemma swappedInverse_invol {F : Type*} [Field F] [DecidableEq F] (x : F) :
    swappedInverse (swappedInverse x) = x := by
  unfold swappedInverse
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : x = 1
    · subst h1; simp
    · simp only [h0, h1, ↓reduceIte]
      have hi0 : x⁻¹ ≠ 0 := inv_ne_zero h0
      have hi1 : x⁻¹ ≠ 1 := fun h => h1 (by simpa using congrArg Inv.inv h)
      simp only [hi0, hi1, ↓reduceIte, inv_inv]

private lemma swappedInverse_inj {F : Type*} [Field F] [DecidableEq F] :
    Function.Injective (swappedInverse : F → F) :=
  Function.LeftInverse.injective swappedInverse_invol

private def IsSol {F : Type*} [Field F] [DecidableEq F] (c a b x y : F) : Prop :=
  swappedInverse y + c * swappedInverse x = b ∧
    c * swappedInverse (y + a) + swappedInverse (x + a) = c * b

private noncomputable instance {F : Type*} [Field F] [DecidableEq F] (c a b x y : F) :
    Decidable (IsSol c a b x y) := by
  unfold IsSol; infer_instance

private lemma isSol_dual {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c a b x y : F} (hc0 : c ≠ 0) (hs : IsSol c a b x y) :
    IsSol c⁻¹ a b (x + a) (y + a) := by
  have haa : ∀ z : F, z + a + a = z := fun z => by rw [add_assoc, h2, add_zero]
  constructor
  · have h := congrArg (fun t => c⁻¹ * t) hs.2
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, one_mul] at h
    exact h
  · rw [haa y, haa x]
    have h := congrArg (fun t => c⁻¹ * t) hs.1
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h
    exact h

private lemma cBCT_eq_card_x {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : ∀ x : F, x + x = 0) (c a b : F) :
    cBCT swappedInverse c a b =
      (Finset.univ.filter fun x : F =>
        IsSol c a b x (swappedInverse (b + c * swappedInverse x))).card := by
  classical
  unfold cBCT
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    rw [sub_eq_add_c2 h2, sub_eq_add_c2 h2] at hp'
    have hy : p.1 + p.2 = swappedInverse (b + c * swappedInverse p.1) := by
      have h1 : swappedInverse (p.1 + p.2) = b + c * swappedInverse p.1 := by
        rw [← hp'.1, add_assoc, h2, add_zero]
      rw [← h1, swappedInverse_invol]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hy]; exact hp'.1
    · rw [← hy]; exact hp'.2
  · intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.1 hp1).2.1
    have h2' := (Finset.mem_filter.1 hp2).2.1
    rw [sub_eq_add_c2 h2] at h1 h2'
    have hsum : p1.1 + p1.2 = p2.1 + p2.2 := by
      apply swappedInverse_inj
      have e1 : swappedInverse (p1.1 + p1.2) = b + c * swappedInverse p1.1 := by
        rw [← h1, add_assoc, h2, add_zero]
      have e2 : swappedInverse (p2.1 + p2.2) = b + c * swappedInverse p2.1 := by
        rw [← h2', add_assoc, h2, add_zero]
      rw [e1, e2, heq]
    have hg : p1.2 = p2.2 := by
      have := congrArg (fun t => p1.1 + t) hsum
      rw [← add_assoc, h2, zero_add, heq, ← add_assoc, h2, zero_add] at this
      exact this
    exact Prod.ext heq hg
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    let y := swappedInverse (b + c * swappedInverse x)
    refine ⟨(x, x + y), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
    · have hxy : x + (x + y) = y := by rw [← add_assoc, h2, zero_add]
      rw [sub_eq_add_c2 h2, hxy]; exact hx'.1
    · have hxy : x + (x + y) = y := by rw [← add_assoc, h2, zero_add]
      rw [sub_eq_add_c2 h2, hxy]; exact hx'.2

private lemma card_quad_roots_le_two {F : Type*} [Field F] [DecidableEq F]
    {A B D : F} (hA : A ≠ 0) (S : Finset F)
    (hS : ∀ x ∈ S, A * x ^ 2 + B * x + D = 0) : S.card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < S.card := by omega
  obtain ⟨r1, hr1, r2, hr2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hrem : (S.erase r1 |>.erase r2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := Finset.card_erase_of_mem hr1
    have hr2' : r2 ∈ S.erase r1 := Finset.mem_erase.2 ⟨h12.symm, hr2⟩
    have hc2 := Finset.card_erase_of_mem hr2'
    rw [he, Finset.card_empty] at hc2
    omega
  obtain ⟨r3, hr3⟩ := hrem
  have h32 : r3 ≠ r2 := (Finset.mem_erase.1 hr3).1
  have hr3' := Finset.mem_erase.1 (Finset.mem_erase.1 hr3).2
  have h31 : r3 ≠ r1 := hr3'.1
  have e1 := hS r1 hr1
  have e2 := hS r2 hr2
  have e3 := hS r3 hr3'.2
  have h12' : A * (r1 + r2) + B = 0 := by
    have hm : (r1 - r2) * (A * (r1 + r2) + B) = 0 := by
      have hid : (r1 - r2) * (A * (r1 + r2) + B) =
          (A * r1 ^ 2 + B * r1 + D) - (A * r2 ^ 2 + B * r2 + D) := by ring
      rw [hid, e1, e2, sub_self]
    exact (mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 h12)
  have h13' : A * (r1 + r3) + B = 0 := by
    have hm : (r1 - r3) * (A * (r1 + r3) + B) = 0 := by
      have hid : (r1 - r3) * (A * (r1 + r3) + B) =
          (A * r1 ^ 2 + B * r1 + D) - (A * r3 ^ 2 + B * r3 + D) := by ring
      rw [hid, e1, e3, sub_self]
    exact (mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 h31.symm)
  have hm : A * (r2 - r3) = 0 := by
    have hid : A * (r2 - r3) = (A * (r1 + r2) + B) - (A * (r1 + r3) + B) := by ring
    rw [hid, h12', h13', sub_self]
  exact sub_ne_zero.2 h32.symm ((mul_eq_zero.1 hm).resolve_left hA)

private lemma generic_quad_eq {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c a b x y : F} (hs : IsSol c a b x y)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxa : x ≠ a) (hxa1 : x ≠ a + 1)
    (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hya : y ≠ a) (hya1 : y ≠ a + 1) :
    a * b ^ 2 * c * x ^ 2 + (1 + a * b + c) * (1 + c + a * b * c) * x +
      a * c * (1 + c + a * b * c) = 0 := by
  have hxa0 : x + a ≠ 0 := fun h => hxa ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hxa1' : x + a ≠ 1 := fun h => hxa1 (by
    have := congrArg (fun t => t + a) h
    rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
  have hya0 : y + a ≠ 0 := fun h => hya ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hya1' : y + a ≠ 1 := fun h => hya1 (by
    have := congrArg (fun t => t + a) h
    rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
  have e1 : y⁻¹ + c * x⁻¹ = b := by
    have h := hs.1
    simp only [swappedInverse, hx0, hx1, hy0, hy1, ↓reduceIte] at h
    exact h
  have e2 : c * (y + a)⁻¹ + (x + a)⁻¹ = c * b := by
    have h := hs.2
    simp only [swappedInverse, hxa0, hxa1', hya0, hya1', ↓reduceIte] at h
    exact h
  have p1 : (b * x + c) * y + x = 0 := by
    have h := congrArg (fun t => x * y * t) e1
    have hx' : x * y * (y⁻¹ + c * x⁻¹) = x + c * y := by
      rw [mul_add, mul_assoc, mul_inv_cancel₀ hy0, mul_one,
        show x * y * (c * x⁻¹) = c * y * (x * x⁻¹) by ring, mul_inv_cancel₀ hx0, mul_one]
    rw [hx'] at h
    have : (b * x + c) * y + x = (x + c * y) + x * y * b := by ring
    rw [this, h, h2]
  have p2 : (c * b * (x + a) + 1) * y + (c * b * a * (x + a) + c * (x + a) + a) = 0 := by
    have h := congrArg (fun t => (x + a) * (y + a) * t) e2
    have hl : (x + a) * (y + a) * (c * (y + a)⁻¹ + (x + a)⁻¹) = c * (x + a) + (y + a) := by
      rw [mul_add, show (x + a) * (y + a) * (c * (y + a)⁻¹) =
          c * (x + a) * ((y + a) * (y + a)⁻¹) by ring, mul_inv_cancel₀ hya0, mul_one,
        show (x + a) * (y + a) * (x + a)⁻¹ = (y + a) * ((x + a) * (x + a)⁻¹) by ring,
        mul_inv_cancel₀ hxa0, mul_one]
    rw [hl] at h
    have : (c * b * (x + a) + 1) * y + (c * b * a * (x + a) + c * (x + a) + a) =
        (c * (x + a) + (y + a)) + (x + a) * (y + a) * (c * b) := by ring
    rw [this, h, h2]
  have hres := elim_lin1 p1 p2
  refine eq_zero_of_eq_add_two_mul h2 hres (w := a * b * c * x + c * x + x) ?_
  ring

private lemma a_eq_one_x0_eq {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c b y : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : IsSol c 1 b 0 y) :
    b ^ 2 + c * b + c = 0 := by
  have e1 := hs.1
  have e2 := hs.2
  simp only [swappedInverse, ↓reduceIte, zero_add, one_ne_zero, mul_one, add_zero] at e1 e2
  by_cases hy0 : y = 0
  · subst hy0; simp only [↓reduceIte, zero_add, one_ne_zero, mul_zero] at e1 e2
    have hb0 : b = 0 := by
      have : c * b = 0 := e2.symm
      exact (mul_eq_zero.1 this).resolve_left hc0
    rw [hb0] at e1
    exact absurd ((add_eq_zero_iff_c2 h2 1 c).1 e1).symm hc1
  · by_cases hy1 : y = 1
    · subst hy1; simp only [↓reduceIte, h2, one_ne_zero, zero_add, mul_one] at e1 e2
      have hb : b = 1 := mul_left_cancel₀ hc0 (by rw [mul_one]; exact e2.symm)
      rw [hb] at e1
      exact absurd e1 hc1
    · have hy10 : y + 1 ≠ 0 := fun h => hy1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
      have hy11 : y + 1 ≠ 1 := fun h => hy0 (by
        have := congrArg (fun t => t + 1) h
        rw [add_assoc, h2, add_zero] at this; exact this)
      simp only [hy0, hy1, hy10, hy11, ↓reduceIte] at e1 e2
      have hb : (y + 1)⁻¹ = b := mul_left_cancel₀ hc0 e2
      have p1 : b * y + (b + 1) = 0 := by
        have hby : b * (y + 1) = 1 := by rw [← hb, inv_mul_cancel₀ hy10]
        have : b * y + (b + 1) = b * (y + 1) + 1 := by ring
        rw [this, hby, h2]
      have p2 : (b + c) * y + 1 = 0 := by
        have h := congrArg (fun t => y * t) e1
        rw [mul_add, mul_inv_cancel₀ hy0] at h
        have : (b + c) * y + 1 = (1 + y * c) + y * b := by ring
        rw [this, h, h2]
      have hres := elim_lin1 p1 p2
      refine eq_zero_of_eq_add_two_mul h2 hres (w := b ^ 2 + b * c + c) ?_
      ring

private lemma a_eq_one_x1_eq {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c b y : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : IsSol c 1 b 1 y) :
    c * b ^ 2 + b + 1 = 0 := by
  have hd := isSol_dual h2 hc0 hs
  rw [h2] at hd
  have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
  have hq := a_eq_one_x0_eq h2 hci0 hci1 hd
  have hm := congrArg (fun t => c * t) hq
  rw [mul_zero, mul_add, mul_add, show c * (c⁻¹ * b) = (c * c⁻¹) * b by ring,
    mul_inv_cancel₀ hc0, one_mul] at hm
  exact hm

private lemma a_eq_one_y0_eq {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c b x : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : IsSol c 1 b x 0) :
    c * b ^ 2 + (c ^ 2 + c + 1) * b + 1 = 0 := by
  have e1 := hs.1
  have e2 := hs.2
  simp only [swappedInverse, ↓reduceIte, zero_add, one_ne_zero, mul_zero] at e1 e2
  by_cases hx0 : x = 0
  · subst hx0; simp only [↓reduceIte, zero_add, one_ne_zero, mul_one] at e1 e2
    have hb0 : b = 0 := (mul_eq_zero.1 e2.symm).resolve_left hc0
    rw [hb0] at e1; exact absurd ((add_eq_zero_iff_c2 h2 1 c).1 e1).symm hc1
  · by_cases hx1 : x = 1
    · subst hx1
      simp only [one_ne_zero, ↓reduceIte, h2, mul_zero, add_zero] at e1 e2
      rw [← e1, mul_one] at e2; exact absurd e2.symm hc1
    · have hx10 : x + 1 ≠ 0 := fun h => hx1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
      have hx11 : x + 1 ≠ 1 := fun h => hx0 (by
        have := congrArg (fun t => t + 1) h
        rw [add_assoc, h2, add_zero] at this; exact this)
      simp only [hx0, hx1, hx10, hx11, ↓reduceIte] at e1 e2
      have p1 : (b + 1) * x + c = 0 := by
        have h := congrArg (fun t => x * t) e1
        rw [mul_add, mul_one, show x * (c * x⁻¹) = c * (x * x⁻¹) by ring,
          mul_inv_cancel₀ hx0, mul_one] at h
        have hid : (b + 1) * x + c = (x + c) + x * b := by ring
        rw [hid, h, h2]
      have p2 : c * b * x + (c * b + 1) = 0 := by
        have h := congrArg (fun t => (x + 1) * t) e2
        rw [mul_inv_cancel₀ hx10] at h
        have hid : c * b * x + (c * b + 1) = 1 + (x + 1) * (c * b) := by ring
        rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 h
      have hres := elim_lin1 p1 p2
      refine eq_zero_of_eq_add_two_mul h2 hres (w := b * c ^ 2) ?_
      ring

private lemma a_eq_one_y1_eq {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c b x : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hs : IsSol c 1 b x 1) :
    c * b ^ 2 + (c ^ 2 + c + 1) * b + c ^ 2 = 0 := by
  have hd := isSol_dual h2 hc0 hs
  rw [h2] at hd
  have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
  have hq := a_eq_one_y0_eq h2 hci0 hci1 hd
  have hm := congrArg (fun t => c ^ 2 * t) hq
  have hl : c ^ 2 * (c⁻¹ * b ^ 2 + (c⁻¹ ^ 2 + c⁻¹ + 1) * b + 1) =
      c * b ^ 2 + (c ^ 2 + c + 1) * b + c ^ 2 := by
    have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
    calc c ^ 2 * (c⁻¹ * b ^ 2 + (c⁻¹ ^ 2 + c⁻¹ + 1) * b + 1)
        = c * (c * c⁻¹) * b ^ 2 + ((c * c⁻¹) ^ 2 + c * (c * c⁻¹) + c ^ 2) * b + c ^ 2 := by ring
      _ = c * b ^ 2 + (c ^ 2 + c + 1) * b + c ^ 2 := by rw [hci]; ring
  rw [hl, mul_zero] at hm
  exact hm

private lemma a_eq_one_special_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : ∀ x : F, x + x = 0) {c b : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hb0 : b ≠ 0) :
    let yOf (x : F) := swappedInverse (b + c * swappedInverse x)
    (Finset.univ.filter fun x : F =>
      IsSol c 1 b x (yOf x) ∧ (x = 0 ∨ x = 1 ∨ yOf x = 0 ∨ yOf x = 1)).card ≤ 2 := by
  intro yOf
  have hy_inj : Function.Injective yOf := fun x1 x2 h => by
    have h1 := swappedInverse_inj h
    have h2' : c * swappedInverse x1 = c * swappedInverse x2 := by
      have := congrArg (fun t => b + t) h1
      rw [← add_assoc, h2, zero_add, ← add_assoc, h2, zero_add] at this; exact this
    exact swappedInverse_inj (mul_left_cancel₀ hc0 h2')
  let S := Finset.univ.filter fun x : F =>
    IsSol c 1 b x (yOf x) ∧ (x = 0 ∨ x = 1 ∨ yOf x = 0 ∨ yOf x = 1)
  let Aset := S.filter fun x => x = 0 ∨ yOf x = 1
  let Bset := S.filter fun x => x = 1 ∨ yOf x = 0
  have hsub : S ⊆ Aset ∪ Bset := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2.2
    rcases hx' with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, Or.inl h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, Or.inl h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, Or.inr h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, Or.inr h⟩)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hA : Aset.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun x1 hx1 x2 hx2 => ?_)
    have h1 := Finset.mem_filter.1 hx1
    have h2' := Finset.mem_filter.1 hx2
    have hs1 := (Finset.mem_filter.1 h1.1).2.1
    have hs2 := (Finset.mem_filter.1 h2'.1).2.1
    rcases h1.2 with rfl | hy1 <;> rcases h2'.2 with rfl | hy2
    · rfl
    · exfalso
      have q1 := a_eq_one_x0_eq h2 hc0 hc1 hs1
      have q4 := a_eq_one_y1_eq h2 hc0 hc1 (by rwa [hy2] at hs2)
      have h0 : (c + 1) * b = 0 := by
        have hid : (c + 1) * b = c * (b ^ 2 + c * b + c) +
            (c * b ^ 2 + (c ^ 2 + c + 1) * b + c ^ 2) +
            2 * (-(b ^ 2 * c) - b * c ^ 2 - c ^ 2) := by ring
        rw [hid, q1, q4, mul_zero, zero_add, zero_add, two_mul, h2]
      exact mul_ne_zero hc1' hb0 h0
    · exfalso
      have q1 := a_eq_one_x0_eq h2 hc0 hc1 hs2
      have q4 := a_eq_one_y1_eq h2 hc0 hc1 (by rwa [hy1] at hs1)
      have h0 : (c + 1) * b = 0 := by
        have hid : (c + 1) * b = c * (b ^ 2 + c * b + c) +
            (c * b ^ 2 + (c ^ 2 + c + 1) * b + c ^ 2) +
            2 * (-(b ^ 2 * c) - b * c ^ 2 - c ^ 2) := by ring
        rw [hid, q1, q4, mul_zero, zero_add, zero_add, two_mul, h2]
      exact mul_ne_zero hc1' hb0 h0
    · exact hy_inj (hy1.trans hy2.symm)
  have hB : Bset.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun x1 hx1 x2 hx2 => ?_)
    have h1 := Finset.mem_filter.1 hx1
    have h2' := Finset.mem_filter.1 hx2
    have hs1 := (Finset.mem_filter.1 h1.1).2.1
    have hs2 := (Finset.mem_filter.1 h2'.1).2.1
    rcases h1.2 with rfl | hy1 <;> rcases h2'.2 with rfl | hy2
    · rfl
    · exfalso
      have q2 := a_eq_one_x1_eq h2 hc0 hc1 hs1
      have q3 := a_eq_one_y0_eq h2 hc0 hc1 (by rwa [hy2] at hs2)
      have h0 : c * (c + 1) * b = 0 := by
        have hid : c * (c + 1) * b = (c * b ^ 2 + b + 1) +
            (c * b ^ 2 + (c ^ 2 + c + 1) * b + 1) +
            2 * (-(b ^ 2 * c) - b - 1) := by ring
        rw [hid, q2, q3, zero_add, zero_add, two_mul, h2]
      exact mul_ne_zero (mul_ne_zero hc0 hc1') hb0 h0
    · exfalso
      have q2 := a_eq_one_x1_eq h2 hc0 hc1 hs2
      have q3 := a_eq_one_y0_eq h2 hc0 hc1 (by rwa [hy1] at hs1)
      have h0 : c * (c + 1) * b = 0 := by
        have hid : c * (c + 1) * b = (c * b ^ 2 + b + 1) +
            (c * b ^ 2 + (c ^ 2 + c + 1) * b + 1) +
            2 * (-(b ^ 2 * c) - b - 1) := by ring
        rw [hid, q2, q3, zero_add, zero_add, two_mul, h2]
      exact mul_ne_zero (mul_ne_zero hc0 hc1') hb0 h0
    · exact hy_inj (hy1.trans hy2.symm)
  calc S.card ≤ (Aset ∪ Bset).card := Finset.card_le_card hsub
    _ ≤ Aset.card + Bset.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

private def eqS_y0 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a ^ 2 * b * c + a * b * c ^ 2 + a * b * c + a * b + a * c + a
  + c ^ 2

private def eqS_y1 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b * c ^ 2 + a * b * c + a * b + b * c ^ 2 + b
  + c ^ 2

private def eqS_x0 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a ^ 2 * b * c ^ 2 + a * b + a * c ^ 2 + a * c + 1

private def eqS_x1 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b + 1

private def eqS_xa {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a ^ 2 * b + a * b * c ^ 2 + a * c + a + c ^ 2

private def eqS_xa1 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 + a * b ^ 2 + a * b * c + c

private def eqS_ya {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a ^ 2 * b * c + a * b * c ^ 2 + a * b * c + a * b + a * c ^ 2
  + a * c + 1

private def eqS_ya1 {F : Type*} [CommRing F] (a b c : F) : F :=
  a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b * c ^ 2 + a * b * c + a * b + b * c ^ 2 + b
  + 1

private def qD0 {F : Type*} [CommRing F] (a c : F) : F := a ^ 2 * c ^ 2 + a * c ^ 2 + a * c + a + 1
private def qD0d {F : Type*} [CommRing F] (a c : F) : F := a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2
private def qD1 {F : Type*} [CommRing F] (a c : F) : F := a ^ 2 * c + a + c
private def qD1d {F : Type*} [CommRing F] (a c : F) : F := a ^ 2 + a * c + 1

private inductive SKind where
  | d00 | d01 | d0a1 | d10 | d1a
  | daa | daa1 | da1 | da1a | da10
  | sy0 | sy1 | sx0 | sx1 | sxa | sxa1 | sya | sya1
deriving DecidableEq

private def SKind.dual : SKind → SKind
  | .d00 => .daa | .d01 => .daa1 | .d0a1 => .da1 | .d10 => .da1a | .d1a => .da10
  | .daa => .d00 | .daa1 => .d01 | .da1 => .d0a1 | .da1a => .d10 | .da10 => .d1a
  | .sy0 => .sya | .sy1 => .sya1 | .sx0 => .sxa | .sx1 => .sxa1
  | .sxa => .sx0 | .sxa1 => .sx1 | .sya => .sy0 | .sya1 => .sy1

private def SKind.xTag : SKind → Option (Fin 4)
  | .d00 | .d01 | .d0a1 | .sx0 => some 0
  | .d10 | .d1a | .sx1 => some 1
  | .daa | .daa1 | .da1 | .sxa => some 2
  | .da1a | .da10 | .sxa1 => some 3
  | _ => none

private def SKind.yTag : SKind → Option (Fin 4)
  | .d00 | .d10 | .da10 | .sy0 => some 0
  | .d01 | .da1 | .sy1 => some 1
  | .d1a | .daa | .da1a | .sya => some 2
  | .d0a1 | .daa1 | .sya1 => some 3
  | _ => none

private def SKind.Holds {F : Type*} [CommRing F] (a b c : F) : SKind → Prop
  | .d00  => b = c + 1 ∧ a * c + 1 = 0
  | .d01  => b = c ∧ qD0 a c = 0
  | .d0a1 => a * c * b = 1 ∧ qD0 a c = 0
  | .d10  => b = 1 ∧ qD1 a c = 0
  | .d1a  => a * b = 1 ∧ qD1 a c = 0
  | .daa  => c * b = c + 1 ∧ a + c = 0
  | .daa1 => c * b = 1 ∧ qD0d a c = 0
  | .da1  => a * b = c ∧ qD0d a c = 0
  | .da1a => b = 1 ∧ qD1d a c = 0
  | .da10 => a * b = 1 ∧ qD1d a c = 0
  | .sy0  => eqS_y0 a b c = 0
  | .sy1  => eqS_y1 a b c = 0
  | .sx0  => eqS_x0 a b c = 0
  | .sx1  => eqS_x1 a b c = 0
  | .sxa  => eqS_xa a b c = 0
  | .sxa1 => eqS_xa1 a b c = 0
  | .sya  => eqS_ya a b c = 0
  | .sya1 => eqS_ya1 a b c = 0

private lemma skind_holds_dual {F : Type*} [Field F]
    {a b c : F} (hc0 : c ≠ 0) {k : SKind} (hk : k.Holds a b c) :
    k.dual.Holds a b c⁻¹ := by
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hci2 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
  cases k
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds]
    refine ⟨?_, ?_⟩
    · rw [hb, mul_add, inv_mul_cancel₀ hc0, mul_one, add_comm]
    · have := congrArg (fun t => c⁻¹ * t) ha
      rw [mul_zero, mul_add, mul_one, show c⁻¹ * (a * c) = a * (c * c⁻¹) by ring,
        hci, mul_one] at this; exact this
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD0d]
    refine ⟨by rw [hb, hci2], ?_⟩
    have := congrArg (fun t => c⁻¹ ^ 2 * t) ha
    rw [mul_zero] at this; unfold qD0 at this
    have hid : a ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + c⁻¹ ^ 2 =
        c⁻¹ ^ 2 * (a ^ 2 * c ^ 2 + a * c ^ 2 + a * c + a + 1) := by
      calc a ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + c⁻¹ ^ 2
          = a ^ 2 * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) * c⁻¹ +
              a * c⁻¹ ^ 2 + c⁻¹ ^ 2 := by rw [hci]; ring
        _ = c⁻¹ ^ 2 * (a ^ 2 * c ^ 2 + a * c ^ 2 + a * c + a + 1) := by ring
    rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD0d]
    refine ⟨?_, ?_⟩
    · have := congrArg (fun t => c⁻¹ * t) hb
      rw [mul_one, show c⁻¹ * (a * c * b) = a * b * (c * c⁻¹) by ring, hci, mul_one] at this
      exact this
    · have := congrArg (fun t => c⁻¹ ^ 2 * t) ha
      rw [mul_zero] at this; unfold qD0 at this
      have hid : a ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + c⁻¹ ^ 2 =
          c⁻¹ ^ 2 * (a ^ 2 * c ^ 2 + a * c ^ 2 + a * c + a + 1) := by
        calc a ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + c⁻¹ ^ 2
            = a ^ 2 * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) * c⁻¹ +
                a * c⁻¹ ^ 2 + c⁻¹ ^ 2 := by rw [hci]; ring
          _ = c⁻¹ ^ 2 * (a ^ 2 * c ^ 2 + a * c ^ 2 + a * c + a + 1) := by ring
      rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD1d]
    refine ⟨hb, ?_⟩
    have := congrArg (fun t => c⁻¹ * t) ha
    rw [mul_zero] at this; unfold qD1 at this
    have hid : a ^ 2 + a * c⁻¹ + 1 = c⁻¹ * (a ^ 2 * c + a + c) := by
      calc a ^ 2 + a * c⁻¹ + 1 = a ^ 2 * (c * c⁻¹) + a * c⁻¹ + (c * c⁻¹) := by rw [hci]; ring
        _ = c⁻¹ * (a ^ 2 * c + a + c) := by ring
    rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD1d]
    refine ⟨hb, ?_⟩
    have := congrArg (fun t => c⁻¹ * t) ha
    rw [mul_zero] at this; unfold qD1 at this
    have hid : a ^ 2 + a * c⁻¹ + 1 = c⁻¹ * (a ^ 2 * c + a + c) := by
      calc a ^ 2 + a * c⁻¹ + 1 = a ^ 2 * (c * c⁻¹) + a * c⁻¹ + (c * c⁻¹) := by rw [hci]; ring
        _ = c⁻¹ * (a ^ 2 * c + a + c) := by ring
    rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds]
    refine ⟨?_, ?_⟩
    · have := congrArg (fun t => c⁻¹ * t) hb
      rw [← mul_assoc, hci2, one_mul, mul_add, hci2, mul_one, add_comm] at this; exact this
    · have := congrArg (fun t => c⁻¹ * t) ha
      rw [mul_zero, mul_add, hci2, mul_comm c⁻¹ a] at this; exact this
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD0]
    refine ⟨?_, ?_⟩
    · have := congrArg (fun t => c⁻¹ * t) hb
      rw [← mul_assoc, hci2, one_mul, mul_one] at this; exact this
    · have := congrArg (fun t => c⁻¹ ^ 2 * t) ha
      rw [mul_zero] at this; unfold qD0d at this
      have hid : a ^ 2 * c⁻¹ ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + 1 =
          c⁻¹ ^ 2 * (a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2) := by
        calc a ^ 2 * c⁻¹ ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + 1
            = a ^ 2 * c⁻¹ ^ 2 + a * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) * c⁻¹ +
                a * c⁻¹ ^ 2 + (c * c⁻¹) ^ 2 := by rw [hci]; ring
          _ = c⁻¹ ^ 2 * (a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2) := by ring
      rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD0]
    refine ⟨?_, ?_⟩
    · have := congrArg (fun t => c⁻¹ * t) hb
      rw [hci2, show c⁻¹ * (a * b) = a * c⁻¹ * b by ring] at this; exact this
    · have := congrArg (fun t => c⁻¹ ^ 2 * t) ha
      rw [mul_zero] at this; unfold qD0d at this
      have hid : a ^ 2 * c⁻¹ ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + 1 =
          c⁻¹ ^ 2 * (a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2) := by
        calc a ^ 2 * c⁻¹ ^ 2 + a * c⁻¹ ^ 2 + a * c⁻¹ + a + 1
            = a ^ 2 * c⁻¹ ^ 2 + a * (c * c⁻¹) ^ 2 + a * (c * c⁻¹) * c⁻¹ +
                a * c⁻¹ ^ 2 + (c * c⁻¹) ^ 2 := by rw [hci]; ring
          _ = c⁻¹ ^ 2 * (a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2) := by ring
      rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD1]
    refine ⟨hb, ?_⟩
    have := congrArg (fun t => c⁻¹ * t) ha
    rw [mul_zero] at this; unfold qD1d at this
    have hid : a ^ 2 * c⁻¹ + a + c⁻¹ = c⁻¹ * (a ^ 2 + a * c + 1) := by
      calc a ^ 2 * c⁻¹ + a + c⁻¹ = a ^ 2 * c⁻¹ + a * (c * c⁻¹) + c⁻¹ := by rw [hci]; ring
        _ = c⁻¹ * (a ^ 2 + a * c + 1) := by ring
    rw [hid, this]
  · rcases hk with ⟨hb, ha⟩; dsimp [SKind.dual, SKind.Holds, qD1]
    refine ⟨hb, ?_⟩
    have := congrArg (fun t => c⁻¹ * t) ha
    rw [mul_zero] at this; unfold qD1d at this
    have hid : a ^ 2 * c⁻¹ + a + c⁻¹ = c⁻¹ * (a ^ 2 + a * c + 1) := by
      calc a ^ 2 * c⁻¹ + a + c⁻¹ = a ^ 2 * c⁻¹ + a * (c * c⁻¹) + c⁻¹ := by rw [hci]; ring
        _ = c⁻¹ * (a ^ 2 + a * c + 1) := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_y0 at hk; unfold eqS_ya
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a ^ 2 * b * c⁻¹ + a * b * c⁻¹ ^ 2 + a * b * c⁻¹ +
        a * b + a * c⁻¹ ^ 2 + a * c⁻¹ + 1 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c + a * b * c ^ 2 + a * b * c +
          a * b + a * c + a + c ^ 2) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a ^ 2 * b * (c * c⁻¹) * c⁻¹ +
          a * b * c⁻¹ ^ 2 + a * b * (c * c⁻¹) * c⁻¹ + a * b * (c * c⁻¹) ^ 2 +
          a * c⁻¹ ^ 2 + a * (c * c⁻¹) * c⁻¹ + (c * c⁻¹) ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_y1 at hk; unfold eqS_ya1
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a * b ^ 2 * c⁻¹ + a * b * c⁻¹ ^ 2 + a * b * c⁻¹ +
        a * b + b * c⁻¹ ^ 2 + b + 1 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b * c ^ 2 + a * b * c +
          a * b + b * c ^ 2 + b + c ^ 2) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a * b ^ 2 * (c * c⁻¹) * c⁻¹ +
          a * b * c⁻¹ ^ 2 + a * b * (c * c⁻¹) * c⁻¹ + a * b * (c * c⁻¹) ^ 2 +
          b * c⁻¹ ^ 2 + b * (c * c⁻¹) ^ 2 + (c * c⁻¹) ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_x0 at hk; unfold eqS_xa
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a ^ 2 * b + a * b * c⁻¹ ^ 2 + a * c⁻¹ + a + c⁻¹ ^ 2 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c ^ 2 + a * b + a * c ^ 2 + a * c + 1) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a ^ 2 * b * (c * c⁻¹) ^ 2 +
          a * b * c⁻¹ ^ 2 + a * (c * c⁻¹) * c⁻¹ + a * (c * c⁻¹) ^ 2 + c⁻¹ ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_x1 at hk; unfold eqS_xa1
    have := congrArg (fun t => c⁻¹ * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 + a * b ^ 2 + a * b * c⁻¹ + c⁻¹ =
        c⁻¹ * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b + 1) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) + a * b ^ 2 * (c * c⁻¹) +
          a * b * c⁻¹ + c⁻¹ := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_xa at hk; unfold eqS_x0
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a ^ 2 * b * c⁻¹ ^ 2 + a * b + a * c⁻¹ ^ 2 + a * c⁻¹ + 1 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b + a * b * c ^ 2 + a * c + a + c ^ 2) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a ^ 2 * b * c⁻¹ ^ 2 +
          a * b * (c * c⁻¹) ^ 2 + a * c⁻¹ ^ 2 + a * (c * c⁻¹) * c⁻¹ +
          (c * c⁻¹) ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_xa1 at hk; unfold eqS_x1
    have := congrArg (fun t => c⁻¹ * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a * b ^ 2 * c⁻¹ + a * b + 1 =
        c⁻¹ * (a ^ 2 * b ^ 2 + a * b ^ 2 + a * b * c + c) := by
      calc _ = a ^ 2 * b ^ 2 * c⁻¹ + a * b ^ 2 * c⁻¹ + a * b * (c * c⁻¹) +
          (c * c⁻¹) := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_ya at hk; unfold eqS_y0
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a ^ 2 * b * c⁻¹ + a * b * c⁻¹ ^ 2 + a * b * c⁻¹ +
        a * b + a * c⁻¹ + a + c⁻¹ ^ 2 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c + a * b * c ^ 2 + a * b * c +
          a * b + a * c ^ 2 + a * c + 1) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a ^ 2 * b * (c * c⁻¹) * c⁻¹ +
          a * b * c⁻¹ ^ 2 + a * b * (c * c⁻¹) * c⁻¹ + a * b * (c * c⁻¹) ^ 2 +
          a * (c * c⁻¹) * c⁻¹ + a * (c * c⁻¹) ^ 2 + c⁻¹ ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]
  · dsimp [SKind.dual, SKind.Holds] at hk ⊢; unfold eqS_ya1 at hk; unfold eqS_y1
    have := congrArg (fun t => c⁻¹ ^ 2 * t) hk; rw [mul_zero] at this
    have hid : a ^ 2 * b ^ 2 * c⁻¹ + a * b ^ 2 * c⁻¹ + a * b * c⁻¹ ^ 2 + a * b * c⁻¹ +
        a * b + b * c⁻¹ ^ 2 + b + c⁻¹ ^ 2 =
        c⁻¹ ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b * c ^ 2 + a * b * c +
          a * b + b * c ^ 2 + b + 1) := by
      calc _ = a ^ 2 * b ^ 2 * (c * c⁻¹) * c⁻¹ + a * b ^ 2 * (c * c⁻¹) * c⁻¹ +
          a * b * c⁻¹ ^ 2 + a * b * (c * c⁻¹) * c⁻¹ + a * b * (c * c⁻¹) ^ 2 +
          b * c⁻¹ ^ 2 + b * (c * c⁻¹) ^ 2 + c⁻¹ ^ 2 := by rw [hci]; ring
        _ = _ := by ring
    rw [hid, this]

private lemma classify_special {F : Type*} [Field F] [DecidableEq F] (h2 : ∀ x : F, x + x = 0)
    {c a b x y : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (hs : IsSol c a b x y)
    (hsp : x = 0 ∨ x = 1 ∨ x = a ∨ x = a + 1 ∨ y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1) :
    ∃ k : SKind, k.Holds a b c ∧
      (k.xTag = some 0 → x = 0) ∧ (k.xTag = some 1 → x = 1) ∧
      (k.xTag = some 2 → x = a) ∧ (k.xTag = some 3 → x = a + 1) ∧
      (k.yTag = some 0 → y = 0) ∧ (k.yTag = some 1 → y = 1) ∧
      (k.yTag = some 2 → y = a) ∧ (k.yTag = some 3 → y = a + 1) ∧
      (k.xTag ≠ none ∨ k.yTag ≠ none) := by
  have ha10 : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have ha11 : a + 1 ≠ 1 := fun h => ha0 (by
    have := congrArg (fun t => t + 1) h
    rw [add_assoc, h2, add_zero] at this; exact this)
  have ha1a : a + 1 ≠ a := fun h => one_ne_zero (by
    have := congrArg (fun t => a + t) h
    rw [← add_assoc, h2, zero_add] at this; exact this)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have h1a : (1 : F) + a ≠ 0 := by rw [add_comm]; exact ha10
  have h1a1 : (1 : F) + a ≠ 1 := by rw [add_comm]; exact ha11
  have h_inv_clear : ∀ (u : F), u ≠ 0 → u ≠ 1 → swappedInverse u = u⁻¹ := fun u hu0 hu1 => by
    simp only [swappedInverse, hu0, hu1, ↓reduceIte]
  have h_s_x0 : ∀ (c' y : F), IsSol c' a b 0 y →
      y ≠ 0 → y ≠ 1 → y ≠ a → y ≠ a + 1 → eqS_x0 a b c' = 0 := by
    intro c' y hs hy0 hy1 hya hya1
    have hya0 : y + a ≠ 0 := fun h => hya ((add_eq_zero_iff_c2 h2 _ _).1 h)
    have hya1' : y + a ≠ 1 := fun h => hya1 (by
      have := congrArg (fun t => t + a) h
      rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
    have e1 := hs.1; have e2 := hs.2
    simp only [swappedInverse, ↓reduceIte, hy0, hy1, hya0, hya1', zero_add, ha0, ha1,
      mul_one] at e1 e2
    have p1 : (b + c') * y + 1 = 0 := by
      have h := congrArg (fun t => y * t) e1
      rw [mul_add, mul_inv_cancel₀ hy0] at h
      have hid : (b + c') * y + 1 = (1 + y * c') + y * b := by ring
      rw [hid, h, h2]
    have p2 : (a * b * c' + 1) * y + (a ^ 2 * b * c' + a * c' + a) = 0 := by
      have h := congrArg (fun t => a * (y + a) * t) e2
      have hl : a * (y + a) * (c' * (y + a)⁻¹ + a⁻¹) = a * c' + (y + a) := by
        rw [mul_add, show a * (y + a) * (c' * (y + a)⁻¹) = a * c' * ((y + a) * (y + a)⁻¹) by ring,
          mul_inv_cancel₀ hya0, mul_one,
          show a * (y + a) * a⁻¹ = (y + a) * (a * a⁻¹) by ring, mul_inv_cancel₀ ha0, mul_one]
      rw [hl] at h
      have hid : (a * b * c' + 1) * y + (a ^ 2 * b * c' + a * c' + a) =
          (a * c' + (y + a)) + a * (y + a) * (c' * b) := by ring
      rw [hid, h, h2]
    have hr := elim_lin1 p1 p2
    unfold eqS_x0
    refine eq_zero_of_eq_add_two_mul h2 hr (w := 1) ?_
    ring
  have h_s_x1 : ∀ (c' y : F), IsSol c' a b 1 y →
      y ≠ 0 → y ≠ 1 → y ≠ a → y ≠ a + 1 → eqS_x1 a b c' = 0 := by
    intro c' y hs hy0 hy1 hya hya1
    have hya0 : y + a ≠ 0 := fun h => hya ((add_eq_zero_iff_c2 h2 _ _).1 h)
    have hya1' : y + a ≠ 1 := fun h => hya1 (by
      have := congrArg (fun t => t + a) h
      rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
    have e1 := hs.1; have e2 := hs.2
    simp only [swappedInverse, ↓reduceIte, hy0, hy1, hya0, hya1', one_ne_zero, h1a, h1a1,
      mul_zero, add_zero] at e1 e2
    have p1 : b * y + 1 = 0 := by
      have h := congrArg (fun t => y * t) e1
      rw [mul_inv_cancel₀ hy0] at h
      have hid : b * y + 1 = 1 + y * b := by ring
      rw [hid, h, h2]
    have p2 : (c' * b * (a + 1) + 1) * y + (a * c' * b * (a + 1) + c' * (a + 1) + a) = 0 := by
      have h := congrArg (fun t => (1 + a) * (y + a) * t) e2
      have hl : (1 + a) * (y + a) * (c' * (y + a)⁻¹ + (1 + a)⁻¹) = c' * (1 + a) + (y + a) := by
        rw [mul_add, show (1 + a) * (y + a) * (c' * (y + a)⁻¹) =
            c' * (1 + a) * ((y + a) * (y + a)⁻¹) by ring, mul_inv_cancel₀ hya0, mul_one,
          show (1 + a) * (y + a) * (1 + a)⁻¹ = (y + a) * ((1 + a) * (1 + a)⁻¹) by ring,
          mul_inv_cancel₀ h1a, mul_one]
      rw [hl] at h
      have hid : (c' * b * (a + 1) + 1) * y + (a * c' * b * (a + 1) + c' * (a + 1) + a) =
          (c' * (1 + a) + (y + a)) + (1 + a) * (y + a) * (c' * b) := by ring
      rw [hid, h, h2]
    have hr := elim_lin1 p1 p2
    unfold eqS_x1
    refine eq_zero_of_eq_add_two_mul h2 hr (w := 1) ?_
    ring
  have h_s_y0 : ∀ (c' x : F), IsSol c' a b x 0 →
      x ≠ 0 → x ≠ 1 → x ≠ a → x ≠ a + 1 → eqS_y0 a b c' = 0 := by
    intro c' x hs hx0 hx1 hxa hxa1
    have hxa0 : x + a ≠ 0 := fun h => hxa ((add_eq_zero_iff_c2 h2 _ _).1 h)
    have hxa1' : x + a ≠ 1 := fun h => hxa1 (by
      have := congrArg (fun t => t + a) h
      rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
    have e1 := hs.1; have e2 := hs.2
    simp only [swappedInverse, ↓reduceIte, hx0, hx1, hxa0, hxa1', zero_add, ha0, ha1] at e1 e2
    have p1 : (b + 1) * x + c' = 0 := by
      have h := congrArg (fun t => x * t) e1
      rw [mul_add, mul_one, show x * (c' * x⁻¹) = c' * (x * x⁻¹) by ring,
        mul_inv_cancel₀ hx0, mul_one] at h
      have hid : (b + 1) * x + c' = (x + c') + x * b := by ring
      rw [hid, h, h2]
    have p2 : (a * b * c' + c') * x + (a ^ 2 * b * c' + a * c' + a) = 0 := by
      have h := congrArg (fun t => a * (x + a) * t) e2
      have hl : a * (x + a) * (c' * a⁻¹ + (x + a)⁻¹) = c' * (x + a) + a := by
        rw [mul_add, show a * (x + a) * (c' * a⁻¹) = c' * (x + a) * (a * a⁻¹) by ring,
          mul_inv_cancel₀ ha0, mul_one,
          show a * (x + a) * (x + a)⁻¹ = a * ((x + a) * (x + a)⁻¹) by ring,
          mul_inv_cancel₀ hxa0, mul_one]
      rw [hl] at h
      have hid : (a * b * c' + c') * x + (a ^ 2 * b * c' + a * c' + a) =
          (c' * (x + a) + a) + a * (x + a) * (c' * b) := by ring
      rw [hid, h, h2]
    have hr := elim_lin1 p1 p2
    unfold eqS_y0
    refine eq_zero_of_eq_add_two_mul h2 hr (w := a * b * c' ^ 2 + c' ^ 2) ?_
    ring
  have h_s_y1 : ∀ (c' x : F), IsSol c' a b x 1 →
      x ≠ 0 → x ≠ 1 → x ≠ a → x ≠ a + 1 → eqS_y1 a b c' = 0 := by
    intro c' x hs hx0 hx1 hxa hxa1
    have hxa0 : x + a ≠ 0 := fun h => hxa ((add_eq_zero_iff_c2 h2 _ _).1 h)
    have hxa1' : x + a ≠ 1 := fun h => hxa1 (by
      have := congrArg (fun t => t + a) h
      rw [add_assoc, h2, add_zero, add_comm] at this; exact this)
    have e1 := hs.1; have e2 := hs.2
    simp only [swappedInverse, ↓reduceIte, hx0, hx1, hxa0, hxa1', one_ne_zero, h1a, h1a1,
      zero_add] at e1 e2
    have p1 : b * x + c' = 0 := by
      have h := congrArg (fun t => x * t) e1
      rw [show x * (c' * x⁻¹) = c' * (x * x⁻¹) by ring, mul_inv_cancel₀ hx0, mul_one] at h
      have hid : b * x + c' = c' + x * b := by ring
      rw [hid, h, h2]
    have p2 : (c' * b * (a + 1) + c') * x + (a * c' * b * (a + 1) + a * c' + (a + 1)) = 0 := by
      have h := congrArg (fun t => (1 + a) * (x + a) * t) e2
      have hl : (1 + a) * (x + a) * (c' * (1 + a)⁻¹ + (x + a)⁻¹) = c' * (x + a) + (1 + a) := by
        rw [mul_add, show (1 + a) * (x + a) * (c' * (1 + a)⁻¹) =
            c' * (x + a) * ((1 + a) * (1 + a)⁻¹) by ring, mul_inv_cancel₀ h1a, mul_one,
          show (1 + a) * (x + a) * (x + a)⁻¹ = (1 + a) * ((x + a) * (x + a)⁻¹) by ring,
          mul_inv_cancel₀ hxa0, mul_one]
      rw [hl] at h
      have hid : (c' * b * (a + 1) + c') * x + (a * c' * b * (a + 1) + a * c' + (a + 1)) =
          (c' * (x + a) + (1 + a)) + (1 + a) * (x + a) * (c' * b) := by ring
      rw [hid, h, h2]
    have hr := elim_lin1 p1 p2
    unfold eqS_y1
    refine eq_zero_of_eq_add_two_mul h2 hr (w := a * b * c' ^ 2 + b * c' ^ 2 + c' ^ 2) ?_
    ring
  have h_d_0 : ∀ (c' y : F), c' ≠ 1 → IsSol c' a b 0 y →
      (y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1) →
      ∃ k : SKind, k.Holds a b c' ∧ k.xTag = some 0 ∧
        (k.yTag = some 0 → y = 0) ∧ (k.yTag = some 1 → y = 1) ∧
        (k.yTag = some 2 → y = a) ∧ (k.yTag = some 3 → y = a + 1) := by
    intro c' y hc1'' hs hy
    have hc1n : c' + 1 ≠ 0 := fun h => hc1'' ((add_eq_zero_iff_c2 h2 _ _).1 h)
    rcases hy with rfl | rfl | hy | hy
    · have e1 := hs.1; have e2 := hs.2
      simp only [swappedInverse, ↓reduceIte, zero_add, ha0, ha1, mul_one] at e1 e2
      have hb : b = c' + 1 := by rw [← e1, add_comm]
      have ha : a * c' + 1 = 0 := by
        have h := congrArg (fun t => a * t) e2
        rw [hb, mul_add, show a * (c' * a⁻¹) = c' * (a * a⁻¹) by ring,
          mul_inv_cancel₀ ha0, mul_one] at h
        have hm : (c' + 1) * (a * c' + 1) = 0 := by
          have hid : (c' + 1) * (a * c' + 1) = (c' + 1) + a * (c' * (c' + 1)) := by ring
          rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 h
        exact (mul_eq_zero.1 hm).resolve_left hc1n
      exact ⟨.d00, ⟨hb, ha⟩, rfl, fun _ => rfl, by simp [SKind.yTag], by simp [SKind.yTag],
        by simp [SKind.yTag]⟩
    · have e1 := hs.1; have e2 := hs.2
      simp only [swappedInverse, ↓reduceIte, zero_add, one_ne_zero, ha0, ha1, h1a, h1a1,
        mul_one] at e1 e2
      have hb : b = c' := e1.symm
      have hq : qD0 a c' = 0 := by
        rw [hb] at e2
        have h := congrArg (fun t => a * (1 + a) * t) e2
        have hl : a * (1 + a) * (c' * (1 + a)⁻¹ + a⁻¹) = a * c' + (1 + a) := by
          rw [mul_add, show a * (1 + a) * (c' * (1 + a)⁻¹) =
              a * c' * ((1 + a) * (1 + a)⁻¹) by ring, mul_inv_cancel₀ h1a, mul_one,
            show a * (1 + a) * a⁻¹ = (1 + a) * (a * a⁻¹) by ring, mul_inv_cancel₀ ha0, mul_one]
        rw [hl] at h
        unfold qD0
        have hid : a ^ 2 * c' ^ 2 + a * c' ^ 2 + a * c' + a + 1 =
            (a * c' + (1 + a)) + a * (1 + a) * (c' * c') := by ring
        rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 h
      exact ⟨.d01, ⟨hb, hq⟩, rfl, by simp [SKind.yTag], fun _ => rfl, by simp [SKind.yTag],
        by simp [SKind.yTag]⟩
    · exfalso
      rw [hy] at hs
      have e1 := hs.1; have e2 := hs.2
      simp only [swappedInverse, ↓reduceIte, zero_add, ha0, ha1, h2, mul_one] at e1 e2
      rw [add_comm c' a⁻¹, e1] at e2
      have h0 : (c' + 1) * b = 0 := by
        have hid : (c' + 1) * b = b + c' * b := by ring
        rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 e2
      exact mul_ne_zero hc1n hb0 h0
    · rw [hy] at hs
      have e1 := hs.1; have e2 := hs.2
      have ha1a' : a + 1 + a = 1 := by
        rw [add_comm a 1, add_assoc, h2, add_zero]
      simp only [swappedInverse, ↓reduceIte, zero_add, ha0, ha1, ha10, ha11, ha1a',
        one_ne_zero, mul_one, mul_zero] at e1 e2
      have hb : a * c' * b = 1 := by
        have h := congrArg (fun t => a * t) e2
        rw [mul_inv_cancel₀ ha0] at h
        have : a * (c' * b) = a * c' * b := by ring
        rw [← this]; exact h.symm
      have hq : qD0 a c' = 0 := by
        have h := congrArg (fun t => a * c' * (a + 1) * t) e1
        have hl : a * c' * (a + 1) * ((a + 1)⁻¹ + c') = a * c' + a * c' ^ 2 * (a + 1) := by
          rw [mul_add, show a * c' * (a + 1) * (a + 1)⁻¹ = a * c' * ((a + 1) * (a + 1)⁻¹) by ring,
            mul_inv_cancel₀ ha10, mul_one]; ring
        have hr : a * c' * (a + 1) * b = a + 1 := by
          calc a * c' * (a + 1) * b = (a + 1) * (a * c' * b) := by ring
            _ = a + 1 := by rw [hb, mul_one]
        rw [hl, hr] at h
        unfold qD0
        have hid : a ^ 2 * c' ^ 2 + a * c' ^ 2 + a * c' + a + 1 =
            (a * c' + a * c' ^ 2 * (a + 1)) + (a + 1) := by ring
        rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 h
      exact ⟨.d0a1, ⟨hb, hq⟩, rfl, by simp [SKind.yTag], by simp [SKind.yTag],
        by simp [SKind.yTag], fun _ => hy⟩
  have h_d_1 : ∀ (c' y : F), c' ≠ 1 → IsSol c' a b 1 y →
      (y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1) →
      ∃ k : SKind, k.Holds a b c' ∧ k.xTag = some 1 ∧
        (k.yTag = some 0 → y = 0) ∧ (k.yTag = some 1 → y = 1) ∧
        (k.yTag = some 2 → y = a) ∧ (k.yTag = some 3 → y = a + 1) := by
    intro c' y hc1'' hs hy
    have hc1n : c' + 1 ≠ 0 := fun h => hc1'' ((add_eq_zero_iff_c2 h2 _ _).1 h)
    rcases hy with rfl | rfl | hy | hy
    · have e1 := hs.1; have e2 := hs.2
      simp only [swappedInverse, ↓reduceIte, zero_add, one_ne_zero, ha0, ha1, h1a, h1a1,
        mul_zero, add_zero] at e1 e2
      have hb : b = 1 := e1.symm
      have hq : qD1 a c' = 0 := by
        rw [hb, mul_one] at e2
        have h := congrArg (fun t => a * (1 + a) * t) e2
        have hl : a * (1 + a) * (c' * a⁻¹ + (1 + a)⁻¹) = c' * (1 + a) + a := by
          rw [mul_add, show a * (1 + a) * (c' * a⁻¹) = c' * (1 + a) * (a * a⁻¹) by ring,
            mul_inv_cancel₀ ha0, mul_one,
            show a * (1 + a) * (1 + a)⁻¹ = a * ((1 + a) * (1 + a)⁻¹) by ring,
            mul_inv_cancel₀ h1a, mul_one]
        rw [hl] at h
        unfold qD1
        have hsum : (c' * (1 + a) + a) + a * (1 + a) * c' = 0 :=
          (add_eq_zero_iff_c2 h2 _ _).2 h
        exact eq_zero_of_eq_add_two_mul h2 hsum (w := -(a * c')) (by ring)
      exact ⟨.d10, ⟨hb, hq⟩, rfl, fun _ => rfl, by simp [SKind.yTag], by simp [SKind.yTag],
        by simp [SKind.yTag]⟩
    · exfalso
      have e1 := hs.1
      simp only [swappedInverse, ↓reduceIte, one_ne_zero, mul_zero, add_zero] at e1
      exact hb0 e1.symm
    · rw [hy] at hs
      have e1 := hs.1; have e2 := hs.2
      simp only [swappedInverse, ↓reduceIte, one_ne_zero, ha0, ha1, h1a, h1a1, h2,
        mul_zero, add_zero, mul_one] at e1 e2
      have hb : a * b = 1 := by
        have h := congrArg (fun t => a * t) e1
        rw [mul_inv_cancel₀ ha0] at h; exact h.symm
      have hq : qD1 a c' = 0 := by
        have h := congrArg (fun t => a * (1 + a) * t) e2
        have hl : a * (1 + a) * (c' + (1 + a)⁻¹) = a * (1 + a) * c' + a := by
          rw [mul_add, show a * (1 + a) * (1 + a)⁻¹ = a * ((1 + a) * (1 + a)⁻¹) by ring,
            mul_inv_cancel₀ h1a, mul_one]
        have hr : a * (1 + a) * (c' * b) = (1 + a) * c' := by
          calc a * (1 + a) * (c' * b) = (1 + a) * c' * (a * b) := by ring
            _ = (1 + a) * c' := by rw [hb, mul_one]
        rw [hl, hr] at h
        unfold qD1
        have hsum : (a * (1 + a) * c' + a) + (1 + a) * c' = 0 :=
          (add_eq_zero_iff_c2 h2 _ _).2 h
        exact eq_zero_of_eq_add_two_mul h2 hsum (w := -(a * c')) (by ring)
      exact ⟨.d1a, ⟨hb, hq⟩, rfl, by simp [SKind.yTag], by simp [SKind.yTag], fun _ => hy,
        by simp [SKind.yTag]⟩
    · exfalso
      rw [hy] at hs
      have e1 := hs.1; have e2 := hs.2
      have ha1a' : a + 1 + a = 1 := by rw [add_comm a 1, add_assoc, h2, add_zero]
      simp only [swappedInverse, ↓reduceIte, one_ne_zero, ha10, ha11, ha1a', h1a, h1a1,
        mul_zero, add_zero, zero_add] at e1 e2
      rw [add_comm 1 a] at e2
      have h0 : (c' + 1) * b = 0 := by
        have hid : (c' + 1) * b = b + c' * b := by ring
        rw [hid]; exact (add_eq_zero_iff_c2 h2 _ _).2 (e1.symm.trans e2)
      exact mul_ne_zero hc1n hb0 h0
  have hadd_a : ∀ u v : F, u + a = v → u = v + a := fun u v h => by
    have := congrArg (fun t => t + a) h
    rw [add_assoc, h2, add_zero] at this; exact this
  have hnot_shift : ∀ z : F, z ≠ 0 → z ≠ 1 → z ≠ a → z ≠ a + 1 →
      z + a ≠ 0 ∧ z + a ≠ 1 ∧ z + a ≠ a ∧ z + a ≠ a + 1 := by
    intro z hz0 hz1 hza hza1
    refine ⟨fun h => hza ((add_eq_zero_iff_c2 h2 _ _).1 h),
      fun h => hza1 (by have := hadd_a z 1 h; rwa [add_comm] at this),
      fun h => hz0 (by have := hadd_a z a h; rwa [h2] at this),
      fun h => hz1 (by
        have := hadd_a z (a + 1) h
        rwa [add_comm a 1, add_assoc, h2, add_zero] at this)⟩
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy : y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1
    · obtain ⟨k, hk, hxt, hy0, hy1, hya, hya1⟩ := h_d_0 c y hc1 hs hy
      exact ⟨k, hk, fun _ => rfl, (fun h => by rw [hxt] at h; cases h),
        (fun h => by rw [hxt] at h; cases h), (fun h => by rw [hxt] at h; cases h),
        hy0, hy1, hya, hya1, Or.inl (by rw [hxt]; simp)⟩
    · push Not at hy
      exact ⟨.sx0, h_s_x0 c y hs hy.1 hy.2.1 hy.2.2.1 hy.2.2.2,
        fun _ => rfl, by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
        by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag],
        Or.inl (by simp [SKind.xTag])⟩
  · by_cases hx1 : x = 1
    · subst hx1
      by_cases hy : y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1
      · obtain ⟨k, hk, hxt, hy0, hy1, hya, hya1⟩ := h_d_1 c y hc1 hs hy
        exact ⟨k, hk, (fun h => by rw [hxt] at h; cases h), fun _ => rfl,
          (fun h => by rw [hxt] at h; cases h), (fun h => by rw [hxt] at h; cases h),
          hy0, hy1, hya, hya1, Or.inl (by rw [hxt]; simp)⟩
      · push Not at hy
        exact ⟨.sx1, h_s_x1 c y hs hy.1 hy.2.1 hy.2.2.1 hy.2.2.2,
          by simp [SKind.xTag], fun _ => rfl, by simp [SKind.xTag], by simp [SKind.xTag],
          by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag],
          Or.inl (by simp [SKind.xTag])⟩
    · by_cases hxa : x = a
      · have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
        have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
        have hsd : IsSol c⁻¹ a b 0 (y + a) := by
          have h := isSol_dual h2 hc0 hs
          rwa [hxa, h2] at h
        by_cases hy : y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1
        · have hy' : y + a = 0 ∨ y + a = 1 ∨ y + a = a ∨ y + a = a + 1 := by
            rcases hy with rfl | rfl | hy | hy
            · exact Or.inr (Or.inr (Or.inl (zero_add a)))
            · exact Or.inr (Or.inr (Or.inr (add_comm 1 a)))
            · rw [hy]; exact Or.inl (h2 a)
            · rw [hy]; exact Or.inr (Or.inl (by rw [add_comm a 1, add_assoc, h2, add_zero]))
          obtain ⟨k, hk, hxt, hy0, hy1, hya, hya1⟩ := h_d_0 c⁻¹ (y + a) hci1 hsd hy'
          have hk' := skind_holds_dual hci0 hk
          rw [inv_inv] at hk'
          cases k <;> simp [SKind.xTag] at hxt
          · exact ⟨.daa, hk', by simp [SKind.xTag], by simp [SKind.xTag], fun _ => hxa,
              by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag],
              (fun _ => by have := hadd_a y 0 (hy0 rfl); rwa [zero_add] at this),
              by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
          · exact ⟨.daa1, hk', by simp [SKind.xTag], by simp [SKind.xTag], fun _ => hxa,
              by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag],
              by simp [SKind.yTag],
              (fun _ => by have := hadd_a y 1 (hy1 rfl); rwa [add_comm] at this),
              Or.inl (by simp [SKind.xTag])⟩
          · exact ⟨.da1, hk', by simp [SKind.xTag], by simp [SKind.xTag], fun _ => hxa,
              by simp [SKind.xTag], by simp [SKind.yTag],
              (fun _ => by
                have := hadd_a y (a + 1) (hya1 rfl)
                rwa [add_comm a 1, add_assoc, h2, add_zero] at this),
              by simp [SKind.yTag], by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
          · exact ⟨.sxa, hk', by simp [SKind.xTag], by simp [SKind.xTag], fun _ => hxa,
              by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag],
              by simp [SKind.yTag], by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
        · push Not at hy
          have hy' := hnot_shift y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
          have hq := h_s_x0 c⁻¹ (y + a) hsd hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2
          have hk' := skind_holds_dual hci0 (k := .sx0) hq
          rw [inv_inv] at hk'
          exact ⟨.sxa, hk', by simp [SKind.xTag], by simp [SKind.xTag], fun _ => hxa,
            by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag],
            by simp [SKind.yTag], by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
      · by_cases hxa1 : x = a + 1
        · have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
          have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
          have hxa1a : a + 1 + a = 1 := by rw [add_comm a 1, add_assoc, h2, add_zero]
          have hsd : IsSol c⁻¹ a b 1 (y + a) := by
            have h := isSol_dual h2 hc0 hs
            rwa [hxa1, hxa1a] at h
          by_cases hy : y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1
          · have hy' : y + a = 0 ∨ y + a = 1 ∨ y + a = a ∨ y + a = a + 1 := by
              rcases hy with rfl | rfl | hy | hy
              · exact Or.inr (Or.inr (Or.inl (zero_add a)))
              · exact Or.inr (Or.inr (Or.inr (add_comm 1 a)))
              · rw [hy]; exact Or.inl (h2 a)
              · rw [hy]; exact Or.inr (Or.inl (by rw [add_comm a 1, add_assoc, h2, add_zero]))
            obtain ⟨k, hk, hxt, hy0, hy1, hya, hya1⟩ := h_d_1 c⁻¹ (y + a) hci1 hsd hy'
            have hk' := skind_holds_dual hci0 hk
            rw [inv_inv] at hk'
            cases k <;> simp [SKind.xTag] at hxt
            · exact ⟨.da1a, hk', by simp [SKind.xTag], by simp [SKind.xTag],
                by simp [SKind.xTag], fun _ => hxa1, by simp [SKind.yTag], by simp [SKind.yTag],
                (fun _ => by have := hadd_a y 0 (hy0 rfl); rwa [zero_add] at this),
                by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
            · exact ⟨.da10, hk', by simp [SKind.xTag], by simp [SKind.xTag],
                by simp [SKind.xTag], fun _ => hxa1,
                (fun _ => by have := hadd_a y a (hya rfl); rwa [h2] at this),
                by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag],
                Or.inl (by simp [SKind.xTag])⟩
            · exact ⟨.sxa1, hk', by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
                fun _ => hxa1, by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag],
                by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
          · push Not at hy
            have hy' := hnot_shift y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
            have hq := h_s_x1 c⁻¹ (y + a) hsd hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2
            have hk' := skind_holds_dual hci0 (k := .sx1) hq
            rw [inv_inv] at hk'
            exact ⟨.sxa1, hk', by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
              fun _ => hxa1, by simp [SKind.yTag], by simp [SKind.yTag], by simp [SKind.yTag],
              by simp [SKind.yTag], Or.inl (by simp [SKind.xTag])⟩
        · have hy : y = 0 ∨ y = 1 ∨ y = a ∨ y = a + 1 := by
            rcases hsp with h | h | h | h | h | h | h | h
            · exact absurd h hx0
            · exact absurd h hx1
            · exact absurd h hxa
            · exact absurd h hxa1
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          rcases hy with rfl | rfl | hya | hya1
          · exact ⟨.sy0, h_s_y0 c x hs hx0 hx1 hxa hxa1,
              by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
              by simp [SKind.xTag], fun _ => rfl, by simp [SKind.yTag], by simp [SKind.yTag],
              by simp [SKind.yTag], Or.inr (by simp [SKind.yTag])⟩
          · exact ⟨.sy1, h_s_y1 c x hs hx0 hx1 hxa hxa1,
              by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
              by simp [SKind.xTag], by simp [SKind.yTag], fun _ => rfl, by simp [SKind.yTag],
              by simp [SKind.yTag], Or.inr (by simp [SKind.yTag])⟩
          · have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
            have hsd : IsSol c⁻¹ a b (x + a) 0 := by
              have h := isSol_dual h2 hc0 hs
              rwa [hya, h2] at h
            have hx' := hnot_shift x hx0 hx1 hxa hxa1
            have hq := h_s_y0 c⁻¹ (x + a) hsd hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
            have hk' := skind_holds_dual hci0 (k := .sy0) hq
            rw [inv_inv] at hk'
            exact ⟨.sya, hk', by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
              by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag], fun _ => hya,
              by simp [SKind.yTag], Or.inr (by simp [SKind.yTag])⟩
          · have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
            have hya1a : a + 1 + a = 1 := by rw [add_comm a 1, add_assoc, h2, add_zero]
            have hsd : IsSol c⁻¹ a b (x + a) 1 := by
              have h := isSol_dual h2 hc0 hs
              rwa [hya1, hya1a] at h
            have hx' := hnot_shift x hx0 hx1 hxa hxa1
            have hq := h_s_y1 c⁻¹ (x + a) hsd hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
            have hk' := skind_holds_dual hci0 (k := .sy1) hq
            rw [inv_inv] at hk'
            exact ⟨.sya1, hk', by simp [SKind.xTag], by simp [SKind.xTag], by simp [SKind.xTag],
              by simp [SKind.xTag], by simp [SKind.yTag], by simp [SKind.yTag],
              by simp [SKind.yTag], fun _ => hya1, Or.inr (by simp [SKind.yTag])⟩

private lemma no_pair_d00 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (h1 : SKind.d00.Holds a b c) {k2 : SKind} (h2k : k2.Holds a b c)
    (hdx : SKind.d00.xTag ≠ k2.xTag) (hdy : SKind.d00.yTag ≠ k2.yTag) : False := by
  rcases h1 with ⟨hb1, hq1⟩
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf2 := f2_ne_zero h2 hc1 h127
  have hf3a := f3a_ne_zero h2 hc1 h127
  have hf3b := f3b_ne_zero h2 hc1 h127
  cases k2
  · exact hdx rfl
  · exact hdx rfl
  · exact hdx rfl
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq2
    have heqb : (a * c + a - 1 : F) = 0 := by
      have h1' : (1) * b = c + 1 := by rw [one_mul]; exact hb1
      have h2' : (a) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a * c + a - 1 : F)
          = (a) * (c + 1) - (1) * (1) := by ring
        _ = (a) * ((1) * b) - (1) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_lin1 (x := a)
      (a1 := c) (a0 := 1)
      (b1 := c + 1) (b0 := -1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : (1 : F) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c + 1) ?_
      ring
    exact (one_ne_zero) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    have heqb : (c ^ 2 - 1 : F) = 0 := by
      have h1' : (1) * b = c + 1 := by rw [one_mul]; exact hb1
      have h2' : (c) * b = c + 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c ^ 2 - 1 : F)
          = (c) * (c + 1) - (1) * (c + 1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c ^ 2 - 1 : F) = 0 := heqb
    have hfac : (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c + 1) ?_
      ring
    exact (pow_ne_zero 2 hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0d at hq2
    have heqb : (c ^ 2 + c - 1 : F) = 0 := by
      have h1' : (1) * b = c + 1 := by rw [one_mul]; exact hb1
      have h2' : (c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c ^ 2 + c - 1 : F)
          = (c) * (c + 1) - (1) * (1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c ^ 2 + c - 1 : F) = 0 := heqb
    have hfac : f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 1) ?_
      unfold f2; ring
    exact (hf2) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0d at hq2
    have heqb : (a * c + a - c : F) = 0 := by
      have h1' : (1) * b = c + 1 := by rw [one_mul]; exact hb1
      have h2' : (a) * b = c := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a * c + a - c : F)
          = (a) * (c + 1) - (1) * (c) := by ring
        _ = (a) * ((1) * b) - (1) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_lin1 (x := a)
      (a1 := c) (a0 := 1)
      (b1 := c + 1) (b0 := -c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 2 + c + 1) ?_
      unfold f2; ring
    exact (hf2) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1d at hq2
    have heqb : (c : F) = 0 := by
      have h1' : (1) * b = c + 1 := by rw [one_mul]; exact hb1
      have h2' : (1) * b = 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c : F)
          = (1) * (c + 1) - (1) * (1) := by ring
        _ = (1) * ((1) * b) - (1) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c : F) = 0 := heqb
    have hfac : c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 0) ?_
      ring
    exact (hc0) hfac
  · exact hdy rfl
  · exact hdy rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y1 at h2k
    have hsub : a ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 2 + a ^ 2 * c
        + 2 * a * c ^ 3 + 4 * a * c ^ 2 + 3 * a * c + a + c ^ 3
        + 2 * c ^ 2 + c + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 3 + 2 * c ^ 2 + c)
      (b1 := 2 * c ^ 3 + 4 * c ^ 2 + 3 * c + 1)
      (b0 := c ^ 3 + 2 * c ^ 2 + c + 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 5 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 3) ?_
      ring
    exact (pow_ne_zero 5 hc0) hfac
  · exact hdx rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_x1 at h2k
    have hsub : a ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 2 + a ^ 2 * c
        + a * c ^ 3 + 2 * a * c ^ 2 + 2 * a * c + a + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 3 + 2 * c ^ 2 + c)
      (b1 := c ^ 3 + 2 * c ^ 2 + 2 * c + 1)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 4 + c ^ 3) ?_
      unfold f2; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf2)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa at h2k
    have hsub : a ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 2 + 2 * a ^ 2 * c
        + a ^ 2 + a * c ^ 3 + a * c ^ 2 + a * c + a + c ^ 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 3 + 2 * c ^ 2 + 2 * c + 1)
      (b1 := c ^ 3 + c ^ 2 + c + 1)
      (b0 := c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 0) ?_
      unfold f2; ring
    exact (hf2) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa1 at h2k
    have hsub : a ^ 2 * c ^ 2 + 2 * a ^ 2 * c + a ^ 2 + 2 * a * c ^ 2
        + 3 * a * c + a + c = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 2 + 2 * c + 1)
      (b1 := 2 * c ^ 2 + 3 * c + 1)
      (b0 := c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 3 + c ^ 2) ?_
      unfold f3a; ring
    exact (hf3a) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya at h2k
    have hsub : a ^ 2 * c ^ 3 + 3 * a ^ 2 * c ^ 2 + 2 * a ^ 2 * c
        + a * c ^ 3 + 3 * a * c ^ 2 + 3 * a * c + a + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 3 + 3 * c ^ 2 + 2 * c)
      (b1 := c ^ 3 + 3 * c ^ 2 + 3 * c + 1)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c * f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 4 + c ^ 3) ?_
      unfold f3a; ring
    exact (mul_ne_zero (hc0) (hf3a)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya1 at h2k
    have hsub : a ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 2 + a ^ 2 * c
        + 2 * a * c ^ 3 + 4 * a * c ^ 2 + 3 * a * c + a + c ^ 3 + c ^ 2
        + c + 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_lin2 (x := a)
      (a1 := c) (a0 := 1)
      (b2 := c ^ 3 + 2 * c ^ 2 + c)
      (b1 := 2 * c ^ 3 + 4 * c ^ 2 + 3 * c + 1)
      (b0 := c ^ 3 + c ^ 2 + c + 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f3b c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 4 + c ^ 3) ?_
      unfold f3b; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf3b)) hfac

private lemma no_pair_d01 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (h1 : SKind.d01.Holds a b c) {k2 : SKind} (h2k : k2.Holds a b c)
    (hdx : SKind.d01.xTag ≠ k2.xTag) (hdy : SKind.d01.yTag ≠ k2.yTag) : False := by
  rcases h1 with ⟨hb1, hq1⟩
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf2 := f2_ne_zero h2 hc1 h127
  have hf3b := f3b_ne_zero h2 hc1 h127
  have hf4c := f4c_ne_zero h2 hc1 h127
  have hf5a := f5a_ne_zero h2 hc1 h127
  cases k2
  · exact hdx rfl
  · exact hdx rfl
  · exact hdx rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1 at hq2
    have heqb : (c - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (1) * b = 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c - 1 : F)
          = (1) * (c) - (1) * (1) := by ring
        _ = (1) * ((1) * b) - (1) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c - 1 : F) = 0 := heqb
    have hfac : (c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 1) ?_
      ring
    exact (hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1 at hq2
    have heqb : (a * c - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (a) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a * c - 1 : F)
          = (a) * (c) - (1) * (1) := by ring
        _ = (a) * ((1) * b) - (1) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := c)
      (b0 := -1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 2) ?_
      unfold f2; ring
    exact (mul_ne_zero (hc0) (hf2)) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    have heqb : (c ^ 2 - c - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (c) * b = c + 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c ^ 2 - c - 1 : F)
          = (c) * (c) - (1) * (c + 1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c ^ 2 - c - 1 : F) = 0 := heqb
    have hfac : f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c + 1) ?_
      unfold f2; ring
    exact (hf2) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD0d at hq2
    have heqb : (c ^ 2 - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c ^ 2 - 1 : F)
          = (c) * (c) - (1) * (1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c ^ 2 - 1 : F) = 0 := heqb
    have hfac : (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c + 1) ?_
      ring
    exact (pow_ne_zero 2 hc1') hfac
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1d at hq2
    have heqb : (c - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (1) * b = 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c - 1 : F)
          = (1) * (c) - (1) * (1) := by ring
        _ = (1) * ((1) * b) - (1) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c - 1 : F) = 0 := heqb
    have hfac : (c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 1) ?_
      ring
    exact (hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1d at hq2
    have heqb : (a * c - 1 : F) = 0 := by
      have h1' : (1) * b = c := by rw [one_mul]; exact hb1
      have h2' : (a) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a * c - 1 : F)
          = (a) * (c) - (1) * (1) := by ring
        _ = (a) * ((1) * b) - (1) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := c)
      (b0 := -1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 2) ?_
      unfold f2; ring
    exact (mul_ne_zero (hc0) (hf2)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y0 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + a ^ 2 * c ^ 2 + a * c ^ 3 + a * c ^ 2
        + 2 * a * c + a + c ^ 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3 + c ^ 2)
      (b1 := c ^ 3 + c ^ 2 + 2 * c + 1)
      (b0 := c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 6 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 8 + c ^ 7 + c ^ 6) ?_
      ring
    exact (pow_ne_zero 6 hc0) hfac
  · exact hdy rfl
  · exact hdx rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_x1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + a * c ^ 3 + a * c + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3)
      (b1 := c ^ 3 + c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 7 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 7 - c ^ 6 + c ^ 5 - c ^ 4) ?_
      ring
    exact (pow_ne_zero 7 hc0) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + a ^ 2 * c + a * c ^ 3 + a * c + a
        + c ^ 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3 + c)
      (b1 := c ^ 3 + c + 1)
      (b0 := c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c * (f3b c) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 8 + c ^ 7 + c ^ 5 + c ^ 4 + c ^ 3 + c) ?_
      unfold f3b; ring
    exact (mul_ne_zero (hc0) (pow_ne_zero 2 hf3b)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 2 + 2 * a * c ^ 2 + c = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 2)
      (b1 := 2 * c ^ 2)
      (b0 := c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 3 * f4c c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 7 - c ^ 6 + 2 * c ^ 5) ?_
      unfold f4c; ring
    exact (mul_ne_zero (pow_ne_zero 3 hc0) (hf4c)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + a ^ 2 * c ^ 2 + a * c ^ 3
        + 2 * a * c ^ 2 + 2 * a * c + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3 + c ^ 2)
      (b1 := c ^ 3 + 2 * c ^ 2 + 2 * c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f4c c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 5 + c ^ 4 + c ^ 3) ?_
      unfold f4c; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf4c)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + 2 * a * c ^ 3 + a * c ^ 2 + a * c
        + c ^ 3 + c + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3)
      (b1 := 2 * c ^ 3 + c ^ 2 + c)
      (b0 := c ^ 3 + c + 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 4 * f5a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 9 + c ^ 6 + c ^ 5) ?_
      unfold f5a; ring
    exact (mul_ne_zero (pow_ne_zero 4 hc0) (hf5a)) hfac

private lemma no_pair_d0a1 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (h1 : SKind.d0a1.Holds a b c) {k2 : SKind} (h2k : k2.Holds a b c)
    (hdx : SKind.d0a1.xTag ≠ k2.xTag) (hdy : SKind.d0a1.yTag ≠ k2.yTag) : False := by
  rcases h1 with ⟨hb1, hq1⟩
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf2 := f2_ne_zero h2 hc1 h127
  have hf5a := f5a_ne_zero h2 hc1 h127
  have hf5b := f5b_ne_zero h2 hc1 h127
  have hf5c := f5c_ne_zero h2 hc1 h127
  have hf5d := f5d_ne_zero h2 hc1 h127
  cases k2
  · exact hdx rfl
  · exact hdx rfl
  · exact hdx rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1 at hq2
    have heqb : (-a * c + 1 : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (1) * b = 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c + 1 : F)
          = (1) * (1) - (a * c) * (1) := by ring
        _ = (1) * ((a * c) * b) - (a * c) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 2) ?_
      unfold f2; ring
    exact (mul_ne_zero (hc0) (hf2)) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1 at hq2
    have heqb : (-a * c + a : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (a) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c + a : F)
          = (a) * (1) - (a * c) * (1) := by ring
        _ = (a) * ((a * c) * b) - (a * c) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c) ?_
      ring
    exact (pow_ne_zero 2 hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    have heqb : (-a * c ^ 2 - a * c + c : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (c) * b = c + 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c ^ 2 - a * c + c : F)
          = (c) * (1) - (a * c) * (c + 1) := by ring
        _ = (c) * ((a * c) * b) - (a * c) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c ^ 2 - c)
      (b0 := c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c ^ 5 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 4 - 2 * c ^ 3 - c ^ 2) ?_
      ring
    exact (pow_ne_zero 5 hc0) hfac
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD0d at hq2
    have heqb : (-a * c ^ 2 + a : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (a) * b = c := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c ^ 2 + a : F)
          = (a) * (1) - (a * c) * (c) := by ring
        _ = (a) * ((a * c) * b) - (a * c) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c ^ 2 + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : (c + 1) ^ 4 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 3 + 4 * c ^ 2 + 2 * c) ?_
      ring
    exact (pow_ne_zero 4 hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1d at hq2
    have heqb : (-a * c + 1 : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (1) * b = 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c + 1 : F)
          = (1) * (1) - (a * c) * (1) := by ring
        _ = (1) * ((a * c) * b) - (a * c) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 2) ?_
      unfold f2; ring
    exact (mul_ne_zero (hc0) (hf2)) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD0 at hq1
    unfold qD1d at hq2
    have heqb : (-a * c + a : F) = 0 := by
      have h1' : (a * c) * b = 1 := hb1
      have h2' : (a) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (a * c) * t) h2'
      calc (-a * c + a : F)
          = (a) * (1) - (a * c) * (1) := by ring
        _ = (a) * ((a * c) * b) - (a * c) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b1 := -c + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c) ?_
      ring
    exact (pow_ne_zero 2 hc1') hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y0 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 3 * c ^ 3 + 2 * a ^ 3 * c ^ 2 + a ^ 2 * c ^ 4
        + a ^ 2 * c ^ 3 + a ^ 2 * c ^ 2 + 2 * a ^ 2 * c = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c
          + a * b * c ^ 2 + a * b * c + a * b + a * c + a + c ^ 2) =
          (a ^ 2 * c) * (a * c * b) ^ 2 +
          (a ^ 2 * c + a * c ^ 2 + a * c + a) * (a * c) * (a * c * b) +
          (a * c + a + c ^ 2) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b3 := c ^ 3 + 2 * c ^ 2)
      (b2 := c ^ 4 + c ^ 3 + c ^ 2 + 2 * c)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 7 * f5d c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 10 + c ^ 9 + 2 * c ^ 8 + 2 * c ^ 7 + 2 * c ^ 5) ?_
      unfold f5d; ring
    exact (mul_ne_zero (pow_ne_zero 7 hc0) (hf5d)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 4 + a ^ 2 * c ^ 3 + a ^ 2 * c ^ 2
        + 2 * a ^ 2 * c + a * c ^ 3 + 2 * a * c = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c
          + a * b * c ^ 2 + a * b * c + a * b + b * c ^ 2 + b
          + c ^ 2) =
          (a ^ 2 * c + a * c) * (a * c * b) ^ 2 +
          (a * c ^ 2 + a * c + a + c ^ 2 + 1) * (a * c) * (a * c * b) +
          (c ^ 2) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 4 + c ^ 3 + c ^ 2 + 2 * c)
      (b1 := c ^ 3 + 2 * c)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 4 * f5a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 9 + 2 * c ^ 7 + c ^ 6 + 2 * c ^ 5 + c ^ 4
          + c ^ 3) ?_
      unfold f5a; ring
    exact (mul_ne_zero (pow_ne_zero 4 hc0) (hf5a)) hfac
  · exact hdx rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_x1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 2 + 2 * a ^ 2 * c + a * c = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b + 1) =
          (a ^ 2 * c + a * c) * (a * c * b) ^ 2 +
          (a) * (a * c) * (a * c * b) +
          (1) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 2 + 2 * c)
      (b1 := c)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 3 * f2 c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 5 + c ^ 4 - c ^ 2) ?_
      unfold f2; ring
    exact (mul_ne_zero (pow_ne_zero 3 hc0) (hf2)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa at h2k
    unfold qD0 at hq1
    have hsub : a ^ 3 * c ^ 3 + a ^ 3 * c ^ 2 + a ^ 3 * c
        + a ^ 2 * c ^ 4 + a ^ 2 * c ^ 3 + a ^ 2 * c = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b + a * b * c ^ 2
          + a * c + a + c ^ 2) =
          (a ^ 2 * c) * (a * c * b) ^ 2 +
          (a ^ 2 + a * c ^ 2) * (a * c) * (a * c * b) +
          (a * c + a + c ^ 2) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b3 := c ^ 3 + c ^ 2 + c)
      (b2 := c ^ 4 + c ^ 3 + c)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 7 * f5b c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 10 + 2 * c ^ 9 + 2 * c ^ 8 + 2 * c ^ 7) ?_
      unfold f5b; ring
    exact (mul_ne_zero (pow_ne_zero 7 hc0) (hf5b)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa1 at h2k
    unfold qD0 at hq1
    have hsub : a ^ 2 * c ^ 3 + a ^ 2 * c ^ 2 + a ^ 2 + a = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 + a * b ^ 2 + a * b * c + c) =
          (a ^ 2 + a) * (a * c * b) ^ 2 +
          (a * c) * (a * c) * (a * c * b) +
          (c) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b2 := c ^ 3 + c ^ 2 + 1)
      (b1 := 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c * f5c c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 4 + c) ?_
      unfold f5c; ring
    exact (mul_ne_zero (hc0) (hf5c)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya at h2k
    unfold qD0 at hq1
    have hsub : a ^ 3 * c ^ 4 + a ^ 3 * c ^ 3 + a ^ 3 * c ^ 2
        + a ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 2 + 2 * a ^ 2 * c = 0 := by
      have hm := congrArg (fun t => (a * c) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a * c) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c
          + a * b * c ^ 2 + a * b * c + a * b + a * c ^ 2 + a * c
          + 1) =
          (a ^ 2 * c) * (a * c * b) ^ 2 +
          (a ^ 2 * c + a * c ^ 2 + a * c + a) * (a * c) * (a * c * b) +
          (a * c ^ 2 + a * c + 1) * (a * c) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 2) (v := c ^ 2 + c + 1) (w := 1)
      (b3 := c ^ 4 + c ^ 3 + c ^ 2)
      (b2 := c ^ 3 + 2 * c ^ 2 + 2 * c)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 6 * f5a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 11 + c ^ 10 + 2 * c ^ 9 + c ^ 8 + c ^ 7 + c ^ 6
          + c ^ 5) ?_
      unfold f5a; ring
    exact (mul_ne_zero (pow_ne_zero 6 hc0) (hf5a)) hfac
  · exact hdy rfl

private lemma no_pair_d10 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (h1 : SKind.d10.Holds a b c) {k2 : SKind} (h2k : k2.Holds a b c)
    (hdx : SKind.d10.xTag ≠ k2.xTag) (hdy : SKind.d10.yTag ≠ k2.yTag) : False := by
  rcases h1 with ⟨hb1, hq1⟩
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf3a := f3a_ne_zero h2 hc1 h127
  have hf4a := f4a_ne_zero h2 hc1 h127
  cases k2
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0 at hq2
    have heqb : (-c + 1 : F) = 0 := by
      have h1' : (1) * b = 1 := by rw [one_mul]; exact hb1
      have h2' : (1) * b = c := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (-c + 1 : F)
          = (1) * (1) - (1) * (c) := by ring
        _ = (1) * ((1) * b) - (1) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (-c + 1 : F) = 0 := heqb
    have hfac : (c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c) ?_
      ring
    exact (hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0 at hq2
    have heqb : (a * c - 1 : F) = 0 := by
      have h1' : (1) * b = 1 := by rw [one_mul]; exact hb1
      have h2' : (a * c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a * c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a * c - 1 : F)
          = (a * c) * (1) - (1) * (1) := by ring
        _ = (a * c) * ((1) * b) - (1) * ((a * c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := c)
      (b0 := -1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · exact hdx rfl
  · exact hdx rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    have heqb : (-1 : F) = 0 := by
      have h1' : (1) * b = 1 := by rw [one_mul]; exact hb1
      have h2' : (c) * b = c + 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (-1 : F)
          = (c) * (1) - (1) * (c + 1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (-1 : F) = 0 := heqb
    have hfac : (1 : F) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 1) ?_
      ring
    exact (one_ne_zero) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0d at hq2
    have heqb : (c - 1 : F) = 0 := by
      have h1' : (1) * b = 1 := by rw [one_mul]; exact hb1
      have h2' : (c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (c - 1 : F)
          = (c) * (1) - (1) * (1) := by ring
        _ = (c) * ((1) * b) - (1) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres : (c - 1 : F) = 0 := heqb
    have hfac : (c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 1) ?_
      ring
    exact (hc1') hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0d at hq2
    have heqb : (a - c : F) = 0 := by
      have h1' : (1) * b = 1 := by rw [one_mul]; exact hb1
      have h2' : (a) * b = c := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (1) * t) h2'
      calc (a - c : F)
          = (a) * (1) - (1) * (c) := by ring
        _ = (a) * ((1) * b) - (1) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := 1)
      (b0 := -c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD1d at hq2
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 1)
      (b1 := c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hq2; ring)
    have hfac : (c + 1) ^ 4 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 3 + 4 * c ^ 2 + 2 * c) ?_
      ring
    exact (pow_ne_zero 4 hc1') hfac
  · exact hdy rfl
  · exact hdy rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y1 at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 * c + a * c ^ 2 + 2 * a * c + a + 2 * c ^ 2 + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := c)
      (b1 := c ^ 2 + 2 * c + 1)
      (b0 := 2 * c ^ 2 + 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f4a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 6 + c ^ 5 - 3 * c ^ 4 + c ^ 3 + c ^ 2) ?_
      unfold f4a; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf4a)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_x0 at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 * c ^ 2 + a ^ 2 * c + a * c ^ 2 + a * c + a + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := c ^ 2 + c)
      (b1 := c ^ 2 + c + 1)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 6 - c ^ 5 + 2 * c ^ 3) ?_
      unfold f3a; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf3a)) hfac
  · exact hdx rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 * c + a ^ 2 + a * c ^ 2 + a * c + a + c ^ 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := c + 1)
      (b1 := c ^ 2 + c + 1)
      (b0 := c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c * f4a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 6 + c ^ 5 - c ^ 3 + c) ?_
      unfold f4a; ring
    exact (mul_ne_zero (hc0) (hf4a)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa1 at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 + a * c + a + c = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 1)
      (b1 := c + 1)
      (b0 := c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 4 + c ^ 3) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya at h2k
    unfold qD1 at hq1
    have hsub : 2 * a ^ 2 * c + 2 * a * c ^ 2 + 2 * a * c + a + 1 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 2 * c)
      (b1 := 2 * c ^ 2 + 2 * c + 1)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 6 - 4 * c ^ 5 - 4 * c ^ 4 + 3 * c ^ 3
          + c ^ 2) ?_
      ring
    exact (hc0) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya1 at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 * c + a * c ^ 2 + 2 * a * c + a + c ^ 2 + 2 = 0 := by
      rw [hb1] at h2k; refine Eq.trans ?_ h2k; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := c)
      (b1 := c ^ 2 + 2 * c + 1)
      (b0 := c ^ 2 + 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 5 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 6 - 4 * c ^ 4 + 2 * c ^ 3) ?_
      ring
    exact (pow_ne_zero 5 hc0) hfac

private lemma no_pair_d1a {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (h1 : SKind.d1a.Holds a b c) {k2 : SKind} (h2k : k2.Holds a b c)
    (hdx : SKind.d1a.xTag ≠ k2.xTag) (hdy : SKind.d1a.yTag ≠ k2.yTag) : False := by
  rcases h1 with ⟨hb1, hq1⟩
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf3a := f3a_ne_zero h2 hc1 h127
  have hf5a := f5a_ne_zero h2 hc1 h127
  cases k2
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    have heqb : (-a * c - a + 1 : F) = 0 := by
      have h1' : (a) * b = 1 := hb1
      have h2' : (1) * b = c + 1 := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (a) * t) h2'
      calc (-a * c - a + 1 : F)
          = (1) * (1) - (a) * (c + 1) := by ring
        _ = (1) * ((a) * b) - (a) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := -c - 1)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 2 - c) ?_
      unfold f3a; ring
    exact (hf3a) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0 at hq2
    have heqb : (-a * c + 1 : F) = 0 := by
      have h1' : (a) * b = 1 := hb1
      have h2' : (1) * b = c := by rw [one_mul]; exact hb2
      have hm1 := congrArg (fun t => (1) * t) h1'
      have hm2 := congrArg (fun t => (a) * t) h2'
      calc (-a * c + 1 : F)
          = (1) * (1) - (a) * (c) := by ring
        _ = (1) * ((a) * b) - (a) * ((1) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := -c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0 at hq2
    have heqb : (a * c - a : F) = 0 := by
      have h1' : (a) * b = 1 := hb1
      have h2' : (a * c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (a * c) * t) h1'
      have hm2 := congrArg (fun t => (a) * t) h2'
      calc (a * c - a : F)
          = (a * c) * (1) - (a) * (1) := by ring
        _ = (a * c) * ((a) * b) - (a) * ((a * c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := c - 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 2) ?_
      ring
    exact (mul_ne_zero (hc0) (pow_ne_zero 2 hc1')) hfac
  · exact hdx rfl
  · exact hdx rfl
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0d at hq2
    have heqb : (-a + c : F) = 0 := by
      have h1' : (a) * b = 1 := hb1
      have h2' : (c) * b = 1 := hb2
      have hm1 := congrArg (fun t => (c) * t) h1'
      have hm2 := congrArg (fun t => (a) * t) h2'
      calc (-a + c : F)
          = (c) * (1) - (a) * (1) := by ring
        _ = (c) * ((a) * b) - (a) * ((c) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := -1)
      (b0 := c)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD0d at hq2
    have heqb : (-a * c + a : F) = 0 := by
      have h1' : (a) * b = 1 := hb1
      have h2' : (a) * b = c := hb2
      have hm1 := congrArg (fun t => (a) * t) h1'
      have hm2 := congrArg (fun t => (a) * t) h2'
      calc (-a * c + a : F)
          = (a) * (1) - (a) * (c) := by ring
        _ = (a) * ((a) * b) - (a) * ((a) * b) :=
            congrArg₂ Sub.sub hm1.symm hm2.symm
        _ = 0 := by ring
    have hres := elim_quad1 (x := a)
      (u := c) (v := 1) (w := c)
      (b1 := -c + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ heqb; ring)
    have hfac : c * (c + 1) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 2) ?_
      ring
    exact (mul_ne_zero (hc0) (pow_ne_zero 2 hc1')) hfac
  · exact hdy rfl
  · rcases h2k with ⟨hb2, hq2⟩
    unfold qD1 at hq1
    unfold qD1d at hq2
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 1)
      (b1 := c)
      (b0 := 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hq2; ring)
    have hfac : (c + 1) ^ 4 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 3 + 4 * c ^ 2 + 2 * c) ?_
      ring
    exact (pow_ne_zero 4 hc1') hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y0 at h2k
    unfold qD1 at hq1
    have hsub : 2 * a ^ 3 * c + a ^ 3 + 2 * a ^ 2 * c ^ 2
        + 2 * a ^ 2 * c + a ^ 2 = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c
          + a * b * c ^ 2 + a * b * c + a * b + a * c + a + c ^ 2) =
          (a ^ 2 * c) * (a * b) ^ 2 +
          (a ^ 2 * c + a * c ^ 2 + a * c + a) * (a) * (a * b) +
          (a * c + a + c ^ 2) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c) (v := 1) (w := c)
      (b3 := 2 * c + 1)
      (b2 := 2 * c ^ 2 + 2 * c + 1)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 3 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 8 - 4 * c ^ 7 - 4 * c ^ 6 - c ^ 5 + c ^ 4
          + c ^ 3) ?_
      ring
    exact (pow_ne_zero 3 hc0) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_y1 at h2k
    unfold qD1 at hq1
    have hsub : 2 * a ^ 2 * c ^ 2 + 2 * a ^ 2 * c + a ^ 2 + a * c ^ 2
        + a * c + a = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c
          + a * b * c ^ 2 + a * b * c + a * b + b * c ^ 2 + b
          + c ^ 2) =
          (a ^ 2 * c + a * c) * (a * b) ^ 2 +
          (a * c ^ 2 + a * c + a + c ^ 2 + 1) * (a) * (a * b) +
          (c ^ 2) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 2 * c ^ 2 + 2 * c + 1)
      (b1 := c ^ 2 + c + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c * f5a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 6 - 4 * c ^ 5 - 3 * c ^ 4 + c ^ 2 + c) ?_
      unfold f5a; ring
    exact (mul_ne_zero (hc0) (hf5a)) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_x0 at h2k
    unfold qD1 at hq1
    have hsub : 2 * a ^ 3 * c ^ 2 + a ^ 3 * c + a ^ 2 * c + 2 * a ^ 2 = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c ^ 2 + a * b
          + a * c ^ 2 + a * c + 1) =
          (a ^ 2 * c) * (a * b) ^ 2 +
          (a ^ 2 * c ^ 2 + a) * (a) * (a * b) +
          (a * c ^ 2 + a * c + 1) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c) (v := 1) (w := c)
      (b3 := 2 * c ^ 2 + c)
      (b2 := c + 2)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 5 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 8 - 2 * c ^ 7 + c ^ 5 - c ^ 4) ?_
      ring
    exact (pow_ne_zero 5 hc0) hfac
  · exact hdx rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa at h2k
    unfold qD1 at hq1
    have hsub : a ^ 3 * c + 2 * a ^ 3 + 2 * a ^ 2 * c ^ 2 + a ^ 2 * c = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b + a * b * c ^ 2
          + a * c + a + c ^ 2) =
          (a ^ 2 * c) * (a * b) ^ 2 +
          (a ^ 2 + a * c ^ 2) * (a) * (a * b) +
          (a * c + a + c ^ 2) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c) (v := 1) (w := c)
      (b3 := c + 2)
      (b2 := 2 * c ^ 2 + c)
      (b1 := 0)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 5 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 8 - 2 * c ^ 7 + c ^ 5 - c ^ 4) ?_
      ring
    exact (pow_ne_zero 5 hc0) hfac
  · dsimp only [SKind.Holds] at h2k; unfold eqS_xa1 at h2k
    unfold qD1 at hq1
    have hsub : 2 * a ^ 2 * c + a ^ 2 + a = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 + a * b ^ 2 + a * b * c + c) =
          (a ^ 2 + a) * (a * b) ^ 2 +
          (a * c) * (a) * (a * b) +
          (c) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := 2 * c + 1)
      (b1 := 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -2 * c ^ 4 - 2 * c ^ 3 + c) ?_
      ring
    exact (hc0) hfac
  · exact hdy rfl
  · dsimp only [SKind.Holds] at h2k; unfold eqS_ya1 at h2k
    unfold qD1 at hq1
    have hsub : a ^ 2 * c ^ 2 + 2 * a ^ 2 * c + 2 * a ^ 2 + a * c ^ 2
        + a * c + a = 0 := by
      have hm := congrArg (fun t => (a) ^ 2 * t) h2k
      rw [mul_zero] at hm
      have hrw : (a) ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c
          + a * b * c ^ 2 + a * b * c + a * b + b * c ^ 2 + b + 1) =
          (a ^ 2 * c + a * c) * (a * b) ^ 2 +
          (a * c ^ 2 + a * c + a + c ^ 2 + 1) * (a) * (a * b) +
          (1) * (a) ^ 2 := by ring
      rw [hrw, hb1] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad2 (x := a)
      (u := c) (v := 1) (w := c)
      (b2 := c ^ 2 + 2 * c + 2)
      (b1 := c ^ 2 + c + 1)
      (b0 := 0)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hsub; ring)
    have hfac : c ^ 2 * f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 6 - 2 * c ^ 5 - 4 * c ^ 4 - 2 * c ^ 3 + c) ?_
      unfold f3a; ring
    exact (mul_ne_zero (pow_ne_zero 2 hc0) (hf3a)) hfac

private lemma no_pair_sy0_sya {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc1 : c ≠ 1) (ha1 : a ≠ 1)
    (h1 : eqS_y0 a b c = 0) (h2' : eqS_ya a b c = 0) : False := by
  have ha1' : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have h0 : (a + 1) * (c + 1) ^ 2 = 0 := by
    have hid : (a + 1) * (c + 1) ^ 2 = eqS_y0 a b c + eqS_ya a b c +
        2 * (-(a ^ 2 * b ^ 2 * c) - a ^ 2 * b * c - a * b * c ^ 2 - a * b * c - a * b -
          a * c + a * c + c) := by
      unfold eqS_y0 eqS_ya; ring
    rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
  exact mul_ne_zero ha1' (pow_ne_zero 2 hc1') h0

private lemma no_pair_sy1_sya1 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc1 : c ≠ 1)
    (h1 : eqS_y1 a b c = 0) (h2' : eqS_ya1 a b c = 0) : False := by
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have h0 : (c + 1) ^ 2 = 0 := by
    have hid : (c + 1) ^ 2 = eqS_y1 a b c + eqS_ya1 a b c +
        2 * (-(a ^ 2 * b ^ 2 * c) - a * b ^ 2 * c - a * b * c ^ 2 - a * b * c - a * b -
          b * c ^ 2 - b + c) := by
      unfold eqS_y1 eqS_ya1; ring
    rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
  exact pow_ne_zero 2 hc1' h0

private lemma no_pair_sy0_sxa {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc1 : c ≠ 1) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (h1 : eqS_y0 a b c = 0) (h2' : eqS_xa a b c = 0) : False := by
  have ha1' : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have h0 : a * (a + 1) * b * (c + 1) = 0 := by
    have hid : a * (a + 1) * b * (c + 1) = eqS_y0 a b c + eqS_xa a b c +
        2 * (-(a ^ 2 * b ^ 2 * c) - a * b * c ^ 2 - a * c - a - c ^ 2) := by
      unfold eqS_y0 eqS_xa; ring
    rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 ha1') hb0) hc1' h0

private lemma no_pair_sx0_sya {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (h1 : eqS_x0 a b c = 0) (h2' : eqS_ya a b c = 0) : False := by
  have ha1' : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have h0 : a * (a + 1) * b * c * (c + 1) = 0 := by
    have hid : a * (a + 1) * b * c * (c + 1) = eqS_x0 a b c + eqS_ya a b c +
        2 * (-(a ^ 2 * b ^ 2 * c) - a * b - a * c ^ 2 - a * c - 1) := by
      unfold eqS_x0 eqS_ya; ring
    rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 ha1') hb0) hc0) hc1' h0

private lemma no_pair_sx1_sxa1 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha1 : a ≠ 1)
    (h1 : eqS_x1 a b c = 0) (h2' : eqS_xa1 a b c = 0) : False := by
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hab : a * b = 1 := by
    have h0 : (c + 1) ^ 2 * (a * b + 1) = 0 := by
      have hid : (c + 1) ^ 2 * (a * b + 1) = eqS_x1 a b c + c * eqS_xa1 a b c +
          2 * (-(a ^ 2 * b ^ 2 * c) - a * b ^ 2 * c + a * b * c + c) := by
        unfold eqS_x1 eqS_xa1; ring
      rw [hid, h1, h2', mul_zero, zero_add, zero_add, two_mul, h2]
    exact (add_eq_zero_iff_c2 h2 _ _).1 ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hc1'))
  have hb1 : c * (b + 1) = 0 := by
    have hid : c * (b + 1) = eqS_x1 a b c +
        (a * b * c + b * c + c + 1) * (a * b + 1) +
        2 * (-(a ^ 2 * b ^ 2 * c) - a * b ^ 2 * c - a * b * c - a * b - 1) := by
      unfold eqS_x1; ring
    rw [hid, h1, hab, h2, mul_zero, zero_add, zero_add, two_mul, h2]
  have hb : b = 1 := (add_eq_zero_iff_c2 h2 _ _).1 ((mul_eq_zero.1 hb1).resolve_left hc0)
  rw [hb, mul_one] at hab
  exact ha1 hab

private lemma no_pair_sx0_sxa {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha1 : a ≠ 1)
    (h1 : eqS_x0 a b c = 0) (h2' : eqS_xa a b c = 0) : False := by
  have ha1' : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hab : a * b = 1 := by
    have h0 : (a + 1) * (c + 1) ^ 2 * (a * b + 1) = 0 := by
      have hid : (a + 1) * (c + 1) ^ 2 * (a * b + 1) = eqS_x0 a b c + eqS_xa a b c +
          2 * (-(a ^ 2 * b ^ 2 * c) + a ^ 2 * b * c + a * b * c + c) := by
        unfold eqS_x0 eqS_xa; ring
      rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
    exact (add_eq_zero_iff_c2 h2 _ _).1
      ((mul_eq_zero.1 h0).resolve_left (mul_ne_zero ha1' (pow_ne_zero 2 hc1')))
  have h0 : c * (a + 1) = 0 := by
    have hid : c * (a + 1) = eqS_x0 a b c +
        (a * b * c + a * c ^ 2 + c + 1) * (a * b + 1) +
        2 * (-(a ^ 2 * b ^ 2 * c) - a ^ 2 * b * c ^ 2 - a * b * c - a * b -
          a * c ^ 2 - 1) := by
      unfold eqS_x0; ring
    rw [hid, h1, hab, h2, mul_zero, zero_add, zero_add, two_mul, h2]
  exact mul_ne_zero hc0 ha1' h0

private lemma no_pair_sy0_sx0 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha1 : a ≠ 1)
    (h1 : eqS_y0 a b c = 0) (h2' : eqS_x0 a b c = 0) : False := by
  have ha1' : a + 1 ≠ 0 := fun h => ha1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have habc : a * b * c = c + 1 := by
    have h0 : (a + 1) * (c + 1) * (a * b * c + c + 1) = 0 := by
      have hid : (a + 1) * (c + 1) * (a * b * c + c + 1) = eqS_y0 a b c + eqS_x0 a b c +
          2 * (-(a ^ 2 * b ^ 2 * c) - a * b + c) := by
        unfold eqS_y0 eqS_x0; ring
      rw [hid, h1, h2', zero_add, zero_add, two_mul, h2]
    have hsum := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero ha1' hc1')
    exact (add_eq_zero_iff_c2 h2 (a * b * c) (c + 1)).1 (by rw [← hsum]; ring)
  have h0 : c ^ 2 = 0 := by
    have hid : c ^ 2 = c * eqS_x0 a b c +
        (a * b * c + a * c ^ 2 + c) * (a * b * c + c + 1) +
        2 * (-(a ^ 2 * b ^ 2 * c ^ 2) - a ^ 2 * b * c ^ 3 - a * b * c ^ 2 -
          a * b * c - a * c ^ 3 - a * c ^ 2 - c) := by
      unfold eqS_x0; ring
    have hz : a * b * c + c + 1 = 0 := by
      rw [habc]; have : c + 1 + c + 1 = 2 * (c + 1) := by ring
      rw [this, two_mul, h2]
    rw [hid, h2', hz, mul_zero, mul_zero, zero_add, zero_add, two_mul, h2]
  exact pow_ne_zero 2 hc0 h0

private lemma no_pair_sxa_sya {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha1 : a ≠ 1)
    (h1 : eqS_xa a b c = 0) (h2' : eqS_ya a b c = 0) : False := by
  have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
  exact no_pair_sy0_sx0 h2 hci0 hci1 ha1
    (skind_holds_dual hc0 (k := .sya) h2')
    (skind_holds_dual hc0 (k := .sxa) h1)

private lemma no_triple_sy1_sxa1 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hb0 : b ≠ 0) (h127 : c ^ 127 = 1)
    (hy1 : eqS_y1 a b c = 0) (hxa1 : eqS_xa1 a b c = 0)
    (hga : eqS_y0 a b c = 0 ∨ eqS_x0 a b c = 0 ∨ eqS_xa a b c = 0 ∨ eqS_ya a b c = 0) :
    False := by
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf2 := f2_ne_zero h2 hc1 h127
  have hf3a := f3a_ne_zero h2 hc1 h127
  have hf4c := f4c_ne_zero h2 hc1 h127
  have ha : a = c + 1 := by
    have h0 : b * (c + 1) * (a + c + 1) = 0 := by
      have hid : b * (c + 1) * (a + c + 1) = eqS_y1 a b c + c * eqS_xa1 a b c +
          2 * (-(a ^ 2 * b ^ 2 * c) - a * b ^ 2 * c - a * b * c ^ 2 - c ^ 2 + b * c) := by
        unfold eqS_y1 eqS_xa1; ring
      rw [hid, hy1, hxa1, mul_zero, zero_add, zero_add, two_mul, h2]
    have hsum := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hb0 hc1')
    exact (add_eq_zero_iff_c2 h2 a (c + 1)).1 (by rw [← hsum]; ring)
  subst ha
  unfold eqS_xa1 at hxa1
  have hq : (c ^ 2 + c) * b ^ 2 + (c ^ 2 + c) * b + c = 0 := by
    refine eq_zero_of_eq_add_two_mul h2 hxa1 (w := -(b ^ 2 * c) - b ^ 2) ?_
    ring
  rcases hga with h | h | h | h
  · unfold eqS_y0 at h
    have hg : (c ^ 3 + c) * b ^ 2 + (c + 1) * b + (1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 h
        (w := -b ^ 2 * c ^ 2 - b * c ^ 3 - 2 * b * c ^ 2 - b * c
          - c ^ 2 - c) ?_
      ring
    have hres := elim_quad2 hq hg
    have hfac : c ^ 2 * (c + 1) ^ 2 * (f2 c) ^ 2 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 7 + 4 * c ^ 6 + 6 * c ^ 5 + 4 * c ^ 4
          + 2 * c ^ 3) ?_
      unfold f2; ring
    exact
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 hc1')) (pow_ne_zero 2 hf2))
      hfac
  · unfold eqS_x0 at h
    have hg : (c ^ 3 + c) * b ^ 2 + (c ^ 4 + c ^ 2 + c + 1) * b + (c ^ 3 + c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 h
        (w := -b ^ 2 * c ^ 2 - b * c ^ 3 - c ^ 2) ?_
      ring
    have hres := elim_quad2 hq hg
    have hfac : c ^ 2 * (c + 1) ^ 2 * f4c c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 7 + c ^ 6 + 2 * c ^ 5 + c ^ 4 + c ^ 3) ?_
      unfold f4c; ring
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 hc1')) (hf4c)) hfac
  · unfold eqS_xa at h
    have hg : (c ^ 3 + c) * b ^ 2 + (c ^ 3 + 1) * b + (1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 h
        (w := -b ^ 2 * c ^ 2 - b * c ^ 2 - b * c - c ^ 2 - c) ?_
      ring
    have hres := elim_quad2 hq hg
    have hfac : c ^ 2 * (c + 1) ^ 2 * f4c c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := 2 * c ^ 7 + 2 * c ^ 6 + 2 * c ^ 5 + 2 * c ^ 4
          + 2 * c ^ 3) ?_
      unfold f4c; ring
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 hc1')) (hf4c)) hfac
  · unfold eqS_ya at h
    have hg : (c ^ 3 + c) * b ^ 2 + (c + 1) * b + (c ^ 3 + c + 1) = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 h
        (w := -b ^ 2 * c ^ 2 - b * c ^ 3 - 2 * b * c ^ 2 - b * c
          - c ^ 2) ?_
      ring
    have hres := elim_quad2 hq hg
    have hfac : c ^ 2 * (c + 1) ^ 2 * f3a c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 10 - c ^ 9 - 2 * c ^ 8 - c ^ 7 + c ^ 5 + c ^ 4
          + c ^ 3) ?_
      unfold f3a; ring
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc0) (pow_ne_zero 2 hc1')) (hf3a)) hfac

private lemma no_triple_sy1_sx1 {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    (hy1 : eqS_y1 a b c = 0) (hx1 : eqS_x1 a b c = 0)
    (hga : eqS_y0 a b c = 0 ∨ eqS_x0 a b c = 0 ∨ eqS_xa a b c = 0 ∨ eqS_ya a b c = 0) :
    False := by
  have hc1' : c + 1 ≠ 0 := fun h => hc1 ((add_eq_zero_iff_c2 h2 _ _).1 h)
  have hf4b := f4b_ne_zero h2 hc1 h127
  have hlin : (a * c + c + 1) * b = c + 1 := by
    have h0 : (c + 1) * ((a * c + c + 1) * b + (c + 1)) = 0 := by
      have hid : (c + 1) * ((a * c + c + 1) * b + (c + 1)) = eqS_y1 a b c + eqS_x1 a b c +
          2 * (-(a ^ 2 * b ^ 2 * c) - a * b ^ 2 * c - a * b + b * c + c) := by
        unfold eqS_y1 eqS_x1; ring
      rw [hid, hy1, hx1, zero_add, zero_add, two_mul, h2]
    exact (add_eq_zero_iff_c2 h2 _ _).1 ((mul_eq_zero.1 h0).resolve_left hc1')
  have hq1 : a ^ 2 * c ^ 3 + 4 * a ^ 2 * c ^ 2 + 2 * a ^ 2 * c
      + a * c ^ 3 + 5 * a * c ^ 2 + 5 * a * c + a + c ^ 2 + 2 * c + 1 = 0 := by
    unfold eqS_x1 at hx1
    have hm := congrArg (fun t => (a * c + c + 1) ^ 2 * t) hx1
    rw [mul_zero] at hm
    have hrw : (a * c + c + 1) ^ 2 * (a ^ 2 * b ^ 2 * c + a * b ^ 2 * c + a * b + 1) =
        (a ^ 2 * c + a * c) * ((a * c + c + 1) * b) ^ 2 +
        (a) * (a * c + c + 1) * ((a * c + c + 1) * b) +
        (1) * (a * c + c + 1) ^ 2 := by ring
    rw [hrw, hlin] at hm; refine Eq.trans ?_ hm; ring
  rcases hga with h | h | h | h
  · unfold eqS_y0 at h
    have hg : 2 * a ^ 3 * c ^ 3 + 2 * a ^ 3 * c ^ 2
        + 2 * a ^ 2 * c ^ 4 + 6 * a ^ 2 * c ^ 3 + 10 * a ^ 2 * c ^ 2
        + 5 * a ^ 2 * c + 3 * a * c ^ 4 + 6 * a * c ^ 3 + 7 * a * c ^ 2
        + 6 * a * c + 2 * a + c ^ 4 + 2 * c ^ 3 + c ^ 2 = 0 := by
      have hm := congrArg (fun t => (a * c + c + 1) ^ 2 * t) h
      rw [mul_zero] at hm
      have hrw : (a * c + c + 1) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c
          + a * b * c ^ 2 + a * b * c + a * b + a * c + a + c ^ 2) =
          (a ^ 2 * c) * ((a * c + c + 1) * b) ^ 2 +
          (a ^ 2 * c + a * c ^ 2 + a * c + a) * (a * c + c + 1) * ((a * c + c + 1) * b) +
          (a * c + a + c ^ 2) * (a * c + c + 1) ^ 2 := by ring
      rw [hrw, hlin] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 3 + 4 * c ^ 2 + 2 * c) (v := c ^ 3 + 5 * c ^ 2 + 5 * c + 1) (w := c ^ 2 + 2 * c + 1)
      (b3 := 2 * c ^ 3 + 2 * c ^ 2)
      (b2 := 2 * c ^ 4 + 6 * c ^ 3 + 10 * c ^ 2 + 5 * c)
      (b1 := 3 * c ^ 4 + 6 * c ^ 3 + 7 * c ^ 2 + 6 * c + 2)
      (b0 := c ^ 4 + 2 * c ^ 3 + c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hg; ring)
    have hfac : c ^ 8 * (c + 1) ^ 6 * f4b c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 18 - 17 * c ^ 17 - 104 * c ^ 16 - 314 * c ^ 15
          - 466 * c ^ 14 - 81 * c ^ 13 + 1017 * c ^ 12 + 2127 * c ^ 11
          + 2328 * c ^ 10 + 1604 * c ^ 9 + 715 * c ^ 8 + 199 * c ^ 7
          + 31 * c ^ 6 + 2 * c ^ 5) ?_
      unfold f4b; ring
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hc0) (pow_ne_zero 6 hc1')) (hf4b)) hfac
  · unfold eqS_x0 at h
    have hg : 2 * a ^ 3 * c ^ 4 + 2 * a ^ 3 * c ^ 3
        + 3 * a ^ 2 * c ^ 4 + 7 * a ^ 2 * c ^ 3 + 7 * a ^ 2 * c ^ 2
        + 2 * a ^ 2 * c + a * c ^ 4 + 3 * a * c ^ 3 + 6 * a * c ^ 2
        + 5 * a * c + a + c ^ 2 + 2 * c + 1 = 0 := by
      have hm := congrArg (fun t => (a * c + c + 1) ^ 2 * t) h
      rw [mul_zero] at hm
      have hrw : (a * c + c + 1) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c ^ 2
          + a * b + a * c ^ 2 + a * c + 1) =
          (a ^ 2 * c) * ((a * c + c + 1) * b) ^ 2 +
          (a ^ 2 * c ^ 2 + a) * (a * c + c + 1) * ((a * c + c + 1) * b) +
          (a * c ^ 2 + a * c + 1) * (a * c + c + 1) ^ 2 := by ring
      rw [hrw, hlin] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 3 + 4 * c ^ 2 + 2 * c) (v := c ^ 3 + 5 * c ^ 2 + 5 * c + 1) (w := c ^ 2 + 2 * c + 1)
      (b3 := 2 * c ^ 4 + 2 * c ^ 3)
      (b2 := 3 * c ^ 4 + 7 * c ^ 3 + 7 * c ^ 2 + 2 * c)
      (b1 := c ^ 4 + 3 * c ^ 3 + 6 * c ^ 2 + 5 * c + 1)
      (b0 := c ^ 2 + 2 * c + 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hg; ring)
    have hfac : c ^ 11 * (c + 1) ^ 6 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 18 + 14 * c ^ 17 + 80 * c ^ 16 + 247 * c ^ 15
          + 434 * c ^ 14 + 357 * c ^ 13 - 162 * c ^ 12 - 803 * c ^ 11
          - 1023 * c ^ 10 - 731 * c ^ 9 - 314 * c ^ 8 - 76 * c ^ 7
          - 8 * c ^ 6) ?_
      ring
    exact (mul_ne_zero (pow_ne_zero 11 hc0) (pow_ne_zero 6 hc1')) hfac
  · unfold eqS_xa at h
    have hg : a ^ 3 * c ^ 3 + 2 * a ^ 3 * c ^ 2 + a ^ 3 * c
        + 2 * a ^ 2 * c ^ 4 + 4 * a ^ 2 * c ^ 3 + 7 * a ^ 2 * c ^ 2
        + 5 * a ^ 2 * c + a ^ 2 + 3 * a * c ^ 4 + 5 * a * c ^ 3
        + 4 * a * c ^ 2 + 3 * a * c + a + c ^ 4 + 2 * c ^ 3 + c ^ 2 = 0 := by
      have hm := congrArg (fun t => (a * c + c + 1) ^ 2 * t) h
      rw [mul_zero] at hm
      have hrw : (a * c + c + 1) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b
          + a * b * c ^ 2 + a * c + a + c ^ 2) =
          (a ^ 2 * c) * ((a * c + c + 1) * b) ^ 2 +
          (a ^ 2 + a * c ^ 2) * (a * c + c + 1) * ((a * c + c + 1) * b) +
          (a * c + a + c ^ 2) * (a * c + c + 1) ^ 2 := by ring
      rw [hrw, hlin] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 3 + 4 * c ^ 2 + 2 * c) (v := c ^ 3 + 5 * c ^ 2 + 5 * c + 1) (w := c ^ 2 + 2 * c + 1)
      (b3 := c ^ 3 + 2 * c ^ 2 + c)
      (b2 := 2 * c ^ 4 + 4 * c ^ 3 + 7 * c ^ 2 + 5 * c + 1)
      (b1 := 3 * c ^ 4 + 5 * c ^ 3 + 4 * c ^ 2 + 3 * c + 1)
      (b0 := c ^ 4 + 2 * c ^ 3 + c ^ 2)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hg; ring)
    have hfac : c ^ 8 * (c + 1) ^ 6 * f4b c = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := -c ^ 18 - 18 * c ^ 17 - 120 * c ^ 16 - 424 * c ^ 15
          - 898 * c ^ 14 - 1167 * c ^ 13 - 831 * c ^ 12 - 57 * c ^ 11
          + 528 * c ^ 10 + 587 * c ^ 9 + 339 * c ^ 8 + 117 * c ^ 7
          + 23 * c ^ 6 + 2 * c ^ 5) ?_
      unfold f4b; ring
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hc0) (pow_ne_zero 6 hc1')) (hf4b)) hfac
  · unfold eqS_ya at h
    have hg : a ^ 3 * c ^ 4 + 2 * a ^ 3 * c ^ 3 + a ^ 3 * c ^ 2
        + 3 * a ^ 2 * c ^ 4 + 8 * a ^ 2 * c ^ 3 + 9 * a ^ 2 * c ^ 2
        + 3 * a ^ 2 * c + 2 * a * c ^ 4 + 6 * a * c ^ 3 + 9 * a * c ^ 2
        + 6 * a * c + a + c ^ 2 + 2 * c + 1 = 0 := by
      have hm := congrArg (fun t => (a * c + c + 1) ^ 2 * t) h
      rw [mul_zero] at hm
      have hrw : (a * c + c + 1) ^ 2 * (a ^ 2 * b ^ 2 * c + a ^ 2 * b * c
          + a * b * c ^ 2 + a * b * c + a * b + a * c ^ 2 + a * c
          + 1) =
          (a ^ 2 * c) * ((a * c + c + 1) * b) ^ 2 +
          (a ^ 2 * c + a * c ^ 2 + a * c + a) * (a * c + c + 1) * ((a * c + c + 1) * b) +
          (a * c ^ 2 + a * c + 1) * (a * c + c + 1) ^ 2 := by ring
      rw [hrw, hlin] at hm; refine Eq.trans ?_ hm; ring
    have hres := elim_quad3 (x := a)
      (u := c ^ 3 + 4 * c ^ 2 + 2 * c) (v := c ^ 3 + 5 * c ^ 2 + 5 * c + 1) (w := c ^ 2 + 2 * c + 1)
      (b3 := c ^ 4 + 2 * c ^ 3 + c ^ 2)
      (b2 := 3 * c ^ 4 + 8 * c ^ 3 + 9 * c ^ 2 + 3 * c)
      (b1 := 2 * c ^ 4 + 6 * c ^ 3 + 9 * c ^ 2 + 6 * c + 1)
      (b0 := c ^ 2 + 2 * c + 1)
      (by refine Eq.trans ?_ hq1; ring)
      (by refine Eq.trans ?_ hg; ring)
    have hfac : c ^ 7 * (c + 1) ^ 6 = 0 := by
      refine eq_zero_of_eq_add_two_mul h2 hres
        (w := c ^ 17 + 15 * c ^ 16 + 97 * c ^ 15 + 360 * c ^ 14
          + 862 * c ^ 13 + 1414 * c ^ 12 + 1639 * c ^ 11 + 1358 * c ^ 10
          + 800 * c ^ 9 + 327 * c ^ 8 + 88 * c ^ 7 + 14 * c ^ 6 + c ^ 5) ?_
      ring
    exact (mul_ne_zero (pow_ne_zero 7 hc0) (pow_ne_zero 6 hc1')) hfac

private lemma no_pair_any_D {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (h127 : c ^ 127 = 1)
    {k1 k2 : SKind} (h1 : k1.Holds a b c) (h2k : k2.Holds a b c)
    (hdx : k1.xTag ≠ k2.xTag) (hdy : k1.yTag ≠ k2.yTag)
    (hD : k1.xTag ≠ none ∧ k1.yTag ≠ none) : False := by
  have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
  have hci127 : c⁻¹ ^ 127 = 1 := by rw [inv_pow, h127, inv_one]
  have hdual_dx : k1.dual.xTag ≠ k2.dual.xTag := by
    cases k1 <;> cases k2 <;> simp [SKind.dual, SKind.xTag] at hdx ⊢
  have hdual_dy : k1.dual.yTag ≠ k2.dual.yTag := by
    cases k1 <;> cases k2 <;> simp [SKind.dual, SKind.yTag] at hdy ⊢
  cases k1
  · exact no_pair_d00 h2 hc0 hc1 h127 h1 h2k hdx hdy
  · exact no_pair_d01 h2 hc0 hc1 h127 h1 h2k hdx hdy
  · exact no_pair_d0a1 h2 hc0 hc1 h127 h1 h2k hdx hdy
  · exact no_pair_d10 h2 hc0 hc1 h127 h1 h2k hdx hdy
  · exact no_pair_d1a h2 hc0 hc1 h127 h1 h2k hdx hdy
  · exact no_pair_d00 h2 hci0 hci1 hci127
      (skind_holds_dual hc0 h1) (skind_holds_dual hc0 h2k) hdual_dx hdual_dy
  · exact no_pair_d01 h2 hci0 hci1 hci127
      (skind_holds_dual hc0 h1) (skind_holds_dual hc0 h2k) hdual_dx hdual_dy
  · exact no_pair_d0a1 h2 hci0 hci1 hci127
      (skind_holds_dual hc0 h1) (skind_holds_dual hc0 h2k) hdual_dx hdual_dy
  · exact no_pair_d10 h2 hci0 hci1 hci127
      (skind_holds_dual hc0 h1) (skind_holds_dual hc0 h2k) hdual_dx hdual_dy
  · exact no_pair_d1a h2 hci0 hci1 hci127
      (skind_holds_dual hc0 h1) (skind_holds_dual hc0 h2k) hdual_dx hdual_dy
  all_goals simp [SKind.xTag, SKind.yTag] at hD

private def SKind.grp : SKind → Fin 3
  | .sy0 | .sx0 | .sxa | .sya => 0
  | .sx1 | .sxa1 => 1
  | .sy1 | .sya1 => 2
  | _ => 0

private lemma no_same_grp_S {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    {k1 k2 : SKind} (h1 : k1.Holds a b c) (h2k : k2.Holds a b c)
    (hne : k1 ≠ k2) (hS1 : k1.xTag = none ∨ k1.yTag = none)
    (hS2 : k2.xTag = none ∨ k2.yTag = none) (hgrp : k1.grp = k2.grp) : False := by
  cases k1 <;> cases k2 <;> simp [SKind.xTag, SKind.yTag, SKind.grp] at hne hS1 hS2 hgrp
  · exact no_pair_sy0_sx0 h2 hc0 hc1 ha1 h1 h2k
  · exact no_pair_sy0_sxa h2 hc1 ha0 ha1 hb0 h1 h2k
  · exact no_pair_sy0_sya h2 hc1 ha1 h1 h2k
  · exact no_pair_sy1_sya1 h2 hc1 h1 h2k
  · exact no_pair_sy0_sx0 h2 hc0 hc1 ha1 h2k h1
  · exact no_pair_sx0_sxa h2 hc0 hc1 ha1 h1 h2k
  · exact no_pair_sx0_sya h2 hc0 hc1 ha0 ha1 hb0 h1 h2k
  · exact no_pair_sx1_sxa1 h2 hc0 hc1 ha1 h1 h2k
  · exact no_pair_sy0_sxa h2 hc1 ha0 ha1 hb0 h2k h1
  · exact no_pair_sx0_sxa h2 hc0 hc1 ha1 h2k h1
  · exact no_pair_sxa_sya h2 hc0 hc1 ha1 h1 h2k
  · exact no_pair_sx1_sxa1 h2 hc0 hc1 ha1 h2k h1
  · exact no_pair_sy0_sya h2 hc1 ha1 h2k h1
  · exact no_pair_sx0_sya h2 hc0 hc1 ha0 ha1 hb0 h2k h1
  · exact no_pair_sxa_sya h2 hc0 hc1 ha1 h2k h1
  · exact no_pair_sy1_sya1 h2 hc1 h2k h1

private lemma no_triple_012_S {F : Type*} [Field F] (h2 : ∀ x : F, x + x = 0)
    {a b c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hb0 : b ≠ 0) (h127 : c ^ 127 = 1)
    {k0 k1 k2 : SKind} (h0 : k0.Holds a b c) (h1 : k1.Holds a b c) (h2k : k2.Holds a b c)
    (hS0 : k0.xTag = none ∨ k0.yTag = none)
    (hS1 : k1.xTag = none ∨ k1.yTag = none)
    (hS2 : k2.xTag = none ∨ k2.yTag = none)
    (hg0 : k0.grp = 0) (hg1 : k1.grp = 1) (hg2 : k2.grp = 2) : False := by
  have hga : eqS_y0 a b c = 0 ∨ eqS_x0 a b c = 0 ∨ eqS_xa a b c = 0 ∨ eqS_ya a b c = 0 := by
    cases k0 <;> simp [SKind.xTag, SKind.yTag, SKind.grp] at hS0 hg0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  have hci0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
  have hci1 : c⁻¹ ≠ 1 := fun h => hc1 (by simpa using congrArg Inv.inv h)
  have hci127 : c⁻¹ ^ 127 = 1 := by rw [inv_pow, h127, inv_one]
  have hga_d : eqS_y0 a b c⁻¹ = 0 ∨ eqS_x0 a b c⁻¹ = 0 ∨
      eqS_xa a b c⁻¹ = 0 ∨ eqS_ya a b c⁻¹ = 0 := by
    rcases hga with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (skind_holds_dual hc0 (k := .sy0) h)))
    · exact Or.inr (Or.inr (Or.inl (skind_holds_dual hc0 (k := .sx0) h)))
    · exact Or.inr (Or.inl (skind_holds_dual hc0 (k := .sxa) h))
    · exact Or.inl (skind_holds_dual hc0 (k := .sya) h)
  cases k1 <;> simp [SKind.xTag, SKind.yTag, SKind.grp] at hS1 hg1
  · cases k2 <;> simp [SKind.xTag, SKind.yTag, SKind.grp] at hS2 hg2
    · exact no_triple_sy1_sx1 h2 hc0 hc1 h127 h2k h1 hga
    · exact no_triple_sy1_sxa1 h2 hci0 hci1 hb0 hci127
        (skind_holds_dual hc0 (k := .sya1) h2k)
        (skind_holds_dual hc0 (k := .sx1) h1) hga_d
  · cases k2 <;> simp [SKind.xTag, SKind.yTag, SKind.grp] at hS2 hg2
    · exact no_triple_sy1_sxa1 h2 hc0 hc1 hb0 h127 h2k h1 hga
    · exact no_triple_sy1_sx1 h2 hci0 hci1 hci127
        (skind_holds_dual hc0 (k := .sya1) h2k)
        (skind_holds_dual hc0 (k := .sxa1) h1) hga_d

private lemma cBCT_le_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : ∀ x : F, x + x = 0) (h127 : ∀ x : F, x ≠ 0 → x ^ 127 = 1)
    {c a b : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    cBCT swappedInverse c a b ≤ 4 := by
  classical
  rw [cBCT_eq_card_x h2]
  let yOf (x : F) := swappedInverse (b + c * swappedInverse x)
  let Sol := Finset.univ.filter fun x : F => IsSol c a b x (yOf x)
  let isSpec (x : F) : Prop :=
    x = 0 ∨ x = 1 ∨ x = a ∨ x = a + 1 ∨
    yOf x = 0 ∨ yOf x = 1 ∨ yOf x = a ∨ yOf x = a + 1
  have hsplit : Sol.card =
      (Sol.filter isSpec).card + (Sol.filter (fun x => ¬ isSpec x)).card :=
    (Finset.card_filter_add_card_filter_not isSpec).symm
  have hgen : (Sol.filter (fun x => ¬ isSpec x)).card ≤ 2 := by
    refine card_quad_roots_le_two
      (A := a * b ^ 2 * c)
      (B := (1 + a * b + c) * (1 + c + a * b * c))
      (D := a * c * (1 + c + a * b * c))
      (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 hb0)) hc0) _ (fun x hx => ?_)
    have hxm := Finset.mem_filter.1 hx
    have hs := (Finset.mem_filter.1 hxm.1).2
    have hns := hxm.2
    simp only [isSpec, not_or] at hns
    exact generic_quad_eq h2 hs hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1
      hns.2.2.2.2.1 hns.2.2.2.2.2.1 hns.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2
  have hspec : (Sol.filter isSpec).card ≤ 2 := by
    by_cases ha1 : a = 1
    · subst ha1
      have hsub : Sol.filter isSpec ⊆ Finset.univ.filter fun x : F =>
          IsSol c 1 b x (yOf x) ∧ (x = 0 ∨ x = 1 ∨ yOf x = 0 ∨ yOf x = 1) := by
        intro x hx
        have hxm := Finset.mem_filter.1 hx
        have hs := (Finset.mem_filter.1 hxm.1).2
        have hsp : x = 0 ∨ x = 1 ∨ yOf x = 0 ∨ yOf x = 1 := by
          rcases hxm.2 with h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inl h)
          · rw [h2] at h; exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inr h))
          · rw [h2] at h; exact Or.inr (Or.inr (Or.inl h))
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hsp⟩
      exact le_trans (Finset.card_le_card hsub) (a_eq_one_special_le_two h2 hc0 hc1 hb0)
    · by_contra hgt
      have h3 : 2 < (Sol.filter isSpec).card := by omega
      obtain ⟨x1, hx1, x2, hx2, h12⟩ :=
        Finset.one_lt_card.1 (by omega : 1 < (Sol.filter isSpec).card)
      have hrem : ((Sol.filter isSpec).erase x1 |>.erase x2).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hc := Finset.card_erase_of_mem hx1
        have hx2' : x2 ∈ (Sol.filter isSpec).erase x1 := Finset.mem_erase.2 ⟨h12.symm, hx2⟩
        have hc2 := Finset.card_erase_of_mem hx2'
        rw [he, Finset.card_empty] at hc2
        omega
      obtain ⟨x3, hx3⟩ := hrem
      have h32 : x3 ≠ x2 := (Finset.mem_erase.1 hx3).1
      have hx3' := Finset.mem_erase.1 (Finset.mem_erase.1 hx3).2
      have h31 : x3 ≠ x1 := hx3'.1
      have hx3m := hx3'.2
      have hy_inj : Function.Injective yOf := fun u v h => by
        have h1' := swappedInverse_inj h
        have h2' : c * swappedInverse u = c * swappedInverse v := by
          have := congrArg (fun t => b + t) h1'
          rw [← add_assoc, h2, zero_add, ← add_assoc, h2, zero_add] at this; exact this
        exact swappedInverse_inj (mul_left_cancel₀ hc0 h2')
      have hc127 := h127 c hc0
      obtain ⟨k1, hk1, hx1_0, hx1_1, hx1_2, hx1_3, hy1_0, hy1_1, hy1_2, hy1_3, hne1⟩ :=
        classify_special h2 hc0 hc1 ha0 ha1 hb0
          (Finset.mem_filter.1 (Finset.mem_filter.1 hx1).1).2 (Finset.mem_filter.1 hx1).2
      obtain ⟨k2, hk2, hx2_0, hx2_1, hx2_2, hx2_3, hy2_0, hy2_1, hy2_2, hy2_3, hne2⟩ :=
        classify_special h2 hc0 hc1 ha0 ha1 hb0
          (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).2 (Finset.mem_filter.1 hx2).2
      obtain ⟨k3, hk3, hx3_0, hx3_1, hx3_2, hx3_3, hy3_0, hy3_1, hy3_2, hy3_3, hne3⟩ :=
        classify_special h2 hc0 hc1 ha0 ha1 hb0
          (Finset.mem_filter.1 (Finset.mem_filter.1 hx3m).1).2 (Finset.mem_filter.1 hx3m).2
      have htag_ne : ∀ (u v : F) (ku kv : SKind), u ≠ v →
          (ku.xTag = some 0 → u = 0) → (ku.xTag = some 1 → u = 1) →
          (ku.xTag = some 2 → u = a) → (ku.xTag = some 3 → u = a + 1) →
          (kv.xTag = some 0 → v = 0) → (kv.xTag = some 1 → v = 1) →
          (kv.xTag = some 2 → v = a) → (kv.xTag = some 3 → v = a + 1) →
          ku.xTag ≠ none → ku.xTag ≠ kv.xTag := by
        intro u v ku kv huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3 hkn heq
        cases h : ku.xTag with
        | none => exact hkn h
        | some t =>
          have h' : kv.xTag = some t := heq.symm.trans h
          rcases t with ⟨tv, htv⟩
          match tv with
          | 0 => exact huv ((hu0 h).trans (hv0 h').symm)
          | 1 => exact huv ((hu1 h).trans (hv1 h').symm)
          | 2 => exact huv ((hu2 h).trans (hv2 h').symm)
          | 3 => exact huv ((hu3 h).trans (hv3 h').symm)
          | _ + 4 => omega
      have hytag_ne : ∀ (u v : F) (ku kv : SKind), u ≠ v →
          (ku.yTag = some 0 → yOf u = 0) → (ku.yTag = some 1 → yOf u = 1) →
          (ku.yTag = some 2 → yOf u = a) → (ku.yTag = some 3 → yOf u = a + 1) →
          (kv.yTag = some 0 → yOf v = 0) → (kv.yTag = some 1 → yOf v = 1) →
          (kv.yTag = some 2 → yOf v = a) → (kv.yTag = some 3 → yOf v = a + 1) →
          ku.yTag ≠ none → ku.yTag ≠ kv.yTag := by
        intro u v ku kv huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3 hkn heq
        have hyuv : yOf u ≠ yOf v := fun h => huv (hy_inj h)
        cases h : ku.yTag with
        | none => exact hkn h
        | some t =>
          have h' : kv.yTag = some t := heq.symm.trans h
          rcases t with ⟨tv, htv⟩
          match tv with
          | 0 => exact hyuv ((hu0 h).trans (hv0 h').symm)
          | 1 => exact hyuv ((hu1 h).trans (hv1 h').symm)
          | 2 => exact hyuv ((hu2 h).trans (hv2 h').symm)
          | 3 => exact hyuv ((hu3 h).trans (hv3 h').symm)
          | _ + 4 => omega
      by_cases hD1 : k1.xTag ≠ none ∧ k1.yTag ≠ none
      · exact no_pair_any_D h2 hc0 hc1 hc127 hk1 hk2
          (htag_ne x1 x2 k1 k2 h12 hx1_0 hx1_1 hx1_2 hx1_3 hx2_0 hx2_1 hx2_2 hx2_3 hD1.1)
          (hytag_ne x1 x2 k1 k2 h12 hy1_0 hy1_1 hy1_2 hy1_3 hy2_0 hy2_1 hy2_2 hy2_3 hD1.2) hD1
      · by_cases hD2 : k2.xTag ≠ none ∧ k2.yTag ≠ none
        · exact no_pair_any_D h2 hc0 hc1 hc127 hk2 hk1
            (htag_ne x2 x1 k2 k1 h12.symm hx2_0 hx2_1 hx2_2 hx2_3 hx1_0 hx1_1 hx1_2 hx1_3 hD2.1)
            (hytag_ne x2 x1 k2 k1 h12.symm hy2_0 hy2_1 hy2_2 hy2_3 hy1_0 hy1_1 hy1_2 hy1_3 hD2.2)
            hD2
        · by_cases hD3 : k3.xTag ≠ none ∧ k3.yTag ≠ none
          · exact no_pair_any_D h2 hc0 hc1 hc127 hk3 hk1
              (htag_ne x3 x1 k3 k1 h31 hx3_0 hx3_1 hx3_2 hx3_3 hx1_0 hx1_1 hx1_2 hx1_3 hD3.1)
              (hytag_ne x3 x1 k3 k1 h31 hy3_0 hy3_1 hy3_2 hy3_3 hy1_0 hy1_1 hy1_2 hy1_3 hD3.2) hD3
          · have hS1 : k1.xTag = none ∨ k1.yTag = none := by
              by_cases h : k1.xTag = none
              · exact Or.inl h
              · by_cases h' : k1.yTag = none
                · exact Or.inr h'
                · exact absurd ⟨h, h'⟩ hD1
            have hS2 : k2.xTag = none ∨ k2.yTag = none := by
              by_cases h : k2.xTag = none
              · exact Or.inl h
              · by_cases h' : k2.yTag = none
                · exact Or.inr h'
                · exact absurd ⟨h, h'⟩ hD2
            have hS3 : k3.xTag = none ∨ k3.yTag = none := by
              by_cases h : k3.xTag = none
              · exact Or.inl h
              · by_cases h' : k3.yTag = none
                · exact Or.inr h'
                · exact absurd ⟨h, h'⟩ hD3
            have hk12 : k1 ≠ k2 := fun heq => by
              rcases hne1 with hx | hy
              · exact htag_ne x1 x2 k1 k2 h12 hx1_0 hx1_1 hx1_2 hx1_3 hx2_0 hx2_1 hx2_2 hx2_3
                  hx (congrArg SKind.xTag heq)
              · exact hytag_ne x1 x2 k1 k2 h12 hy1_0 hy1_1 hy1_2 hy1_3 hy2_0 hy2_1 hy2_2 hy2_3
                  hy (congrArg SKind.yTag heq)
            have hk13 : k1 ≠ k3 := fun heq => by
              rcases hne1 with hx | hy
              · exact htag_ne x1 x3 k1 k3 h31.symm hx1_0 hx1_1 hx1_2 hx1_3 hx3_0 hx3_1 hx3_2 hx3_3
                  hx (congrArg SKind.xTag heq)
              · exact hytag_ne x1 x3 k1 k3 h31.symm hy1_0 hy1_1 hy1_2 hy1_3 hy3_0 hy3_1 hy3_2 hy3_3
                  hy (congrArg SKind.yTag heq)
            have hk23 : k2 ≠ k3 := fun heq => by
              rcases hne2 with hx | hy
              · exact htag_ne x2 x3 k2 k3 h32.symm hx2_0 hx2_1 hx2_2 hx2_3 hx3_0 hx3_1 hx3_2 hx3_3
                  hx (congrArg SKind.xTag heq)
              · exact hytag_ne x2 x3 k2 k3 h32.symm hy2_0 hy2_1 hy2_2 hy2_3 hy3_0 hy3_1 hy3_2 hy3_3
                  hy (congrArg SKind.yTag heq)
            by_cases hg12 : k1.grp = k2.grp
            · exact no_same_grp_S h2 hc0 hc1 ha0 ha1 hb0 hk1 hk2 hk12 hS1 hS2 hg12
            · by_cases hg13 : k1.grp = k3.grp
              · exact no_same_grp_S h2 hc0 hc1 ha0 ha1 hb0 hk1 hk3 hk13 hS1 hS3 hg13
              · by_cases hg23 : k2.grp = k3.grp
                · exact no_same_grp_S h2 hc0 hc1 ha0 ha1 hb0 hk2 hk3 hk23 hS2 hS3 hg23
                · let g1 := k1.grp.val
                  have hg1lt := k1.grp.isLt
                  let g2 := k2.grp.val
                  have hg2lt := k2.grp.isLt
                  let g3 := k3.grp.val
                  have hg3lt := k3.grp.isLt
                  have hne12 : g1 ≠ g2 := fun h => hg12 (Fin.ext h)
                  have hne13 : g1 ≠ g3 := fun h => hg13 (Fin.ext h)
                  have hne23 : g2 ≠ g3 := fun h => hg23 (Fin.ext h)
                  have hcases : (g1 = 0 ∧ g2 = 1 ∧ g3 = 2) ∨ (g1 = 0 ∧ g2 = 2 ∧ g3 = 1) ∨
                      (g1 = 1 ∧ g2 = 0 ∧ g3 = 2) ∨ (g1 = 1 ∧ g2 = 2 ∧ g3 = 0) ∨
                      (g1 = 2 ∧ g2 = 0 ∧ g3 = 1) ∨ (g1 = 2 ∧ g2 = 1 ∧ g3 = 0) := by omega
                  rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
                      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk1 hk2 hk3 hS1 hS2 hS3
                      (Fin.ext e1) (Fin.ext e2) (Fin.ext e3)
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk1 hk3 hk2 hS1 hS3 hS2
                      (Fin.ext e1) (Fin.ext e3) (Fin.ext e2)
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk2 hk1 hk3 hS2 hS1 hS3
                      (Fin.ext e2) (Fin.ext e1) (Fin.ext e3)
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk3 hk1 hk2 hS3 hS1 hS2
                      (Fin.ext e3) (Fin.ext e1) (Fin.ext e2)
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk2 hk3 hk1 hS2 hS3 hS1
                      (Fin.ext e2) (Fin.ext e3) (Fin.ext e1)
                  · exact no_triple_012_S h2 hc0 hc1 hb0 hc127 hk3 hk2 hk1 hS3 hS2 hS1
                      (Fin.ext e3) (Fin.ext e2) (Fin.ext e1)
  change Sol.card ≤ 4
  omega

private theorem disproof_goal :
    ¬ Boundless.Problems.Curated.SwappedInverseCBoomerangFive.Goal := by
  intro hgoal
  obtain ⟨c, hc0, hc1, _, a, b, ha0, hb0, h5⟩ := hgoal 7 GF128 (by decide) GF128.card_eq
  have hle := cBCT_le_four GF128.char2 GF128.pow127 hc0 hc1 ha0 hb0
  omega

end SwappedInverseDisproof

theorem BR.disproof :
    ¬ Boundless.Problems.Curated.SwappedInverseCBoomerangFive.Goal :=
  SwappedInverseDisproof.disproof_goal

theorem BR.solution :
    ¬ Boundless.Problems.Curated.SwappedInverseCBoomerangFive.Goal :=
  BR.disproof

