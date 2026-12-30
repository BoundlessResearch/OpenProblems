import Boundless.Problems.Curated.GoldGrabbingEvenBipartite
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BR.GG

def adjL : List Nat := [152, 296, 560, 1091, 2117, 4166, 8248, 1, 2, 4, 8, 16, 32, 64]
def adjM (i : Nat) : Nat := adjL.getD i 0
def wL : List Nat := [1, 3, 3, 1, 0, 6, 1, 0, 1, 2, 0, 0, 3, 0]
def wN (i : Nat) : Nat := wL.getD i 0

def nbrsAux (R : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: l, acc => nbrsAux R l (if R.testBit i then acc ||| adjM i else acc)
def nbrs (R : Nat) : Nat := nbrsAux R (List.range 14) 0
def step (T C : Nat) : Nat := C ||| (T &&& nbrs C)
def iter (T : Nat) : Nat → Nat → Nat
  | 0, C => C
  | k + 1, C => iter T k (step T C)
def clo (T r : Nat) : Nat := iter T 14 (2 ^ r)

/-- `T` (nonempty) is certified disconnected. -/
def notConn (T : Nat) : Bool :=
  (List.range 14).any fun r => T.testBit r && (step T (clo T r) == clo T r) &&
    (List.range 14).any fun t => T.testBit t && !(clo T r).testBit t

/-- Removing `u` from `T` is certified legal. -/
def legalB (T u : Nat) : Bool :=
  decide (u < 14) && T.testBit u &&
    ((T ^^^ 2 ^ u) == 0 || (List.range 14).any fun r =>
      (T ^^^ 2 ^ u).testBit r && clo (T ^^^ 2 ^ u) r == (T ^^^ 2 ^ u))

structure Ent where
  S : Nat
  f : Nat
  b : Nat
  rep : List (Nat × Nat × Nat)

def nextOk (tbl : List Ent) (e : Ent) (v u j : Nat) : Bool :=
  match tbl[j]? with
  | some e' => e'.S == (e.S ^^^ 2 ^ v) ^^^ 2 ^ u && e'.f + 2 == e.f && wN v + e'.b ≤ e.b
  | none => false

def repOk (tbl : List Ent) (e : Ent) (v : Nat) (x : Nat × Nat × Nat) : Bool :=
  x.1 == v && legalB (e.S ^^^ 2 ^ v) x.2.1 && nextOk tbl e v x.2.1 x.2.2

def vOk (tbl : List Ent) (e : Ent) (v : Nat) : Bool :=
  !e.S.testBit v || e.rep.any (repOk tbl e v) || notConn (e.S ^^^ 2 ^ v)

def checkEnt (tbl : List Ent) (e : Ent) : Bool :=
  (List.range 14).all (vOk tbl e)

def e0 : Ent := ⟨16383, 14, 10, [(7, 0, 1), (8, 1, 2), (9, 2, 4), (10, 11, 16), (11, 10, 16), (12, 5, 26), (13, 6, 79)]⟩

def c0 : List Ent := [
  e0,
  ⟨16254, 12, 10, [(8, 1, 3), (9, 2, 5), (10, 11, 17), (11, 10, 17), (12, 5, 27), (13, 10, 85)]⟩,
  ⟨16125, 12, 9, [(7, 0, 3), (9, 2, 6), (10, 3, 8), (11, 10, 18), (12, 5, 28), (13, 6, 80)]⟩,
  ⟨15996, 10, 9, [(9, 2, 7), (10, 3, 9), (11, 10, 19), (12, 5, 29), (13, 10, 87)]⟩,
  ⟨15867, 12, 8, [(7, 0, 5), (8, 1, 6), (10, 11, 20), (11, 4, 12), (12, 5, 30), (13, 6, 82)]⟩,
  ⟨15738, 10, 8, [(8, 1, 7), (10, 11, 21), (11, 4, 13), (12, 5, 31), (13, 10, 90)]⟩,
  ⟨15609, 10, 7, [(7, 0, 7), (10, 3, 10), (11, 4, 14), (12, 5, 32), (13, 10, 92)]⟩,
  ⟨15480, 8, 7, [(10, 3, 11), (11, 4, 15), (12, 5, 33), (13, 10, 95)]⟩,
  ⟨15093, 10, 8, [(7, 0, 9), (9, 2, 10), (11, 13, 106), (12, 5, 34), (13, 11, 106)]⟩,
  ⟨14964, 8, 8, [(9, 2, 11), (11, 13, 108), (12, 5, 36), (13, 6, 89)]⟩,
  ⟨14577, 8, 6, [(7, 0, 11), (11, 13, 114), (12, 5, 38), (13, 11, 114)]⟩,
  ⟨14448, 6, 6, [(11, 4, 25), (12, 5, 42), (13, 11, 118)]⟩,
  ⟨13803, 10, 8, [(7, 0, 13), (8, 1, 14), (10, 13, 110), (12, 5, 45), (13, 6, 99)]⟩,
  ⟨13674, 8, 8, [(8, 1, 15), (10, 13, 112), (12, 5, 46), (13, 6, 101)]⟩,
  ⟨13545, 8, 7, [(7, 0, 15), (10, 7, 24), (12, 5, 47), (13, 10, 115)]⟩,
  ⟨13416, 6, 7, [(10, 3, 25), (12, 5, 50), (13, 10, 119)]⟩,
  ⟨13311, 12, 10, [(3, 12, 51), (4, 12, 52), (7, 0, 17), (8, 1, 18), (9, 2, 20), (12, 5, 53), (13, 6, 104)]⟩,
  ⟨13182, 10, 10, [(3, 12, 54), (4, 12, 55), (8, 1, 19), (9, 2, 21), (12, 5, 56), (13, 6, 105)]⟩,
  ⟨13053, 10, 9, [(3, 13, 106), (4, 12, 57), (7, 0, 19), (9, 2, 22), (12, 5, 58), (13, 3, 106)]⟩,
  ⟨12924, 8, 9, [(3, 13, 108), (4, 12, 59), (9, 2, 23), (12, 5, 61), (13, 3, 108)]⟩,
  ⟨12795, 10, 8, [(3, 12, 63), (4, 13, 110), (7, 0, 21), (8, 1, 22), (12, 5, 64), (13, 4, 110)]⟩,
  ⟨12666, 8, 8, [(3, 12, 65), (4, 13, 112), (8, 1, 23), (12, 5, 67), (13, 4, 112)]⟩,
  ⟨12537, 8, 7, [(3, 13, 114), (4, 7, 24), (7, 0, 23), (12, 5, 69), (13, 3, 114)]⟩,
  ⟨12408, 6, 7, [(3, 4, 25), (4, 3, 25), (12, 5, 73), (13, 3, 118)]⟩,
  ⟨12393, 6, 7, [(0, 3, 25), (12, 5, 77), (13, 0, 119)]⟩,
  ⟨12384, 4, 6, [(12, 5, 78), (13, 6, 124)]⟩,
  ⟨12255, 12, 7, [(7, 0, 27), (8, 1, 28), (9, 2, 30), (10, 11, 53), (11, 10, 53), (13, 6, 125)]⟩,
  ⟨12126, 10, 7, [(8, 1, 29), (9, 2, 31), (10, 8, 35), (11, 8, 43), (13, 8, 127)]⟩,
  ⟨11997, 10, 5, [(7, 0, 29), (9, 2, 32), (10, 3, 34), (11, 7, 44), (13, 6, 126)]⟩,
  ⟨11868, 8, 4, [(9, 2, 33), (10, 3, 36), (11, 9, 48), (13, 9, 132)]⟩]

def c1 : List Ent := [
  ⟨11739, 10, 5, [(7, 0, 31), (8, 1, 32), (10, 7, 37), (11, 4, 45), (13, 6, 130)]⟩,
  ⟨11610, 8, 4, [(8, 1, 33), (10, 8, 40), (11, 4, 46), (13, 8, 133)]⟩,
  ⟨11481, 8, 2, [(7, 0, 33), (10, 3, 38), (11, 4, 47), (13, 6, 131)]⟩,
  ⟨11352, 6, 1, [(10, 3, 42), (11, 4, 50), (13, 10, 155)]⟩,
  ⟨10965, 8, 5, [(7, 0, 36), (9, 2, 38), (11, 7, 62), (13, 6, 141)]⟩,
  ⟨10846, 8, 7, [(1, 3, 36), (9, 1, 39), (11, 1, 61), (13, 1, 142)]⟩,
  ⟨10836, 6, 4, [(9, 2, 42), (11, 9, 74), (13, 6, 145)]⟩,
  ⟨10587, 8, 5, [(0, 8, 40), (8, 1, 41), (11, 0, 67), (13, 0, 147)]⟩,
  ⟨10449, 6, 2, [(7, 0, 42), (11, 7, 75), (13, 6, 153)]⟩,
  ⟨10332, 6, 4, [(2, 3, 42), (3, 2, 42), (11, 2, 73), (13, 2, 155)]⟩,
  ⟨10330, 6, 4, [(1, 3, 42), (11, 1, 73), (13, 1, 155)]⟩,
  ⟨10329, 6, 2, [(0, 3, 42), (3, 0, 42), (11, 0, 73), (13, 0, 155)]⟩,
  ⟨10320, 4, 1, [(11, 4, 78), (13, 6, 161)]⟩,
  ⟨9822, 8, 7, [(1, 9, 48), (9, 1, 48), (10, 1, 61), (13, 1, 165)]⟩,
  ⟨9821, 8, 5, [(0, 9, 48), (9, 2, 49), (10, 0, 61), (13, 0, 165)]⟩,
  ⟨9675, 8, 5, [(7, 0, 46), (8, 1, 47), (10, 7, 68), (13, 6, 167)]⟩,
  ⟨9546, 6, 4, [(8, 1, 50), (10, 8, 76), (13, 6, 170)]⟩,
  ⟨9417, 6, 2, [(7, 0, 50), (10, 7, 77), (13, 6, 173)]⟩,
  ⟨9308, 6, 4, [(2, 4, 50), (10, 2, 73), (13, 2, 174)]⟩,
  ⟨9305, 6, 2, [(0, 4, 50), (4, 0, 50), (10, 0, 73), (13, 0, 174)]⟩,
  ⟨9288, 4, 1, [(10, 3, 78), (13, 6, 180)]⟩,
  ⟨9207, 10, 9, [(7, 0, 54), (8, 13, 186), (9, 2, 63), (13, 8, 186)]⟩,
  ⟨9199, 10, 10, [(7, 9, 66), (8, 1, 57), (9, 13, 197), (13, 9, 197)]⟩,
  ⟨9183, 10, 7, [(7, 0, 56), (8, 1, 58), (9, 2, 64), (13, 6, 183)]⟩,
  ⟨9078, 8, 9, [(4, 8, 60), (8, 13, 189), (9, 2, 65), (13, 6, 184)]⟩,
  ⟨9070, 8, 10, [(3, 8, 60), (8, 1, 59), (9, 13, 200), (13, 9, 200)]⟩,
  ⟨9054, 8, 7, [(8, 1, 61), (9, 2, 67), (13, 8, 191)]⟩,
  ⟨8941, 8, 9, [(7, 9, 70), (9, 7, 70), (13, 9, 210)]⟩,
  ⟨8925, 8, 6, [(3, 7, 62), (7, 0, 61), (9, 2, 69), (13, 3, 187)]⟩,
  ⟨8812, 6, 8, [(3, 9, 71), (9, 3, 71), (13, 9, 220)]⟩]

def c2 : List Ent := [
  ⟨8806, 6, 9, [(1, 9, 71), (9, 1, 71), (13, 1, 190)]⟩,
  ⟨8796, 6, 5, [(3, 9, 74), (9, 2, 73), (13, 3, 192)]⟩,
  ⟨8789, 6, 5, [(0, 9, 74), (9, 2, 75), (13, 0, 192)]⟩,
  ⟨8691, 8, 7, [(7, 0, 65), (8, 13, 209), (13, 8, 209)]⟩,
  ⟨8667, 8, 5, [(4, 7, 68), (7, 0, 67), (8, 1, 69), (13, 6, 199)]⟩,
  ⟨8562, 6, 7, [(4, 8, 72), (8, 4, 72), (13, 8, 219)]⟩,
  ⟨8559, 8, 9, [(0, 13, 200), (2, 5, 68), (8, 1, 70), (13, 0, 200)]⟩,
  ⟨8538, 6, 4, [(4, 8, 76), (8, 1, 73), (13, 4, 202)]⟩,
  ⟨8523, 6, 5, [(0, 8, 76), (8, 1, 77), (13, 0, 202)]⟩,
  ⟨8409, 6, 3, [(3, 7, 75), (4, 7, 77), (7, 0, 73), (13, 3, 211)]⟩,
  ⟨8301, 6, 7, [(0, 3, 71), (2, 5, 77), (13, 0, 220)]⟩,
  ⟨8292, 4, 6, [(2, 5, 78), (13, 2, 221)]⟩,
  ⟨8290, 4, 6, [(1, 5, 78), (13, 1, 221)]⟩,
  ⟨8280, 4, 2, [(3, 4, 78), (4, 3, 78), (13, 3, 223)]⟩,
  ⟨8276, 4, 4, [(2, 4, 78), (13, 2, 223)]⟩,
  ⟨8273, 4, 2, [(0, 4, 78), (13, 0, 223)]⟩,
  ⟨8266, 4, 4, [(1, 3, 78), (13, 1, 224)]⟩,
  ⟨8265, 4, 2, [(0, 3, 78), (13, 0, 224)]⟩,
  ⟨8256, 2, 1, [(6, 13, 234), (13, 6, 234)]⟩,
  ⟨8127, 12, 10, [(7, 8, 81), (8, 1, 80), (9, 2, 82), (10, 7, 86), (11, 7, 97), (12, 5, 125)]⟩,
  ⟨7869, 10, 9, [(7, 9, 83), (9, 7, 83), (10, 9, 93), (11, 9, 102), (12, 5, 126)]⟩,
  ⟨7743, 10, 10, [(0, 12, 128), (1, 9, 83), (9, 1, 83), (10, 1, 88), (11, 1, 98), (12, 5, 129)]⟩,
  ⟨7611, 10, 8, [(7, 8, 84), (8, 7, 84), (10, 8, 94), (11, 8, 103), (12, 5, 130)]⟩,
  ⟨7229, 8, 7, [(10, 3, 96), (11, 10, 120), (12, 5, 134)]⟩,
  ⟨7227, 8, 7, [(10, 11, 121), (11, 10, 121), (12, 5, 135)]⟩,
  ⟨7038, 10, 10, [(3, 12, 136), (6, 12, 138), (8, 1, 87), (9, 2, 90), (11, 6, 105), (12, 5, 137)]⟩,
  ⟨6975, 10, 10, [(0, 12, 138), (3, 12, 139), (8, 1, 88), (9, 2, 91), (11, 0, 105), (12, 5, 140)]⟩,
  ⟨6780, 8, 9, [(3, 6, 89), (9, 2, 95), (11, 3, 108), (12, 5, 142)]⟩,
  ⟨6717, 8, 9, [(3, 9, 96), (9, 3, 96), (11, 9, 120), (12, 5, 144)]⟩,
  ⟨6708, 6, 8, [(9, 11, 122), (11, 9, 122), (12, 5, 145)]⟩]

def c3 : List Ent := [
  ⟨6522, 8, 8, [(3, 12, 146), (8, 1, 95), (11, 4, 112), (12, 5, 147)]⟩,
  ⟨6459, 8, 8, [(8, 11, 121), (11, 8, 121), (12, 5, 149)]⟩,
  ⟨6393, 8, 7, [(3, 11, 114), (7, 0, 95), (11, 3, 114), (12, 5, 150)]⟩,
  ⟨6333, 8, 8, [(3, 7, 96), (7, 3, 96), (11, 3, 116), (12, 5, 151)]⟩,
  ⟨6331, 8, 7, [(7, 11, 121), (11, 4, 117), (12, 5, 152)]⟩,
  ⟨6264, 6, 7, [(3, 11, 118), (11, 3, 118), (12, 5, 155)]⟩,
  ⟨6197, 6, 7, [(0, 11, 122), (11, 0, 122), (12, 5, 160)]⟩,
  ⟨5951, 10, 10, [(0, 12, 162), (4, 12, 163), (8, 1, 98), (9, 2, 100), (10, 0, 105), (12, 5, 164)]⟩,
  ⟨5693, 8, 9, [(9, 10, 120), (10, 9, 120), (12, 5, 166)]⟩,
  ⟨5547, 8, 8, [(7, 0, 101), (8, 10, 117), (10, 8, 117), (12, 5, 167)]⟩,
  ⟨5435, 8, 8, [(4, 0, 101), (8, 10, 121), (10, 8, 121), (12, 5, 169)]⟩,
  ⟨5418, 6, 8, [(8, 10, 123), (10, 3, 113), (12, 5, 170)]⟩,
  ⟨5309, 8, 7, [(7, 10, 120), (10, 3, 116), (12, 5, 171)]⟩,
  ⟨5307, 8, 7, [(4, 10, 117), (7, 10, 121), (10, 4, 117), (12, 5, 172)]⟩,
  ⟨5055, 10, 10, [(3, 12, 181), (4, 12, 182), (7, 0, 105), (8, 1, 107), (9, 2, 111), (12, 5, 183)]⟩,
  ⟨4926, 8, 10, [(3, 12, 184), (4, 12, 185), (8, 12, 193), (9, 12, 203), (12, 9, 203)]⟩,
  ⟨4853, 8, 8, [(6, 9, 116), (7, 0, 108), (9, 2, 114), (12, 5, 187)]⟩,
  ⟨4797, 8, 9, [(3, 9, 116), (7, 9, 120), (9, 3, 116), (12, 5, 188)]⟩,
  ⟨4724, 6, 8, [(4, 6, 109), (6, 9, 122), (9, 2, 118), (12, 5, 192)]⟩,
  ⟨4644, 4, 8, [(9, 2, 124), (12, 5, 196)]⟩,
  ⟨4587, 8, 8, [(6, 8, 117), (7, 0, 112), (8, 1, 115), (12, 5, 198)]⟩,
  ⟨4539, 8, 8, [(4, 8, 117), (7, 8, 121), (8, 4, 117), (12, 5, 199)]⟩,
  ⟨4458, 6, 8, [(3, 6, 113), (6, 3, 113), (8, 1, 119), (12, 5, 202)]⟩,
  ⟨4386, 4, 7, [(8, 1, 124), (12, 5, 208)]⟩,
  ⟨4337, 6, 6, [(7, 0, 118), (12, 5, 211)]⟩,
  ⟨4329, 6, 7, [(7, 0, 119), (12, 5, 212)]⟩,
  ⟨4277, 6, 7, [(7, 0, 122), (12, 5, 216)]⟩,
  ⟨4267, 6, 7, [(7, 0, 123), (12, 5, 217)]⟩,
  ⟨4208, 4, 6, [(4, 6, 124), (12, 5, 223)]⟩,
  ⟨4200, 4, 7, [(3, 6, 124), (12, 5, 224)]⟩]

def c4 : List Ent := [
  ⟨4157, 6, 7, [(3, 0, 122), (12, 5, 228)]⟩,
  ⟨4155, 6, 7, [(4, 0, 123), (12, 5, 229)]⟩,
  ⟨4148, 4, 6, [(4, 2, 124), (12, 5, 230)]⟩,
  ⟨4138, 4, 7, [(3, 1, 124), (12, 5, 232)]⟩,
  ⟨4128, 2, 6, [(5, 12, 234), (12, 5, 234)]⟩,
  ⟨3999, 10, 7, [(7, 8, 129), (8, 1, 126), (9, 2, 130), (10, 7, 140), (11, 7, 164)]⟩,
  ⟨3741, 8, 4, [(7, 9, 134), (9, 2, 131), (10, 3, 141), (11, 7, 166)]⟩,
  ⟨3678, 8, 7, [(1, 9, 132), (9, 1, 132), (10, 1, 142), (11, 1, 165)]⟩,
  ⟨3646, 8, 9, [(9, 10, 156), (10, 9, 156), (11, 9, 175)]⟩,
  ⟨3615, 8, 7, [(1, 9, 134), (9, 1, 134), (10, 1, 144), (11, 1, 166)]⟩,
  ⟨3483, 8, 4, [(7, 8, 135), (8, 1, 131), (10, 7, 149), (11, 4, 167)]⟩,
  ⟨3225, 6, 1, [(7, 10, 159), (10, 3, 153), (11, 4, 173)]⟩,
  ⟨3164, 6, 4, [(2, 10, 155), (10, 2, 155), (11, 2, 174)]⟩,
  ⟨3162, 6, 4, [(1, 10, 155), (10, 1, 155), (11, 1, 174)]⟩,
  ⟨3101, 6, 4, [(2, 10, 159), (10, 2, 159), (11, 2, 178)]⟩,
  ⟨3099, 6, 4, [(1, 10, 159), (10, 1, 159), (11, 1, 178)]⟩,
  ⟨2934, 8, 9, [(6, 9, 148), (8, 6, 143), (9, 2, 146), (11, 6, 184)]⟩,
  ⟨2910, 8, 7, [(8, 1, 142), (9, 2, 147), (11, 8, 191)]⟩,
  ⟨2878, 8, 9, [(3, 9, 148), (8, 9, 156), (9, 3, 148), (11, 9, 203)]⟩,
  ⟨2871, 8, 9, [(0, 9, 148), (8, 9, 157), (9, 0, 148), (11, 9, 204)]⟩,
  ⟨2847, 8, 7, [(8, 1, 144), (9, 2, 149), (11, 8, 194)]⟩,
  ⟨2709, 6, 4, [(7, 0, 145), (9, 2, 153), (11, 7, 195)]⟩,
  ⟨2652, 6, 4, [(3, 6, 145), (9, 2, 155), (11, 3, 192)]⟩,
  ⟨2614, 6, 8, [(1, 5, 145), (9, 1, 158), (11, 9, 225)]⟩,
  ⟨2589, 6, 4, [(3, 0, 145), (9, 2, 159), (11, 3, 195)]⟩,
  ⟨2580, 4, 3, [(9, 2, 161), (11, 4, 196)]⟩,
  ⟨2418, 6, 7, [(8, 1, 154), (11, 8, 219)]⟩,
  ⟨2394, 6, 4, [(8, 1, 155), (11, 4, 202)]⟩,
  ⟨2358, 6, 7, [(8, 1, 158), (11, 8, 225)]⟩,
  ⟨2331, 6, 4, [(8, 1, 159), (11, 4, 207)]⟩]

def c5 : List Ent := [
  ⟨2265, 6, 2, [(3, 6, 153), (6, 3, 153), (7, 0, 155), (11, 3, 211)]⟩,
  ⟨2205, 6, 4, [(2, 3, 153), (3, 2, 153), (7, 2, 159), (11, 2, 215)]⟩,
  ⟨2203, 6, 4, [(1, 3, 153), (7, 1, 159), (11, 1, 215)]⟩,
  ⟨2193, 4, 1, [(7, 0, 161), (11, 4, 218)]⟩,
  ⟨2160, 4, 6, [(5, 6, 161), (11, 5, 223)]⟩,
  ⟨2136, 4, 1, [(3, 6, 161), (11, 3, 223)]⟩,
  ⟨2110, 6, 7, [(3, 1, 158), (11, 3, 225)]⟩,
  ⟨2103, 6, 7, [(0, 1, 158), (1, 5, 160), (11, 0, 225)]⟩,
  ⟨2100, 4, 6, [(5, 2, 161), (11, 5, 230)]⟩,
  ⟨2073, 4, 1, [(3, 0, 161), (11, 3, 231)]⟩,
  ⟨2069, 4, 3, [(0, 2, 161), (2, 0, 161), (11, 2, 231)]⟩,
  ⟨2064, 2, 0, [(4, 11, 234), (11, 4, 234)]⟩,
  ⟨1854, 8, 9, [(4, 9, 168), (8, 9, 175), (9, 8, 175), (10, 9, 203)]⟩,
  ⟨1839, 8, 10, [(0, 9, 168), (8, 9, 176), (9, 0, 168), (10, 9, 205)]⟩,
  ⟨1823, 8, 7, [(8, 1, 166), (9, 2, 169), (10, 8, 194)]⟩,
  ⟨1628, 6, 4, [(9, 2, 174), (10, 3, 192)]⟩,
  ⟨1565, 6, 4, [(9, 2, 178), (10, 3, 195)]⟩,
  ⟨1419, 6, 4, [(7, 0, 170), (8, 1, 173), (10, 7, 207)]⟩,
  ⟨1326, 6, 8, [(2, 5, 170), (8, 2, 177), (10, 3, 206)]⟩,
  ⟨1307, 6, 4, [(4, 0, 170), (8, 1, 178), (10, 4, 207)]⟩,
  ⟨1290, 4, 3, [(8, 1, 180), (10, 3, 208)]⟩,
  ⟨1181, 6, 4, [(2, 4, 173), (7, 2, 178), (10, 2, 215)]⟩,
  ⟨1179, 6, 4, [(1, 4, 173), (4, 1, 173), (7, 1, 178), (10, 1, 215)]⟩,
  ⟨1161, 4, 1, [(7, 0, 180), (10, 3, 218)]⟩,
  ⟨1112, 4, 1, [(4, 6, 180), (10, 3, 223)]⟩,
  ⟨1086, 6, 7, [(4, 2, 177), (10, 3, 225)]⟩,
  ⟨1071, 6, 8, [(0, 2, 177), (2, 5, 179), (10, 0, 226)]⟩,
  ⟨1066, 4, 7, [(5, 1, 180), (10, 5, 232)]⟩,
  ⟨1049, 4, 1, [(4, 0, 180), (10, 3, 231)]⟩,
  ⟨1035, 4, 4, [(0, 1, 180), (1, 0, 180), (10, 1, 233)]⟩]

def c6 : List Ent := [
  ⟨1032, 2, 1, [(3, 10, 234), (10, 3, 234)]⟩,
  ⟨951, 8, 9, [(7, 9, 204), (8, 9, 213), (9, 7, 204)]⟩,
  ⟨943, 8, 9, [(7, 9, 205), (8, 9, 214), (9, 8, 214)]⟩,
  ⟨927, 8, 7, [(7, 8, 194), (8, 1, 188), (9, 2, 199)]⟩,
  ⟨822, 6, 8, [(4, 9, 206), (8, 9, 225), (9, 8, 225)]⟩,
  ⟨814, 6, 9, [(3, 9, 206), (8, 9, 226), (9, 3, 206)]⟩,
  ⟨759, 8, 8, [(1, 5, 187), (6, 9, 213), (7, 0, 189), (9, 2, 209)]⟩,
  ⟨725, 6, 5, [(6, 7, 195), (7, 0, 192), (9, 2, 211)]⟩,
  ⟨669, 6, 5, [(3, 7, 195), (7, 3, 195), (9, 2, 215)]⟩,
  ⟨630, 6, 8, [(1, 5, 192), (4, 1, 190), (6, 9, 225), (9, 2, 219)]⟩,
  ⟨612, 4, 8, [(6, 5, 196), (9, 2, 221)]⟩,
  ⟨606, 6, 7, [(1, 3, 192), (9, 1, 222)]⟩,
  ⟨596, 4, 4, [(6, 4, 196), (9, 2, 223)]⟩,
  ⟨574, 6, 8, [(3, 9, 225), (4, 9, 226), (9, 3, 225)]⟩,
  ⟨543, 6, 7, [(1, 3, 195), (9, 1, 228)]⟩,
  ⟨533, 4, 4, [(0, 4, 196), (9, 2, 231)]⟩,
  ⟨516, 2, 3, [(2, 9, 234), (9, 2, 234)]⟩,
  ⟨495, 8, 8, [(2, 5, 198), (6, 8, 214), (7, 0, 200), (8, 1, 210)]⟩,
  ⟨459, 6, 5, [(6, 7, 207), (7, 0, 202), (8, 1, 212)]⟩,
  ⟨411, 6, 4, [(4, 7, 207), (7, 4, 207), (8, 1, 215)]⟩,
  ⟨366, 6, 8, [(2, 5, 202), (3, 2, 201), (6, 3, 206), (8, 1, 220)]⟩,
  ⟨354, 4, 7, [(6, 5, 208), (8, 1, 221)]⟩,
  ⟨330, 4, 4, [(6, 3, 208), (8, 1, 224)]⟩,
  ⟨318, 6, 7, [(3, 8, 225), (4, 3, 206), (8, 3, 225)]⟩,
  ⟨311, 6, 7, [(0, 8, 225), (8, 0, 225)]⟩,
  ⟨303, 6, 8, [(0, 3, 206), (2, 5, 207), (8, 0, 226)]⟩,
  ⟨294, 4, 7, [(2, 5, 208), (8, 1, 227)]⟩,
  ⟨267, 4, 4, [(0, 3, 208), (8, 1, 233)]⟩,
  ⟨258, 2, 3, [(1, 8, 234), (8, 1, 234)]⟩,
  ⟨243, 6, 6, [(1, 5, 211), (7, 0, 219)]⟩]

def c7 : List Ent := [
  ⟨237, 6, 7, [(2, 5, 212), (7, 0, 220)]⟩,
  ⟨209, 4, 2, [(6, 4, 218), (7, 0, 223)]⟩,
  ⟨201, 4, 2, [(6, 3, 218), (7, 0, 224)]⟩,
  ⟨183, 6, 7, [(1, 5, 216), (7, 0, 225)]⟩,
  ⟨175, 6, 7, [(2, 5, 217), (7, 0, 226)]⟩,
  ⟨153, 4, 2, [(3, 4, 218), (4, 3, 218), (7, 3, 231)]⟩,
  ⟨149, 4, 4, [(2, 4, 218), (7, 2, 231)]⟩,
  ⟨139, 4, 4, [(1, 3, 218), (7, 1, 233)]⟩,
  ⟨129, 2, 1, [(0, 7, 234), (7, 0, 234)]⟩,
  ⟨114, 4, 6, [(1, 5, 223), (4, 1, 221)]⟩,
  ⟨108, 4, 7, [(2, 5, 224), (3, 2, 221)]⟩,
  ⟨96, 2, 6, [(5, 6, 234), (6, 5, 234)]⟩,
  ⟨92, 4, 4, [(2, 3, 223), (3, 2, 223)]⟩,
  ⟨80, 2, 1, [(4, 6, 234), (6, 4, 234)]⟩,
  ⟨72, 2, 1, [(3, 6, 234), (6, 3, 234)]⟩,
  ⟨54, 4, 6, [(1, 5, 230), (4, 1, 227)]⟩,
  ⟨46, 4, 7, [(2, 5, 232), (3, 1, 227)]⟩,
  ⟨36, 2, 6, [(2, 5, 234), (5, 2, 234)]⟩,
  ⟨29, 4, 4, [(2, 3, 231), (3, 2, 231)]⟩,
  ⟨27, 4, 4, [(1, 3, 231), (4, 1, 233)]⟩,
  ⟨20, 2, 3, [(2, 4, 234), (4, 2, 234)]⟩,
  ⟨17, 2, 1, [(0, 4, 234), (4, 0, 234)]⟩,
  ⟨10, 2, 3, [(1, 3, 234), (3, 1, 234)]⟩,
  ⟨9, 2, 1, [(0, 3, 234), (3, 0, 234)]⟩,
  ⟨0, 0, 0, []⟩]

def tbl : List Ent := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7


theorem ok0 : c0.all (checkEnt tbl) = true := by decide +kernel

theorem ok1 : c1.all (checkEnt tbl) = true := by decide +kernel

theorem ok2 : c2.all (checkEnt tbl) = true := by decide +kernel

theorem ok3 : c3.all (checkEnt tbl) = true := by decide +kernel

theorem ok4 : c4.all (checkEnt tbl) = true := by decide +kernel

theorem ok5 : c5.all (checkEnt tbl) = true := by decide +kernel

theorem ok6 : c6.all (checkEnt tbl) = true := by decide +kernel

theorem ok7 : c7.all (checkEnt tbl) = true := by decide +kernel

theorem tbl_ok : tbl.all (checkEnt tbl) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7).all (checkEnt tbl) = true
  simp only [List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, Bool.and_true]

theorem e0_mem : e0 ∈ tbl := by
  have h : e0 ∈ c0 := by unfold c0; exact List.mem_cons_self
  unfold tbl
  simp [List.mem_append, h]

open Boundless.Problems.Curated.GoldGrabbingEvenBipartite
open Boundless.Problems.Reserve.MachineModel
open Relation

def g : Graph 14 := fun i j => (adjM i).testBit j
noncomputable def w : Fin 14 → ℝ := fun i => (wN i : ℝ)
def toSet (m : Nat) : Finset (Fin 14) := Finset.univ.filter (fun i => m.testBit i = true)

theorem mem_toSet {m : Nat} {i : Fin 14} : i ∈ toSet m ↔ m.testBit i = true := by
  simp [toSet]

theorem toSet_xor {S : Nat} {v : Fin 14} (h : S.testBit v = true) :
    toSet (S ^^^ 2 ^ (v : Nat)) = (toSet S).erase v := by
  ext i
  simp only [mem_toSet, Finset.mem_erase, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i = v
  · subst hi; simp [h]
  · have : ¬ ((v : Nat) = i) := fun h' => hi (Fin.ext h'.symm)
    simp [this, hi]

theorem nbrsAux_testBit (R z : Nat) : ∀ (l : List Nat) (acc : Nat),
    (nbrsAux R l acc).testBit z = true ↔
      acc.testBit z = true ∨ ∃ i ∈ l, R.testBit i = true ∧ (adjM i).testBit z = true
  | [], acc => by simp [nbrsAux]
  | i :: l, acc => by
    rw [nbrsAux, nbrsAux_testBit R z l]
    cases hi : R.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨j, hj, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
      · rintro (h | ⟨j, hj, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hj with rfl | hj
          · rw [hi] at h1; exact absurd h1 Bool.false_ne_true
          · exact Or.inr ⟨j, hj, h1, h2⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨j, hj, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, List.mem_cons_self, hi, h⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, h1, h2⟩
      · rintro (h | ⟨j, hj, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hj with rfl | hj
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨j, hj, h1, h2⟩

theorem nbrs_testBit {R z : Nat} :
    (nbrs R).testBit z = true ↔ ∃ i, i < 14 ∧ R.testBit i = true ∧ (adjM i).testBit z = true := by
  rw [nbrs, nbrsAux_testBit]
  simp [List.mem_range]

theorem step_testBit {T C z : Nat} :
    (step T C).testBit z = (C.testBit z || (T.testBit z && (nbrs C).testBit z)) := by
  simp [step]

theorem iter_mono (T : Nat) : ∀ k C y, C.testBit y = true → (iter T k C).testBit y = true
  | 0, _, _, h => h
  | k + 1, C, y, h => iter_mono T k _ y (by rw [step_testBit, h]; rfl)

theorem g_symm : ∀ u v : Fin 14, g u v = g v u := by decide +kernel

theorem rtg_symm {S : Finset (Fin 14)} {a b : Fin 14}
    (h : ReflTransGen (StepIn g S) a b) : ReflTransGen (StepIn g S) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c _ hst ih =>
    exact ReflTransGen.head ⟨hst.2.1, hst.1, by rw [g_symm]; exact hst.2.2⟩ ih

def Inv (T : Nat) (r : Fin 14) (C : Nat) : Prop :=
  ∀ y : Fin 14, C.testBit y = true →
    T.testBit y = true ∧ ReflTransGen (StepIn g (toSet T)) r y

theorem inv_step (T : Nat) (r : Fin 14) (C : Nat) (hC : Inv T r C) : Inv T r (step T C) := by
  intro y hy
  rw [step_testBit] at hy
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hy
  rcases hy with hy | ⟨hT, hn⟩
  · exact hC y hy
  · obtain ⟨i, hi, hCi, hadj⟩ := nbrs_testBit.1 hn
    obtain ⟨hTi, hri⟩ := hC ⟨i, hi⟩ hCi
    exact ⟨hT, hri.tail ⟨mem_toSet.2 hTi, mem_toSet.2 hT, hadj⟩⟩

theorem inv_iter (T : Nat) (r : Fin 14) : ∀ k C, Inv T r C → Inv T r (iter T k C)
  | 0, _, h => h
  | k + 1, C, h => inv_iter T r k _ (inv_step T r C h)

theorem conn_of (T : Nat) (r : Fin 14) (hr : T.testBit r = true) (hc : clo T r = T) :
    ConnectedOn g (toSet T) := by
  have hinv : Inv T r (clo T r) := by
    apply inv_iter
    intro y hy
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hy
    have : r = y := Fin.ext hy
    subst this
    exact ⟨hr, ReflTransGen.refl⟩
  intro a ha b hb
  have ra := (hinv a (by rw [hc]; exact mem_toSet.1 ha)).2
  have rb := (hinv b (by rw [hc]; exact mem_toSet.1 hb)).2
  exact (rtg_symm ra).trans rb

theorem not_conn (T : Nat) (r t : Fin 14) (hr : T.testBit r = true) (htT : T.testBit t = true)
    (hcl : step T (clo T r) = clo T r) (ht : (clo T r).testBit t = false) :
    ¬ ConnectedOn g (toSet T) := by
  intro hc
  have key : ∀ y, ReflTransGen (StepIn g (toSet T)) r y → (clo T r).testBit y = true := by
    intro y hy
    induction hy with
    | refl => exact iter_mono T 14 _ _ (by simp)
    | @tail b c _ hst ih =>
      have hn : (nbrs (clo T r)).testBit c = true := nbrs_testBit.2 ⟨b, b.isLt, ih, hst.2.2⟩
      have hTc : T.testBit c = true := mem_toSet.1 hst.2.1
      rw [← hcl, step_testBit, hTc, hn]
      simp
  have := key t (hc r (mem_toSet.2 hr) t (mem_toSet.2 htT))
  rw [ht] at this
  exact Bool.false_ne_true this

theorem foldl_max_le (B : ℝ) : ∀ (l : List ℝ) (a : ℝ), a ≤ B → (∀ x ∈ l, x ≤ B) →
    l.foldl max a ≤ B
  | [], _, ha, _ => ha
  | x :: l, a, ha, h =>
    foldl_max_le B l (max a x) (max_le ha (h x List.mem_cons_self))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem listMax_le' {l : List ℝ} {B : ℝ} (h0 : 0 ≤ B) (h : ∀ x ∈ l, x ≤ B) : listMax l ≤ B := by
  cases l with
  | nil => simp only [listMax]; exact h0
  | cons x xs =>
    simp only [listMax]
    exact foldl_max_le B xs x (h x List.mem_cons_self) (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem foldl_min_le_init : ∀ (l : List ℝ) (a : ℝ), l.foldl min a ≤ a
  | [], _ => le_rfl
  | x :: l, a => (foldl_min_le_init l (min a x)).trans (min_le_left _ _)

theorem foldl_min_le_mem : ∀ (l : List ℝ) (a y : ℝ), y ∈ l → l.foldl min a ≤ y
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: l, a, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (foldl_min_le_init l _).trans (min_le_right _ _)
    · exact foldl_min_le_mem l _ y h

theorem listMin_le' {l : List ℝ} {y : ℝ} (h : y ∈ l) : listMin l ≤ y := by
  cases l with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs =>
    simp only [listMin]
    rcases List.mem_cons.1 h with rfl | h
    · exact foldl_min_le_init xs _
    · exact foldl_min_le_mem xs _ _ h

open Classical in
theorem value_alice (f : Nat) (S : Finset (Fin 14)) :
    value g w (f + 1) S true =
      listMax ((((List.finRange 14).filter fun v => decide (Legal g S v))).map
        fun v => w v + value g w f (S.erase v) false) := by
  rw [value]; rfl

open Classical in
theorem value_bob (f : Nat) (S : Finset (Fin 14)) :
    value g w (f + 1) S false =
      listMin ((((List.finRange 14).filter fun v => decide (Legal g S v))).map
        fun v => value g w f (S.erase v) true) := by
  rw [value]; rfl

open Classical in
theorem mem_moves {S : Finset (Fin 14)} {v : Fin 14} :
    v ∈ (List.finRange 14).filter (fun v => decide (Legal g S v)) ↔ Legal g S v := by
  simp [List.mem_filter, List.mem_finRange]

theorem legal_of_legalB {T u : Nat} (h : legalB T u = true) :
    ∃ hu : u < 14, Legal g (toSet T) ⟨u, hu⟩ := by
  simp only [legalB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨hu, hTu⟩, h0 | ⟨r, hr, hrT, hclo⟩⟩ := h
  · refine ⟨hu, mem_toSet.2 hTu, Or.inl ?_⟩
    rw [← toSet_xor (v := ⟨u, hu⟩) hTu]
    simp only [h0]
    ext i; simp [mem_toSet]
  · refine ⟨hu, mem_toSet.2 hTu, Or.inr ?_⟩
    rw [← toSet_xor (v := ⟨u, hu⟩) hTu]
    exact conn_of _ ⟨r, hr⟩ hrT hclo

theorem sound (hc : tbl.all (checkEnt tbl) = true) :
    ∀ f, ∀ e ∈ tbl, e.f = f → value g w f (toSet e.S) true ≤ (e.b : ℝ) := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro e he hf
  cases f with
  | zero => rw [value]; exact Nat.cast_nonneg _
  | succ f' =>
    rw [value_alice]
    apply listMax_le' (Nat.cast_nonneg _)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have hL : Legal g (toSet e.S) v := mem_moves.1 hv
    have hSv : e.S.testBit v = true := mem_toSet.1 hL.1
    have hce : vOk tbl e v = true :=
      List.all_eq_true.1 (List.all_eq_true.1 hc e he) v (List.mem_range.2 v.isLt)
    rw [vOk, hSv] at hce
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hce
    rcases hce with hrep | hnc
    · obtain ⟨⟨v', u, j⟩, _, hx'⟩ := List.any_eq_true.1 hrep
      simp only [repOk, Bool.and_eq_true, beq_iff_eq] at hx'
      obtain ⟨⟨_, hlu⟩, hnext⟩ := hx'
      obtain ⟨hu, hLu⟩ := legal_of_legalB hlu
      unfold nextOk at hnext
      cases hj : tbl[j]? with
      | none => rw [hj] at hnext; exact absurd hnext Bool.false_ne_true
      | some e' =>
      rw [hj] at hnext
      have he' : e' ∈ tbl := List.mem_of_getElem? hj
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnext
      obtain ⟨⟨hS', hf'⟩, hwb⟩ := hnext
      obtain rfl : f' = e'.f + 1 := by omega
      have hTu : (e.S ^^^ 2 ^ (v : Nat)).testBit u = true := mem_toSet.1 hLu.1
      rw [← toSet_xor hSv]
      have h1 : value g w (e'.f + 1) (toSet (e.S ^^^ 2 ^ (v : Nat))) false ≤
          value g w e'.f ((toSet (e.S ^^^ 2 ^ (v : Nat))).erase ⟨u, hu⟩) true := by
        rw [value_bob]
        exact listMin_le' (List.mem_map.2 ⟨⟨u, hu⟩, mem_moves.2 hLu, rfl⟩)
      have hS'' : (toSet (e.S ^^^ 2 ^ (v : Nat))).erase ⟨u, hu⟩ = toSet e'.S := by
        rw [← toSet_xor (v := ⟨u, hu⟩) hTu]
        exact congrArg toSet hS'.symm
      rw [hS''] at h1
      have h2 := ih e'.f (by omega) e' he' rfl
      have h3 : ((wN v + e'.b : Nat) : ℝ) ≤ (e.b : ℝ) := by exact_mod_cast hwb
      push_cast at h3
      simp only [w]
      linarith
    · exfalso
      unfold notConn at hnc
      obtain ⟨r, hr, hcond⟩ := List.any_eq_true.1 hnc
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
        Bool.not_eq_true'] at hcond
      obtain ⟨⟨hrT, hcl⟩, t, ht, htT, hct⟩ := hcond
      have hr' : r < 14 := List.mem_range.1 hr
      have hnot := not_conn _ ⟨r, hr'⟩ ⟨t, ht⟩ hrT htT hcl hct
      rcases hL.2 with h0 | hconn
      · rw [← toSet_xor hSv] at h0
        have : (⟨r, hr'⟩ : Fin 14) ∈ toSet (e.S ^^^ 2 ^ (v : Nat)) := mem_toSet.2 hrT
        rw [h0] at this
        exact absurd this (Finset.notMem_empty _)
      · rw [← toSet_xor hSv] at hconn
        exact hnot hconn

theorem toSet_full : toSet 16383 = Finset.univ := by
  ext i
  simp only [mem_toSet, Finset.mem_univ, iff_true]
  revert i
  decide +kernel

def colL : List Bool :=
  [true, true, true, false, false, false, true, false, false, false, true, true, true, false]

theorem g_bip : Bipartite g := ⟨fun i => colL.getD i false, by decide +kernel⟩

theorem g_simple : Simple g := ⟨by decide +kernel, by decide +kernel⟩

theorem w_sum : (∑ v : Fin 14, wN v) = 21 := by decide +kernel

end BR.GG

open BR.GG in
theorem BR.solution : ¬ Boundless.Problems.Curated.GoldGrabbingEvenBipartite.Goal := by
  intro hG
  have hconn : Boundless.Problems.Curated.GoldGrabbingEvenBipartite.ConnectedOn g Finset.univ := by
    rw [← toSet_full]
    exact conn_of 16383 ⟨0, by decide⟩ (by decide) (by decide +kernel)
  have h := hG 14 g w ⟨7, rfl⟩ (by norm_num) g_simple hconn g_bip (fun v => Nat.cast_nonneg _)
  have hv := sound tbl_ok 14 e0 e0_mem rfl
  have hS : toSet e0.S = Finset.univ := toSet_full
  rw [hS] at hv
  have hb : ((e0.b : Nat) : ℝ) = 10 := by norm_num [e0]
  rw [hb] at hv
  have hs : (∑ v, w v) = 21 := by
    simp only [w]
    rw [← Nat.cast_sum, w_sum]
    norm_num
  rw [hs] at h
  linarith
