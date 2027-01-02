-- Standalone Core Lean 4 formalization for TC3273 (zero external dependencies)

namespace CuratedFormal10Batch754D4D6.Common

def powNat : Nat -> Nat -> Nat
  | _, 0 => 1
  | b, k + 1 => b * powNat b k

def ceilLog2Aux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n <= 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

def ceilLog2 (n : Nat) : Nat :=
  ceilLog2Aux n n

def PolyTimeBound (T : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, T n <= c * powNat (n + 2) k

def NearLinearBound (T : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, T n <= c * (n + 1) * powNat (ceilLog2 (n + 2) + 1) k

def LogSpaceBound (S : Nat -> Nat) : Prop :=
  exists c : Nat, c >= 1 ∧ forall n : Nat, S n <= c * (ceilLog2 (n + 2) + 1)

def PolyLogBound (S : Nat -> Nat) : Prop :=
  exists c k : Nat, c >= 1 ∧ forall n : Nat, S n <= c * powNat (ceilLog2 (n + 2) + 1) k

def containsNat : List Nat -> Nat -> Bool
  | [], _ => false
  | x :: xs, v => if x == v then true else containsNat xs v

def getAtNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtNat xs k

def getAtInt : List Int -> Nat -> Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtInt xs k

def getAtBool : List Bool -> Nat -> Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAtBool xs k

def sumListNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

def maxListNat : List Nat -> Nat
  | [] => 0
  | x :: xs =>
      let m := maxListNat xs
      if x >= m then x else m

def countNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: xs, v => (if x == v then 1 else 0) + countNat xs v

def dedupNat : List Nat -> List Nat
  | [] => []
  | x :: xs => if containsNat xs x then dedupNat xs else x :: dedupNat xs

def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

def bitLenAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n == 0 then 0 else 1 + bitLenAux fuel (n / 2)

def bitLenNat (n : Nat) : Nat :=
  if n == 0 then 1 else bitLenAux n n

structure WordRAMProgram where
  numRegs : Nat
  stepLimit : Nat -> Nat
  eval : List Nat -> Nat
  hRegs : numRegs >= 1

structure TotalHaltingDecider where
  decide : List Nat -> Bool
  steps : List Nat -> Nat
  hPos : forall inp : List Nat, steps inp >= 1

structure SpaceBoundedDecider where
  decide : List Nat -> Bool
  spaceUsed : List Nat -> Nat
  hPos : forall inp : List Nat, spaceUsed inp >= 1

theorem sanity_machine_model :
    powNat 2 3 = 8 ∧ ceilLog2 4 = 2 ∧ sumListNat [2, 3, 5] = 10 ∧ bitLenNat 5 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch754D4D6.Common

namespace CuratedFormal10Batch754D4D6.Domain6

open CuratedFormal10Batch754D4D6.Common

/-!
## TC3273 (CCF-D6, PathA_frontier)
Exact Integer Bilinear Tensor Rank Formula for Two-Layer Matrix Multiplication
Boundary Tensors.
Source: Shuyang Fan, Ze Wang (2026-12-06), arXiv:2612.09548v1 [cs.CC],
Exact Rank of the One-Layer Boundary of Matrix Multiplication.
-/

def isTwoLayerBoundary (a b c i j k : Nat) : Bool :=
  (i < a + 2) && (j < b + 2) && (k < c + 2) && !((i < a) && (j < b) && (k < c))

def evalBilinearDecomp (r : Nat) (U V W : Nat -> Nat -> Nat -> Int) (i j k : Nat) : Int :=
  let rec go : Nat -> Int
    | 0 => 0
    | t + 1 => U t i j * V t j k * W t k i + go t
  go r

def HasExactIntBoundaryRank (a b c r : Nat) : Prop :=
  exists (U V W : Nat -> Nat -> Nat -> Int),
    forall i j k : Nat, i < a + 2 -> j < b + 2 -> k < c + 2 ->
      evalBilinearDecomp r U V W i j k = (if isTwoLayerBoundary a b c i j k then 1 else 0)

def TC3273_TwoLayerMMBoundaryExactIntegerRank : Prop :=
  exists (rankFormula : Nat -> Nat -> Nat -> Nat),
    forall a b c : Nat, a >= 2 -> b >= 2 -> c >= 2 ->
      HasExactIntBoundaryRank a b c (rankFormula a b c) ∧
      forall r : Nat, HasExactIntBoundaryRank a b c r -> rankFormula a b c <= r

theorem sanity_TC3273 :
    isTwoLayerBoundary 2 2 2 0 0 0 = false ∧
    isTwoLayerBoundary 2 2 2 2 0 0 = true ∧
    isTwoLayerBoundary 2 2 2 3 3 3 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch754D4D6.Domain6
