-- Standalone Core Lean 4 formalization for TC3257 (zero external dependencies)

namespace CuratedFormal10Batch750D4D6.Common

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

end CuratedFormal10Batch750D4D6.Common

namespace CuratedFormal10Batch750D4D6.Domain6

open CuratedFormal10Batch750D4D6.Common

-- ============================================================================
-- TC3257: Tight Sign-Rank for Constant-Cost Randomized XOR Communication
-- Source: Fang, Hatami, Hatami, Hosseini (2026-12-29), arXiv:2612.44110v2 [cs.CC]
-- ============================================================================

def xorBits : List Bool -> List Bool -> List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a != b) :: xorBits as bs

structure SignMatrixModel where
  dim : Nat
  hDim : dim >= 1
  uVec : List Bool -> List Int
  vVec : List Bool -> List Int

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def RealizesXORSignMatrix (f : List Bool -> Bool) (n : Nat) (M : SignMatrixModel) : Prop :=
  forall x y : List Bool,
    x.length = n ->
    y.length = n ->
    let val := dotInt (M.uVec x) (M.vVec y)
    if f (xorBits x y) then val > 0 else val < 0

def TC3257_TightSignRankConstantCostXORComm : Prop :=
  exists (cCost cRank : Nat),
    cCost >= 1 ∧ cRank >= 1 ∧
    forall n : Nat, n >= 4 ->
      exists (f : List Bool -> Bool),
        forall M : SignMatrixModel,
          RealizesXORSignMatrix f n M ->
          cRank * M.dim >= powNat 2 (n / 2)

theorem sanity_TC3257 :
    xorBits [true, false, true] [true, true, false] = [false, true, true] ∧
    dotInt [1, -1] [2, 1] = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch750D4D6.Domain6
