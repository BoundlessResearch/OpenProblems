-- Standalone Core Lean 4 formalization for TC3249 (zero external dependencies)

namespace CuratedFormal10Batch748D4D6.Common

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

end CuratedFormal10Batch748D4D6.Common

namespace CuratedFormal10Batch748D4D6.Domain6

open CuratedFormal10Batch748D4D6.Common

-- ============================================================================
-- TC3249: Linear-Time Longest Unbordered Factor Over Comparison-Only Alphabets
-- Source: Takuya Mieno (2026-11-09), arXiv:2611.12146v1 [cs.DS]
-- ============================================================================

def hasBorderOfLen (w : List Nat) (k : Nat) : Bool :=
  (w.take k) == (w.drop (w.length - k))

def hasAnyBorderAux (w : List Nat) : Nat -> Bool
  | 0 => false
  | k + 1 => hasBorderOfLen w (k + 1) || hasAnyBorderAux w k

def isUnbordered (w : List Nat) : Bool :=
  if w.length <= 1 then true else !(hasAnyBorderAux w (w.length - 1))

def longestUnborderedFrom (s : List Nat) : Nat -> Nat
  | 0 => 0
  | len + 1 =>
      if isUnbordered (s.take (len + 1)) then
        len + 1
      else
        longestUnborderedFrom s len

def longestUnborderedFactorLen : List Nat -> Nat
  | [] => 0
  | x :: xs =>
      let cur := longestUnborderedFrom (x :: xs) (x :: xs).length
      let rest := longestUnborderedFactorLen xs
      if cur >= rest then cur else rest

structure ComparisonStringAlg where
  computeLen : List Nat -> Nat
  comparisons : List Nat -> Nat
  hPos : forall s : List Nat, comparisons s >= 1

def TC3249_ComparisonOnlyLinearLongestUnborderedFactor : Prop :=
  exists (alg : ComparisonStringAlg) (c : Nat),
    c >= 1 ∧
    forall s : List Nat,
      s.length >= 1 ->
      alg.computeLen s = longestUnborderedFactorLen s ∧
      alg.comparisons s <= c * s.length

theorem sanity_TC3249 :
    isUnbordered [0, 1, 0] = false ∧
    isUnbordered [0, 1, 1] = true ∧
    longestUnborderedFactorLen [0, 1, 0, 1] = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch748D4D6.Domain6
