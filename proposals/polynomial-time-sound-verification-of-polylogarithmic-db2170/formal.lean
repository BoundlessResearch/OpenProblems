-- Standalone Core Lean 4 formalization for DB2170 (zero external dependencies)

namespace CuratedFormal10Batch746D4D6.Common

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

end CuratedFormal10Batch746D4D6.Common

namespace CuratedFormal10Batch746D4D6.Domain5

open CuratedFormal10Batch746D4D6.Common

-- ============================================================================
-- DB2170: Verified Sublinear Query Accelerator Maintenance Under Row Deltas
-- Source: Balasingam, Ngom, Yu, Kraska (MIT CSAIL, 2026-11-04), arXiv:2610.20527v3
-- ============================================================================

structure RowDelta where
  keyX : Nat
  keyY : Nat
  weight : Int
  isInsert : Bool

structure RangeQuery where
  xLo : Nat
  xHi : Nat
  yLo : Nat
  yHi : Nat
  hX : xLo <= xHi
  hY : yLo <= yHi

def inBox (x y : Nat) (q : RangeQuery) : Bool :=
  (q.xLo <= x) && (x <= q.xHi) && (q.yLo <= y) && (y <= q.yHi)

def bagRangeSum : List RowDelta -> RangeQuery -> Int
  | [], _ => 0
  | d :: ds, q =>
      let contrib : Int :=
        if inBox d.keyX d.keyY q then
          if d.isInsert then d.weight else -d.weight
        else
          0
      contrib + bagRangeSum ds q

structure StatefulRangeAccelerator where
  State : Type
  codeBytes : List Nat
  hCode : codeBytes.length >= 1
  init : State
  applyDelta : State -> RowDelta -> State
  execQuery : State -> RangeQuery -> Int
  queryCost : Nat -> Nat
  applyCost : Nat -> Nat

def applyAllDeltas (acc : StatefulRangeAccelerator) : acc.State -> List RowDelta -> acc.State
  | st, [] => st
  | st, d :: ds => applyAllDeltas acc (acc.applyDelta st d) ds

def IsSoundRangeAccelerator (acc : StatefulRangeAccelerator) : Prop :=
  forall (ds : List RowDelta) (q : RangeQuery),
    acc.execQuery (applyAllDeltas acc acc.init ds) q = bagRangeSum ds q

def HasPolyLogRangeCost (acc : StatefulRangeAccelerator) : Prop :=
  PolyLogBound acc.queryCost ∧ PolyLogBound acc.applyCost

def DB2170_VerifiedSublinearQueryAcceleratorMaintenance : Prop :=
  exists (V : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (acc : StatefulRangeAccelerator),
      HasPolyLogRangeCost acc ->
      V.steps acc.codeBytes <= T acc.codeBytes.length ∧
      (V.decide acc.codeBytes = true <-> IsSoundRangeAccelerator acc))

theorem sanity_DB2170 :
    let q : RangeQuery := ⟨1, 5, 2, 6, by decide, by decide⟩
    let ds : List RowDelta :=
      [ ⟨2, 3, 10, true⟩,
        ⟨4, 5, 7, true⟩,
        ⟨2, 3, 4, false⟩,
        ⟨9, 9, 100, true⟩ ]
    bagRangeSum ds q = 13 := by
  decide

end CuratedFormal10Batch746D4D6.Domain5
