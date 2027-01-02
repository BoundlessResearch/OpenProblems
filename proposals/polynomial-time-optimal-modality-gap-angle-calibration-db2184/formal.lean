-- Standalone Core Lean 4 formalization for DB2184 (zero external dependencies)

namespace CuratedFormal10Batch753D4D6.Common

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

end CuratedFormal10Batch753D4D6.Common

namespace CuratedFormal10Batch753D4D6.Domain5

open CuratedFormal10Batch753D4D6.Common

-- ============================================================================
-- DB2184: Optimal Modality-Gap Angle Calibration for Cross-Modal Retrieval
-- Source: Liang, Jiang, McCreadie, Long (2026-12-20), arXiv:2612.33336v1 [cs.IR]
-- ============================================================================

def dotIntVec : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotIntVec xs ys

def addIntVec : List Int -> List Int -> List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addIntVec xs ys

def l1NormInt : List Int -> Nat
  | [] => 0
  | x :: xs => x.natAbs + l1NormInt xs

structure CrossModalGapInstance where
  dim : Nat
  queries : List (List Int)
  targets : List (List Int)
  maxShiftNorm : Nat
  targetRecallCount : Nat
  hDim : dim >= 2
  hSameLen : queries.length = targets.length
  hNonEmpty : queries.length >= 2
  encoding : List Nat
  hEnc : encoding.length >= 1

def IsTop1Match (qShifted : List Int) (gold : List Int) (allTargets : List (List Int)) : Prop :=
  forall cand : List Int, cand ∈ allTargets ->
    dotIntVec qShifted gold >= dotIntVec qShifted cand

def HasCalibratedGapShift (inst : CrossModalGapInstance) : Prop :=
  exists (shift : List Int) (matchedIndices : List Nat),
    shift.length = inst.dim ∧
    l1NormInt shift <= inst.maxShiftNorm ∧
    (dedupNat matchedIndices).length >= inst.targetRecallCount ∧
    forall idx : Nat, idx ∈ matchedIndices ->
      idx < inst.queries.length ∧
      match inst.queries[idx]?, inst.targets[idx]? with
      | some q, some t => IsTop1Match (addIntVec q shift) t inst.targets
      | _, _ => False

def DB2184_OptimalModalityGapAngleCalibration : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : CrossModalGapInstance,
      let enc := inst.dim :: inst.maxShiftNorm :: inst.targetRecallCount :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> HasCalibratedGapShift inst))

theorem sanity_DB2184 :
    dotIntVec (addIntVec [1, 0] [1, 2]) [2, 1] = 6 ∧ l1NormInt [1, -2] = 3 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch753D4D6.Domain5
