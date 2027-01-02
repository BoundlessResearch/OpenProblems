-- Standalone Core Lean 4 formalization for SE2177 (zero external dependencies)

namespace CuratedFormal10Batch749D4D6.Common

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

end CuratedFormal10Batch749D4D6.Common

namespace CuratedFormal10Batch749D4D6.Domain4

open CuratedFormal10Batch749D4D6.Common

-- ============================================================================
-- SE2177: Minimum-Metadata Compaction Synthesis for Pure Operation-Based CRDTs
-- Source: Borrego et al. (2026-12-28), arXiv:2612.44847v1 [cs.PL; cs.DC]
-- ============================================================================

structure CRDTSeqSpec where
  numStates : Nat
  numOps : Nat
  hStates : numStates >= 1
  hOps : numOps >= 1
  stepState : Nat -> Nat -> Nat
  arbitrationRank : Nat -> Nat
  specEncoding : List Nat
  hEnc : specEncoding.length >= 1

def applyOpLog (spec : CRDTSeqSpec) (initState : Nat) : List Nat -> Nat
  | [] => initState
  | op :: rest => applyOpLog spec (spec.stepState initState op) rest

structure CompactionPolicy where
  compact : List Nat -> List Nat
  maxRetained : Nat
  hRetained : maxRetained >= 1

def IsSafeBoundedCompaction (spec : CRDTSeqSpec) (pol : CompactionPolicy) (boundB : Nat) : Prop :=
  pol.maxRetained <= boundB ∧
  forall (log1 log2 : List Nat) (s0 : Nat),
    s0 < spec.numStates ->
    (pol.compact log1).length <= pol.maxRetained ∧
    applyOpLog spec s0 (pol.compact log1 ++ log2) = applyOpLog spec s0 (log1 ++ log2)

def SE2177_MinMetadataCRDTSynthesisPolyTime : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (spec : CRDTSeqSpec) (boundB : Nat),
      boundB >= 1 ->
      let enc := boundB :: spec.numStates :: spec.numOps :: spec.specEncoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> exists pol : CompactionPolicy, IsSafeBoundedCompaction spec pol boundB))

theorem sanity_SE2177 :
    let spec : CRDTSeqSpec :=
      { numStates := 2,
        numOps := 2,
        hStates := by decide,
        hOps := by decide,
        stepState := fun _ op => op % 2,
        arbitrationRank := fun op => op,
        specEncoding := [2, 2, 0, 1],
        hEnc := by decide }
    applyOpLog spec 0 [1, 0, 1] = 1 ∧ applyOpLog spec 0 [1] = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch749D4D6.Domain4
