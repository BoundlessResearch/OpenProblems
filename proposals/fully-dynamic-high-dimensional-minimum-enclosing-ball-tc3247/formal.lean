-- Standalone Core Lean 4 formalization for TC3247 (zero external dependencies)

namespace CuratedFormal10Batch747D4D6.Common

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

end CuratedFormal10Batch747D4D6.Common

namespace CuratedFormal10Batch747D4D6.Domain6

open CuratedFormal10Batch747D4D6.Common

-- ============================================================================
-- TC3247: Dynamic High-Dimensional MEB Beating the 2/sqrt(e) Streaming Barrier
-- Source: Giliberti, Hajiaghayi, Monemizadeh (2026-12-09), arXiv:2612.12054v2
-- ============================================================================

def sqDistInt6 : List Int -> List Int -> Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
      let diff : Int := x - y
      (diff * diff).toNat + sqDistInt6 xs ys

def maxSqDistFromCenter (center : List Int) : List (List Int) -> Nat
  | [] => 0
  | p :: ps =>
      let d := sqDistInt6 center p
      let m := maxSqDistFromCenter center ps
      if d >= m then d else m

inductive MEBOp where
  | insertPt (pt : List Int)
  | deleteAt (idx : Nat)

def removeAtList : List (List Int) -> Nat -> List (List Int)
  | [], _ => []
  | _ :: ps, 0 => ps
  | p :: ps, k + 1 => p :: removeAtList ps k

def refApplyMEBOp (pts : List (List Int)) : MEBOp -> List (List Int)
  | MEBOp.insertPt p => pts ++ [p]
  | MEBOp.deleteAt i => removeAtList pts i

structure DynamicMEBDS where
  State : Type
  dim : Nat
  hDim : dim >= 1
  init : State
  applyOp : State -> MEBOp -> State
  queryCenter : State -> List Int
  updateSteps : State -> MEBOp -> Nat
  wordsUsed : State -> Nat

def runMEBWithRatio (ds : DynamicMEBDS) (cUpd kLog cSpace : Nat) :
    ds.State -> List (List Int) -> List MEBOp -> Prop
  | _, _, [] => True
  | st, refPts, op :: ops =>
      let st1 := ds.applyOp st op
      let ref1 := refApplyMEBOp refPts op
      let cHat := ds.queryCenter st1
      let rHatSq := maxSqDistFromCenter cHat ref1
      ds.updateSteps st op <= cUpd * ds.dim * powNat (ceilLog2 (ref1.length + 2) + 1) kLog ∧
      ds.wordsUsed st1 <= cSpace * ds.dim * (ref1.length + 1) ∧
      (forall optCenter : List Int,
        optCenter.length = ds.dim ->
        25 * rHatSq <= 36 * maxSqDistFromCenter optCenter ref1) ∧
      runMEBWithRatio ds cUpd kLog cSpace st1 ref1 ops

def TC3247_DynamicMEBBeyondStreamingBarrier : Prop :=
  exists (ds : DynamicMEBDS) (cUpd kLog cSpace : Nat),
    cUpd >= 1 ∧
    cSpace >= 1 ∧
    forall (ops : List MEBOp),
      ops.length >= 1 ->
      runMEBWithRatio ds cUpd kLog cSpace ds.init [] ops

theorem sanity_TC3247 :
    let pts : List (List Int) := [[0, 0], [4, 0]]
    maxSqDistFromCenter [2, 0] pts = 4 ∧
    maxSqDistFromCenter [0, 0] pts = 16 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch747D4D6.Domain6
