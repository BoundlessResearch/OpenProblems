-- Standalone Core Lean 4 formalization for DB2172 (zero external dependencies)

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

namespace CuratedFormal10Batch747D4D6.Domain5

open CuratedFormal10Batch747D4D6.Common

-- ============================================================================
-- DB2172: Dynamic Two-Tier Exact k-NN Vector Index with Sublinear Survivors
-- Source: Dongfang Zhao (2026-11-22), arXiv:2611.29252v1 [cs.DC; cs.DB; cs.IR]
-- ============================================================================

def sqDistInt : List Int -> List Int -> Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
      let diff : Int := x - y
      (diff * diff).toNat + sqDistInt xs ys

def minDistToDataset (q : List Int) : List (List Int) -> Nat
  | [] => 0
  | [v] => sqDistInt q v
  | v :: vs =>
      let d := sqDistInt q v
      let m := minDistToDataset q vs
      if d <= m then d else m

structure TwoTierExactNNIndex where
  State : Type
  dim : Nat
  hDim : dim >= 1
  init : State
  insertVec : State -> List Int -> State
  screenSurvivors : State -> List Int -> List Nat
  exactTop1Dist : State -> List Int -> Nat

def insertAllVecs (idx : TwoTierExactNNIndex) : idx.State -> List (List Int) -> idx.State
  | st, [] => st
  | st, v :: vs => insertAllVecs idx (idx.insertVec st v) vs

def DB2172_ExactSublinearSurvivorVectorIndex : Prop :=
  exists (idx : TwoTierExactNNIndex) (c numExp denExp : Nat),
    c >= 1 ∧
    denExp >= 2 ∧
    numExp < denExp ∧
    forall (ds : List (List Int)) (q : List Int),
      ds.length >= 2 ->
      q.length = idx.dim ->
      (forall v : List Int, v.length = idx.dim) ->
      let st := insertAllVecs idx idx.init ds
      let surv := idx.screenSurvivors st q
      idx.exactTop1Dist st q = minDistToDataset q ds ∧
      powNat surv.length denExp <= powNat c denExp * powNat ds.length numExp

theorem sanity_DB2172 :
    let q : List Int := [1, 2]
    let ds : List (List Int) := [[4, 6], [1, 3], [0, 0]]
    sqDistInt q [1, 3] = 1 ∧ minDistToDataset q ds = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch747D4D6.Domain5
