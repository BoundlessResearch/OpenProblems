-- Standalone Core Lean 4 formalization for DB2178 (zero external dependencies)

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

namespace CuratedFormal10Batch750D4D6.Domain5

open CuratedFormal10Batch750D4D6.Common

-- ============================================================================
-- DB2178: Optimal Portal Centroid Graph Under Fixed Probing Budget (HIG)
-- Source: Zhang et al. (2026-12-22), arXiv:2612.37231v1 [cs.DB]
-- ============================================================================

structure PortalRoutingInstance where
  numFineCentroids : Nat
  maxOutDeg : Nat
  probeBudget : Nat
  targetHits : Nat
  queryTargets : List (List Nat)
  hFine : numFineCentroids >= 2
  hDeg : maxOutDeg >= 1
  hBudget : probeBudget >= 1
  hQueries : queryTargets.length >= 1
  encoding : List Nat
  hEnc : encoding.length >= 1

def countListHits (visited targets : List Nat) : Nat :=
  match targets with
  | [] => 0
  | t :: rest => (if containsNat visited t then 1 else 0) + countListHits visited rest

def HasValidPortalGraph (inst : PortalRoutingInstance) : Prop :=
  exists (adj : Nat -> List Nat),
    (forall c : Nat, c < inst.numFineCentroids -> (adj c).length <= inst.maxOutDeg) ∧
    (forall targets : List Nat, targets ∈ inst.queryTargets ->
      exists startC : Nat,
        startC < inst.numFineCentroids ∧
        let visited := (startC :: adj startC).take inst.probeBudget
        countListHits visited targets >= inst.targetHits)

def DB2178_OptimalPortalCentroidRoutingBudget : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : PortalRoutingInstance,
      let enc := inst.numFineCentroids :: inst.maxOutDeg :: inst.probeBudget :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> HasValidPortalGraph inst))

theorem sanity_DB2178 :
    countListHits [0, 2, 3] [2, 3, 5] = 2 := by
  decide

end CuratedFormal10Batch750D4D6.Domain5
