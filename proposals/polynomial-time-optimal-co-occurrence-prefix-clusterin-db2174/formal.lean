-- Standalone Core Lean 4 formalization for DB2174 (zero external dependencies)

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

namespace CuratedFormal10Batch748D4D6.Domain5

open CuratedFormal10Batch748D4D6.Common

-- ============================================================================
-- DB2174: Factorized Prefix Clustering Under Directional Ranking Accuracy
-- Source: Rabiah, Chen, McAuley (2026-12-10), arXiv:2612.17611v1 [cs.IR]
-- ============================================================================

structure SeqRecDataset where
  numItems : Nat
  numClusters : Nat
  transitions : List (Nat × Nat)
  targetHits : Nat
  hItems : numItems >= 2
  hClusters : numClusters >= 1
  hTrans : transitions.length >= 1

def countClusteredHits (assign : List Nat) : List (Nat × Nat) -> Nat
  | [] => 0
  | (u, v) :: rest =>
      let hit := if getAtNat assign u == getAtNat assign v then 1 else 0
      hit + countClusteredHits assign rest

def HasValidFactorizedAssignment (ds : SeqRecDataset) : Prop :=
  exists assign : List Nat,
    assign.length = ds.numItems ∧
    (forall i : Nat, i < ds.numItems -> getAtNat assign i < ds.numClusters) ∧
    countClusteredHits assign ds.transitions >= ds.targetHits

def encodePairs : List (Nat × Nat) -> List Nat
  | [] => []
  | (u, v) :: rest => u :: v :: encodePairs rest

def encodeSeqRec (ds : SeqRecDataset) : List Nat :=
  [ds.numItems, ds.numClusters, ds.targetHits, ds.transitions.length] ++ encodePairs ds.transitions

def DB2174_FactorizedPrefixDirectionalRankingOpt : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (ds : SeqRecDataset),
      let enc := encodeSeqRec ds
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> HasValidFactorizedAssignment ds))

theorem sanity_DB2174 :
    let ds : SeqRecDataset :=
      ⟨3, 2, [(0, 1), (1, 2), (0, 2)], 2, by decide, by decide, by decide⟩
    countClusteredHits [0, 0, 1] ds.transitions = 1 ∧
    countClusteredHits [0, 0, 0] ds.transitions = 3 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch748D4D6.Domain5
