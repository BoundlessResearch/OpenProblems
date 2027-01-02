-- Standalone Core Lean 4 formalization for DB2180 (zero external dependencies)

namespace CuratedFormal10Batch751D4D6.Common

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

end CuratedFormal10Batch751D4D6.Common

namespace CuratedFormal10Batch751D4D6.Domain5

open CuratedFormal10Batch751D4D6.Common

-- ============================================================================
-- DB2180: Minimum-Space Composable Base Graph Family for Hybrid Vector Search
-- Source: Guo, Wang, Song, Yang (2026-12-16), arXiv:2612.25910v1 [cs.DB]
-- ============================================================================

structure HybridGraphInstance where
  numObjects : Nat
  predicateGroups : List (List Nat)
  edgeBudget : Nat
  hObjs : numObjects >= 2
  hPreds : predicateGroups.length >= 1
  hBudget : edgeBudget >= 1
  encoding : List Nat
  hEnc : encoding.length >= 1

def countSubgraphEdges (edges : List (Nat × Nat)) (subset : List Nat) : Nat :=
  match edges with
  | [] => 0
  | (u, v) :: rest =>
      (if containsNat subset u && containsNat subset v then 1 else 0) +
      countSubgraphEdges rest subset

def HasComposableBaseGraphFamily (inst : HybridGraphInstance) : Prop :=
  exists (baseEdges : List (Nat × Nat)),
    baseEdges.length <= inst.edgeBudget ∧
    forall grp : List Nat, grp ∈ inst.predicateGroups ->
      grp.length <= 1 ∨ countSubgraphEdges baseEdges grp + 1 >= grp.length

def DB2180_MinSpaceComposableHybridGraphIndex : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : HybridGraphInstance,
      let enc := inst.numObjects :: inst.edgeBudget :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> HasComposableBaseGraphFamily inst))

theorem sanity_DB2180 :
    countSubgraphEdges [(0, 1), (1, 2), (2, 3)] [0, 1, 2] = 2 := by
  decide

end CuratedFormal10Batch751D4D6.Domain5
