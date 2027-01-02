-- Standalone Core Lean 4 formalization for TC3250 (zero external dependencies)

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
-- TC3250: Deterministic Near-Linear-Time Exact Minimum-Cost Flow
-- Source: Alex Wice (2026-12-25), arXiv:2612.21496v2 [cs.DS]
-- ============================================================================

structure DirectedArc where
  src : Nat
  dst : Nat
  cap : Nat
  cost : Int

structure MinCostFlowInstance where
  numVerts : Nat
  arcs : List DirectedArc
  demands : List Int
  maxWeightW : Nat
  hVerts : numVerts >= 2
  hDemandsLen : demands.length = numVerts
  hWeightPos : maxWeightW >= 1

def netOutFlow (v : Nat) : List DirectedArc -> List Nat -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, f :: fs =>
      let outC : Int := if a.src == v then Int.ofNat f else 0
      let inC : Int := if a.dst == v then Int.ofNat f else 0
      outC - inC + netOutFlow v as fs

def flowRespectsCaps : List DirectedArc -> List Nat -> Bool
  | [], [] => true
  | a :: as, f :: fs => (f <= a.cap) && flowRespectsCaps as fs
  | _, _ => false

def flowTotalCost : List DirectedArc -> List Nat -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, f :: fs => a.cost * Int.ofNat f + flowTotalCost as fs

def IsFeasibleFlow (inst : MinCostFlowInstance) (flow : List Nat) : Prop :=
  flow.length = inst.arcs.length ∧
  flowRespectsCaps inst.arcs flow = true ∧
  forall v : Nat, v < inst.numVerts -> netOutFlow v inst.arcs flow = getAtInt inst.demands v

structure DetMinCostFlowSolver where
  solve : MinCostFlowInstance -> Option (List Nat)
  steps : MinCostFlowInstance -> Nat
  hPos : forall inst : MinCostFlowInstance, steps inst >= 1

def TC3250_DeterministicNearLinearMinCostFlow : Prop :=
  exists (S : DetMinCostFlowSolver) (c k : Nat),
    c >= 1 ∧
    forall inst : MinCostFlowInstance,
      let sz := inst.numVerts + inst.arcs.length
      S.steps inst <= c * sz * powNat (ceilLog2 (inst.numVerts + inst.maxWeightW + 2) + 1) k ∧
      match S.solve inst with
      | none => Not (exists f : List Nat, IsFeasibleFlow inst f)
      | some fOpt =>
          IsFeasibleFlow inst fOpt ∧
          forall f : List Nat, IsFeasibleFlow inst f ->
            flowTotalCost inst.arcs fOpt <= flowTotalCost inst.arcs f

theorem sanity_TC3250 :
    let a0 : DirectedArc := ⟨0, 1, 5, 3⟩
    let inst : MinCostFlowInstance := ⟨2, [a0], [4, -4], 5, by decide, rfl, by decide⟩
    flowRespectsCaps inst.arcs [4] = true ∧
    netOutFlow 0 inst.arcs [4] = 4 ∧
    flowTotalCost inst.arcs [4] = 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch748D4D6.Domain6
