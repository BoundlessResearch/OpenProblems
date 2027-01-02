-- Standalone Core Lean 4 formalization for DB2190 (zero external dependencies)

namespace CuratedFormal10Batch756D4D6.Common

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

end CuratedFormal10Batch756D4D6.Common

namespace CuratedFormal10Batch756D4D6.Domain5

open CuratedFormal10Batch756D4D6.Common

/-!
## DB2190 (CCF-D5, PathA_frontier)
Adversarial-Order Sublinear Regret and Zero Constraint Violation for
Multi-Constraint Online Traffic Allocation.
Source: Kaiyuan Liu et al. (2026-12-01), arXiv:2612.01571v1 [cs.LG],
RADA: Residual-Aware Dual Adaptation for Online Traffic Allocation in E-Commerce.
-/

structure TrafficAllocInstance where
  horizon : Nat
  numArms : Nat
  numConstraints : Nat
  reward : Nat -> Nat -> Nat
  cost : Nat -> Nat -> Nat -> Nat
  quota : Nat -> Nat
  hHorizon : horizon >= 1
  hArms : numArms >= 1
  hConstraints : numConstraints >= 1

def totalRewardAlloc (inst : TrafficAllocInstance) (pick : Nat -> Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | t + 1 => inst.reward t (pick t) + go t
  go inst.horizon

def totalCostAlloc (inst : TrafficAllocInstance) (pick : Nat -> Nat) (j : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | t + 1 => inst.cost t (pick t) j + go t
  go inst.horizon

def IsFeasibleAlloc (inst : TrafficAllocInstance) (pick : Nat -> Nat) : Prop :=
  (forall t : Nat, t < inst.horizon -> pick t < inst.numArms) ∧
  (forall j : Nat, j < inst.numConstraints -> totalCostAlloc inst pick j <= inst.quota j)

def DB2190_AdversarialOnlineTrafficAllocationRegret : Prop :=
  exists (c : Nat) (onlinePick : TrafficAllocInstance -> Nat -> Nat),
    c >= 1 ∧
    forall inst : TrafficAllocInstance,
      (exists feas : Nat -> Nat, IsFeasibleAlloc inst feas) ->
      IsFeasibleAlloc inst (onlinePick inst) ∧
      forall opt : Nat -> Nat,
        IsFeasibleAlloc inst opt ->
        totalRewardAlloc inst (onlinePick inst) +
          c * (ceilLog2 (inst.horizon + 2) + 1) * inst.numConstraints >=
          totalRewardAlloc inst opt

theorem sanity_DB2190 :
    let inst : TrafficAllocInstance := {
      horizon := 2,
      numArms := 2,
      numConstraints := 1,
      reward := fun _ a => a + 3,
      cost := fun _ a _ => a + 1,
      quota := fun _ => 4,
      hHorizon := by decide,
      hArms := by decide,
      hConstraints := by decide
    }
    totalRewardAlloc inst (fun _ => 1) = 8 ∧ totalCostAlloc inst (fun _ => 1) 0 = 4 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch756D4D6.Domain5
