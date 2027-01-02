-- Standalone Core Lean 4 formalization for SE2195 (zero external dependencies)

namespace CuratedFormal10Batch758D4D6.Common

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

end CuratedFormal10Batch758D4D6.Common

namespace CuratedFormal10Batch758D4D6.Domain4

open CuratedFormal10Batch758D4D6.Common

/-!
## SE2195 (CCF-D4, PathA_frontier)
Exact Polynomial-Time Necessary-and-Sufficient Virtual-Deadline Schedulability
for Multi-Segment Tasks on Preemptive CPU-Accelerator Platforms under EDF.
Source: Yidi Wang, Yezhou Zhang, Hyunjong Choi (2026-11-09),
arXiv:2612.08075v1 [cs.OS], Scheduling Multi-Segment Tasks on Preemptive
CPU-Accelerator Platforms under EDF.
-/

structure CpuAccelTask where
  cpuId : Nat
  segCosts : List Nat
  segIsAccel : List Bool
  period : Nat
  deadline : Nat
  hNonEmpty : segCosts.length >= 1
  hMatch : segCosts.length = segIsAccel.length
  hPeriod : period >= 1
  hDeadline : deadline >= 1

structure CpuAccelPlatform where
  numCpus : Nat
  preemptCost : Nat
  tasks : List CpuAccelTask
  hCpus : numCpus >= 1

def sumNatList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

def IsValidVirtualDeadlinePlan (plat : CpuAccelPlatform)
    (vDeadlines : Nat -> List Nat) : Prop :=
  forall idx : Nat, idx < plat.tasks.length ->
    forall t : CpuAccelTask, plat.tasks[idx]? = some t ->
      (vDeadlines idx).length = t.segCosts.length ∧
      sumNatList (vDeadlines idx) <= t.deadline ∧
      forall s : Nat, s < t.segCosts.length ->
        forall c d : Nat,
          t.segCosts[s]? = some c ->
          (vDeadlines idx)[s]? = some d ->
          c + (if t.segIsAccel[s]? = some true then plat.preemptCost else 0) <= d

def SE2195_PreemptiveCpuAccelEDFExactSchedulabilityPolyTime : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat)
      (encode : CpuAccelPlatform -> List Nat),
    PolyTimeBound T ∧
    forall plat : CpuAccelPlatform,
      dec.steps (encode plat) <= T ((encode plat).length) ∧
      (dec.decide (encode plat) = true <->
        exists vDeadlines : Nat -> List Nat,
          IsValidVirtualDeadlinePlan plat vDeadlines)

theorem sanity_SE2195 :
    sumNatList [3, 5, 2] = 10 ∧ sumNatList [] = 0 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch758D4D6.Domain4
