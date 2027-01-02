-- Standalone Core Lean 4 formalization for TC3263 (zero external dependencies)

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

namespace CuratedFormal10Batch751D4D6.Domain6

open CuratedFormal10Batch751D4D6.Common

-- ============================================================================
-- TC3263: PTAS for Fair Repetitive Scheduling with Arbitrary Release Dates
-- Source: Buchem, Megow, Uetz, Winschermann (2026-12-14), arXiv:2612.22435v1 [cs.DS]
-- ============================================================================

structure RepetitiveSchedInstance where
  numAgents : Nat
  numDays : Nat
  numMachines : Nat
  releaseTimes : List (List Nat)
  procTimes : List (List Nat)
  hAgents : numAgents >= 1
  hDays : numDays >= 1
  hMachines : numMachines >= 1
  encoding : List Nat
  hEnc : encoding.length >= 1

def maxAgentCompletion (agentTotals : List Nat) : Nat :=
  maxListNat agentTotals

def TC3263_PTASFairRepetitiveSchedulingReleaseDates : Prop :=
  forall epsDen : Nat, epsDen >= 2 ->
    exists (alg : RepetitiveSchedInstance -> List Nat)
           (steps : RepetitiveSchedInstance -> Nat) (T : Nat -> Nat),
      PolyTimeBound T ∧
      forall inst : RepetitiveSchedInstance,
        let encLen := inst.numAgents + inst.numDays + inst.numMachines + inst.encoding.length
        steps inst <= T encLen ∧
        (alg inst).length = inst.numAgents ∧
        forall optTotals : List Nat,
          optTotals.length = inst.numAgents ->
          epsDen * maxAgentCompletion (alg inst) <= (epsDen + 1) * maxAgentCompletion optTotals

theorem sanity_TC3263 :
    maxAgentCompletion [5, 9, 4] = 9 := by
  decide

end CuratedFormal10Batch751D4D6.Domain6
