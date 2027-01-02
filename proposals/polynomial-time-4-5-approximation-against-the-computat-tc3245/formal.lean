-- Standalone Core Lean 4 formalization for TC3245 (zero external dependencies)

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
-- TC3245: Known i.i.d. Online Bipartite Matching 4/5-Approximation Threshold
-- Source: Yifeng Teng, Zongjun Yang (2026-11-17), arXiv:2611.23157v1 [cs.DS]
-- ============================================================================

structure IIDMatchingInstance where
  numOffline : Nat
  numTypes : Nat
  horizonT : Nat
  typeWeights : List Nat
  typeNeighbors : List (List Nat)
  hOffline : numOffline >= 1
  hTypes : numTypes >= 1
  hHorizon : horizonT >= 1
  hWeightsLen : typeWeights.length = numTypes
  hNeighLen : typeNeighbors.length = numTypes
  hTotalPos : sumListNat typeWeights >= 1

structure OnlineMatchingPolicy where
  chooseOffline : IIDMatchingInstance -> List Nat -> Nat -> Option Nat
  stepCost : Nat -> Nat

def simPolicyOnSeq (inst : IIDMatchingInstance) (pol : OnlineMatchingPolicy) :
    List Nat -> List Nat -> Nat
  | _, [] => 0
  | matched, t :: ts =>
      match pol.chooseOffline inst matched t with
      | none => simPolicyOnSeq inst pol matched ts
      | some u =>
          let valid := (u < inst.numOffline) && !(containsNat matched u) &&
            containsNat (match inst.typeNeighbors.drop t with | [] => [] | ns :: _ => ns) u
          if valid then
            1 + simPolicyOnSeq inst pol (u :: matched) ts
          else
            simPolicyOnSeq inst pol matched ts

def TC3245_IIDOnlineMatchingOptimalApproxThreshold : Prop :=
  exists (alg : OnlineMatchingPolicy),
    PolyTimeBound alg.stepCost ∧
    forall (inst : IIDMatchingInstance) (optPol : OnlineMatchingPolicy) (sampleSeqs : List (List Nat)),
      sampleSeqs.length >= 1 ->
      let algTotal := sumListNat (sampleSeqs.map (simPolicyOnSeq inst alg []))
      let optTotal := sumListNat (sampleSeqs.map (simPolicyOnSeq inst optPol []))
      5 * algTotal >= 4 * optTotal

theorem sanity_TC3245 :
    let inst : IIDMatchingInstance :=
      ⟨2, 2, 2, [1, 1], [[0, 1], [1]], by decide, by decide, by decide, rfl, rfl, by decide⟩
    let greedy : OnlineMatchingPolicy :=
      ⟨fun _ matched t =>
        if t == 0 then
          if !(containsNat matched 0) then some 0 else some 1
        else
          if !(containsNat matched 1) then some 1 else none,
       fun n => n + 1⟩
    simPolicyOnSeq inst greedy [] [0, 1] = 2 := by
  decide

end CuratedFormal10Batch747D4D6.Domain6
