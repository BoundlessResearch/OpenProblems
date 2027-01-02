-- Standalone Core Lean 4 formalization for DB2188 (zero external dependencies)

namespace CuratedFormal10Batch755D4D6.Common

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

end CuratedFormal10Batch755D4D6.Common

namespace CuratedFormal10Batch755D4D6.Domain5

open CuratedFormal10Batch755D4D6.Common

/-!
## DB2188 (CCF-D5, PathA_frontier)
Polynomial-Time Globally Optimal Per-User Adaptive-K Utility Threshold
Calibration Under Risk Constraints.
Source: Nitin Bisht, Linjiang Guo, Guandong Xu (2026-12-28),
arXiv:2612.45122v1 [cs.IR], Guaranteed Adaptive-K in Recommendations.
-/

structure AdaptiveKInstance where
  numUsers : Nat
  numItems : Nat
  score : Nat -> Nat -> Nat
  relevant : Nat -> Nat -> Bool
  riskLimit : Nat
  targetUtility : Nat
  hUsers : numUsers >= 1
  hItems : numItems >= 1

def userSelectedCount (inst : AdaptiveKInstance) (u tau : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | j + 1 => (if inst.score u j >= tau then 1 else 0) + go j
  go inst.numItems

def userFalsePositives (inst : AdaptiveKInstance) (u tau : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | j + 1 =>
        (if inst.score u j >= tau && !inst.relevant u j then 1 else 0) + go j
  go inst.numItems

def userTruePositives (inst : AdaptiveKInstance) (u tau : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | j + 1 =>
        (if inst.score u j >= tau && inst.relevant u j then 1 else 0) + go j
  go inst.numItems

def totalRisk (inst : AdaptiveKInstance) (taus : Nat -> Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | u + 1 => userFalsePositives inst u (taus u) + go u
  go inst.numUsers

def totalUtility (inst : AdaptiveKInstance) (taus : Nat -> Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | u + 1 => userTruePositives inst u (taus u) + go u
  go inst.numUsers

def HasOptimalAdaptiveKThresholds (inst : AdaptiveKInstance) : Prop :=
  exists taus : Nat -> Nat,
    totalRisk inst taus <= inst.riskLimit ∧
    totalUtility inst taus >= inst.targetUtility

def DB2188_OptimalAdaptiveKThresholdCalibration : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat) (encode : AdaptiveKInstance -> List Nat),
    PolyTimeBound T ∧
    (forall inst : AdaptiveKInstance,
      dec.steps (encode inst) <= T ((encode inst).length) ∧
      (dec.decide (encode inst) = true <-> HasOptimalAdaptiveKThresholds inst))

theorem sanity_DB2188 :
    let inst : AdaptiveKInstance := {
      numUsers := 1,
      numItems := 3,
      score := fun _ j => (j + 1) * 10,
      relevant := fun _ j => j >= 1,
      riskLimit := 0,
      targetUtility := 2,
      hUsers := by decide,
      hItems := by decide
    }
    userTruePositives inst 0 20 = 2 ∧ userFalsePositives inst 0 20 = 0 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch755D4D6.Domain5
