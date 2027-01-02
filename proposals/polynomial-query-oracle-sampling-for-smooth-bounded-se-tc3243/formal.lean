-- Standalone Core Lean 4 formalization for TC3243 (zero external dependencies)

namespace CuratedFormal10Batch746D4D6.Common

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

end CuratedFormal10Batch746D4D6.Common

namespace CuratedFormal10Batch746D4D6.Domain6

open CuratedFormal10Batch746D4D6.Common

-- ============================================================================
-- TC3243: Non-Log-Concave Sampling Query Complexity Under Poincare Condition
-- Source: He, Lei, Shao, Zhang (SJTU, 2026-02-09), arXiv:2507.11236v4
-- ============================================================================

structure DiscretePotential where
  dim : Nat
  gridSize : Nat
  smoothL : Nat
  secondMomentM : Nat
  poincareC : Nat
  potentialVal : List Nat -> Int
  hDim : dim >= 1
  hGrid : gridSize >= 2
  hSmooth : smoothL >= 1
  hMoment : secondMomentM >= 1
  hPoincare : poincareC >= 1

structure OraclePotentialSampler where
  queryBudget : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  scaledTVErr : DiscretePotential -> Nat -> Nat
  hPos : forall d l m p e : Nat, queryBudget d l m p e >= 1

def IsPolyQueryPotentialSampler (A : OraclePotentialSampler) : Prop :=
  exists c k : Nat, c >= 1 ∧
    forall d l m p e : Nat,
      A.queryBudget d l m p e <= c * powNat (d + l + m + p + e + 2) k

def MeetsDiscreteTVTarget (A : OraclePotentialSampler) : Prop :=
  forall (P : DiscretePotential) (invEps : Nat),
    invEps >= 2 ->
    A.scaledTVErr P invEps * invEps <= 1000

def TC3243_NonLogConcaveSamplingQueryThreshold : Prop :=
  exists (A : OraclePotentialSampler),
    IsPolyQueryPotentialSampler A ∧
    MeetsDiscreteTVTarget A

theorem sanity_TC3243 :
    let P : DiscretePotential :=
      { dim := 1,
        gridSize := 4,
        smoothL := 2,
        secondMomentM := 5,
        poincareC := 3,
        potentialVal := fun pt =>
          let x := getAtNat pt 0
          Int.ofNat (x * x),
        hDim := by decide,
        hGrid := by decide,
        hSmooth := by decide,
        hMoment := by decide,
        hPoincare := by decide }
    P.dim = 1 ∧ P.gridSize = 4 ∧ P.potentialVal [2] = 4 := by
  refine ⟨rfl, rfl, rfl⟩

end CuratedFormal10Batch746D4D6.Domain6
