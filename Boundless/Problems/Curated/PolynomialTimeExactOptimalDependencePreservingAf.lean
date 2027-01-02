-- Standalone Core Lean 4 formalization for SE2187 (zero external dependencies)

namespace CuratedFormal10Batch754D4D6.Common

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

end CuratedFormal10Batch754D4D6.Common

namespace CuratedFormal10Batch754D4D6.Domain4

open CuratedFormal10Batch754D4D6.Common

/-!
## SE2187 (CCF-D4, PathA_frontier)
Polynomial-Time Exact Optimal Dependence-Preserving Affine Tiling and Scheduling
for Parametric Polyhedral Loop Nests.
Source: Xuyang Li et al. (2026-12-04), arXiv:2612.08368v1 [cs.PL],
End-to-End Verified Polyhedral Compilation.
-/

structure PolyhedralDep where
  srcStmt : Nat
  dstStmt : Nat
  distVec : List Int

structure PolyhedralScheduleInstance where
  numStmts : Nat
  dim : Nat
  deps : List PolyhedralDep
  maxCommCost : Nat
  hStmts : numStmts >= 1
  hDim : dim >= 1

def dotIntList : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotIntList as bs

def absIntToNat (z : Int) : Nat :=
  Int.natAbs z

def depPreserved (theta : Nat -> List Int) (shift : Nat -> Int) (d : PolyhedralDep) : Prop :=
  dotIntList (theta d.dstStmt) d.distVec + shift d.dstStmt >= shift d.srcStmt

def totalCommCost (theta : Nat -> List Int) (deps : List PolyhedralDep) : Nat :=
  match deps with
  | [] => 0
  | d :: ds => absIntToNat (dotIntList (theta d.dstStmt) d.distVec) + totalCommCost theta ds

def HasValidAffineSchedule (inst : PolyhedralScheduleInstance) : Prop :=
  exists (theta : Nat -> List Int) (shift : Nat -> Int),
    (forall s : Nat, s < inst.numStmts -> (theta s).length = inst.dim) ∧
    (forall d : PolyhedralDep, d ∈ inst.deps -> depPreserved theta shift d) ∧
    totalCommCost theta inst.deps <= inst.maxCommCost

def SE2187_OptimalDependencePreservingPolyhedralSchedule : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat) (encode : PolyhedralScheduleInstance -> List Nat),
    PolyTimeBound T ∧
    (forall inst : PolyhedralScheduleInstance,
      dec.steps (encode inst) <= T ((encode inst).length) ∧
      (dec.decide (encode inst) = true <-> HasValidAffineSchedule inst))

theorem sanity_SE2187 :
    dotIntList [1, 2] [3, -1] = 1 ∧
    totalCommCost (fun _ => [1, 0]) [{ srcStmt := 0, dstStmt := 1, distVec := [2, 1] }] = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch754D4D6.Domain4
