-- Standalone Core Lean 4 formalization for SE2193 (zero external dependencies)

namespace CuratedFormal10Batch757D4D6.Common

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

end CuratedFormal10Batch757D4D6.Common

namespace CuratedFormal10Batch757D4D6.Domain4

open CuratedFormal10Batch757D4D6.Common

/-!
## SE2193 (CCF-D4, PathA_frontier)
Decidability of Principal Grade Inference for Call-by-Name Graded Monadic PCF
with Bounded Lock-Order Effects.
Source: Zachery Casey, Shin-ya Katsumata, Marco Gaboardi (2026-12-02),
arXiv:2612.04709v1 [cs.PL], Grade Soundness from Flexibly Graded Effect Trees.
-/

structure LockOrderGrade where
  maxLock : Nat
  lockSeq : List Nat

def isMonotoneLocks : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a <= b) && isMonotoneLocks (b :: rest)

structure GradedTermInstance where
  numLocks : Nat
  termCode : List Nat
  candidateGrade : LockOrderGrade
  hLocks : numLocks >= 1

def IsValidPrincipalGrade (traces : List Nat -> List (List Nat)) (inst : GradedTermInstance) : Prop :=
  isMonotoneLocks inst.candidateGrade.lockSeq = true ∧
  (forall tr : List Nat, tr ∈ traces inst.termCode ->
    isMonotoneLocks tr = true ∧ tr.length <= inst.candidateGrade.lockSeq.length) ∧
  (forall g : LockOrderGrade,
    isMonotoneLocks g.lockSeq = true ->
    (forall tr : List Nat, tr ∈ traces inst.termCode -> tr.length <= g.lockSeq.length) ->
    inst.candidateGrade.lockSeq.length <= g.lockSeq.length)

def SE2193_GradedEffectTreePrincipalGradeDecidable : Prop :=
  exists (traces : List Nat -> List (List Nat)) (dec : TotalHaltingDecider)
      (encode : GradedTermInstance -> List Nat),
    forall inst : GradedTermInstance,
      dec.decide (encode inst) = true <-> IsValidPrincipalGrade traces inst

theorem sanity_SE2193 :
    isMonotoneLocks [1, 2, 2, 5] = true ∧ isMonotoneLocks [1, 3, 2] = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch757D4D6.Domain4
