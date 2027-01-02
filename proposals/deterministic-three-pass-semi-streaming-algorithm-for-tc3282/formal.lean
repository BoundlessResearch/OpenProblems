-- Standalone Core Lean 4 formalization for TC3282 (zero external dependencies)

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

namespace CuratedFormal10Batch756D4D6.Domain6

open CuratedFormal10Batch756D4D6.Common

/-!
## TC3282 (CCF-D6, PathA_frontier)
Deterministic Three-Pass Semi-Streaming Algorithm for Exact Weighted Global
Minimum Cut.
Source: Bojun Liu, S. Clif Liu, Shuaibo Yang (2026-12-30), arXiv:2612.49093v1 [cs.DS],
Exact Weighted Minimum Cut in Three Passes.
-/

structure WeightedEdge where
  u : Nat
  v : Nat
  w : Nat

def cutWeight (edges : List WeightedEdge) (side : Nat -> Bool) : Nat :=
  match edges with
  | [] => 0
  | e :: es => (if side e.u != side e.v then e.w else 0) + cutWeight es side

def IsNontrivialCut (n : Nat) (side : Nat -> Bool) : Prop :=
  (exists a : Nat, a < n ∧ side a = true) ∧
  (exists b : Nat, b < n ∧ side b = false)

def TC3282_DetThreePassWeightedMinCutSemiStream : Prop :=
  exists (c k : Nat) (pass1 pass2 pass3 : Nat -> List Nat -> List WeightedEdge -> List Nat)
      (extractCut : List Nat -> Nat -> Bool),
    c >= 1 ∧
    forall (n : Nat) (edges : List WeightedEdge),
      n >= 2 ->
      let s1 := pass1 n [] edges
      let s2 := pass2 n s1 edges
      let s3 := pass3 n s2 edges
      let memBound := c * n * powNat (ceilLog2 (n + 2) + 1) k
      s1.length <= memBound ∧ s2.length <= memBound ∧ s3.length <= memBound ∧
      IsNontrivialCut n (extractCut s3) ∧
      forall other : Nat -> Bool,
        IsNontrivialCut n other ->
        cutWeight edges (extractCut s3) <= cutWeight edges other

theorem sanity_TC3282 :
    cutWeight [{ u := 0, v := 1, w := 3 }, { u := 1, v := 2, w := 5 }] (fun i => i == 0) = 3 := by
  decide

end CuratedFormal10Batch756D4D6.Domain6
