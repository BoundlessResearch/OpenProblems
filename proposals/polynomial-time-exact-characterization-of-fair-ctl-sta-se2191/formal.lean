-- Standalone Core Lean 4 formalization for SE2191 (zero external dependencies)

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

namespace CuratedFormal10Batch756D4D6.Domain4

open CuratedFormal10Batch756D4D6.Common

/-!
## SE2191 (CCF-D4, PathA_frontier)
Polynomial-Time Exact Characterization of Fair CTL-Star-Preserving State Merging
in Explicit-State Model Checking.
Source: Scott Moeller, Bhaskar Krishnamachari (2026-12-30), arXiv:2612.47874v1 [cs.SE],
Stateright-TL: Expressive Temporal Model Checking of Real Software Across Programming Languages.
-/

structure FairKripke where
  numStates : Nat
  edges : List (Nat × Nat)
  label : Nat -> Nat
  fairSet : Nat -> Bool
  hStates : numStates >= 1

def IsFairPath (k : FairKripke) (path : Nat -> Nat) : Prop :=
  (forall t : Nat, path t < k.numStates ∧ (path t, path (t + 1)) ∈ k.edges) ∧
  (forall t : Nat, exists t2 : Nat, t2 >= t ∧ k.fairSet (path t2) = true)

def IsFairTraceEquivMerge (k : FairKripke) (merge : Nat -> Nat) : Prop :=
  (forall s : Nat, s < k.numStates -> k.label (merge s) = k.label s) ∧
  (forall s1 s2 : Nat, s1 < k.numStates -> s2 < k.numStates ->
    merge s1 = merge s2 ->
    forall path1 : Nat -> Nat, path1 0 = s1 -> IsFairPath k path1 ->
      exists path2 : Nat -> Nat, path2 0 = s2 ∧ IsFairPath k path2 ∧
        forall t : Nat, k.label (path2 t) = k.label (path1 t))

structure MergeCheckInstance where
  kripke : FairKripke
  merge : Nat -> Nat

def SE2191_FairCTLStarStateMergingPolyTime : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat) (encode : MergeCheckInstance -> List Nat),
    PolyTimeBound T ∧
    (forall inst : MergeCheckInstance,
      dec.steps (encode inst) <= T ((encode inst).length) ∧
      (dec.decide (encode inst) = true <-> IsFairTraceEquivMerge inst.kripke inst.merge))

theorem sanity_SE2191 :
    let k : FairKripke := {
      numStates := 2,
      edges := [(0, 1), (1, 0)],
      label := fun s => s % 2,
      fairSet := fun s => s == 1,
      hStates := by decide
    }
    k.label 0 = 0 ∧ k.fairSet 1 = true := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch756D4D6.Domain4
