-- Standalone Core Lean 4 formalization for SE2173 (zero external dependencies)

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

namespace CuratedFormal10Batch747D4D6.Domain4

open CuratedFormal10Batch747D4D6.Common

-- ============================================================================
-- SE2173: Safe Continuation Contract Certifier Under Observational Ambiguity
-- Source: Zihao Wang (2026-12-01), arXiv:2612.02524v1 [cs.SE]
-- ============================================================================

structure HistoryEntry where
  historyId : Nat
  obsTag : Nat
  safeActions : List Nat

def listHasCommonNat : List Nat -> List Nat -> Bool
  | [], _ => false
  | x :: xs, ys => containsNat ys x || listHasCommonNat xs ys

def pairSeparable (h1 h2 : HistoryEntry) : Bool :=
  if h1.obsTag == h2.obsTag then
    listHasCommonNat h1.safeActions h2.safeActions
  else
    true

def entrySeparableWithList (h : HistoryEntry) : List HistoryEntry -> Bool
  | [] => true
  | x :: xs => pairSeparable h x && entrySeparableWithList h xs

def contractPreservesSafeContinuation : List HistoryEntry -> Bool
  | [] => true
  | h :: hs => entrySeparableWithList h hs && contractPreservesSafeContinuation hs

def encodeHistoryEntry (h : HistoryEntry) : List Nat :=
  [h.historyId, h.obsTag, h.safeActions.length] ++ h.safeActions

def encodeContract : List HistoryEntry -> List Nat
  | [] => []
  | h :: hs => encodeHistoryEntry h ++ encodeContract hs

def SE2173_SafeContinuationContractCertifier : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (entries : List HistoryEntry),
      entries.length >= 2 ->
      let enc := entries.length :: encodeContract entries
      D.steps enc <= T enc.length ∧
      D.decide enc = contractPreservesSafeContinuation entries)

theorem sanity_SE2173 :
    let hCommitted : HistoryEntry := ⟨1, 42, [0, 2]⟩
    let hAborted : HistoryEntry := ⟨2, 42, [1]⟩
    let hResolved : HistoryEntry := ⟨3, 42, [0, 1]⟩
    contractPreservesSafeContinuation [hCommitted, hAborted] = false ∧
    contractPreservesSafeContinuation [hCommitted, hResolved] = true := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch747D4D6.Domain4
