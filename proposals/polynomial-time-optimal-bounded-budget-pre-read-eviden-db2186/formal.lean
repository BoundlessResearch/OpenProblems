-- Standalone Core Lean 4 formalization for DB2186 (zero external dependencies)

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

namespace CuratedFormal10Batch754D4D6.Domain5

open CuratedFormal10Batch754D4D6.Common

/-!
## DB2186 (CCF-D5, PathA_frontier)
Polynomial-Time Optimal Bounded-Budget Pre-Read Evidence-Set Selection Maximizing
Induced-Bridge Completeness.
Source: Xingyu Chen et al. (2026-12-06), arXiv:2612.09466v1 [cs.IR],
WikiSetRisk: Bounded Graph-Conditioned Evidence-Set Retrieval for LLM-Compiled Wikis.
-/

structure EvidenceGraphInstance where
  numPages : Nat
  edges : List (Nat × Nat)
  pageCost : Nat -> Nat
  readBudget : Nat
  targetSupport : Nat
  hPages : numPages >= 1
  hBudget : readBudget >= 1

def inducedEdgeSupport (sel : List Nat) (edges : List (Nat × Nat)) : Nat :=
  match edges with
  | [] => 0
  | (u, v) :: es =>
      (if containsNat sel u && containsNat sel v then 1 else 0) + inducedEdgeSupport sel es

def totalPageCost (cost : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | p :: ps => cost p + totalPageCost cost ps

def HasCompleteEvidenceSet (inst : EvidenceGraphInstance) : Prop :=
  exists sel : List Nat,
    (forall p : Nat, p ∈ sel -> p < inst.numPages) ∧
    dedupNat sel = sel ∧
    totalPageCost inst.pageCost sel <= inst.readBudget ∧
    inducedEdgeSupport sel inst.edges >= inst.targetSupport

def DB2186_OptimalBoundedBudgetEvidenceSetRetrieval : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat) (encode : EvidenceGraphInstance -> List Nat),
    PolyTimeBound T ∧
    (forall inst : EvidenceGraphInstance,
      dec.steps (encode inst) <= T ((encode inst).length) ∧
      (dec.decide (encode inst) = true <-> HasCompleteEvidenceSet inst))

theorem sanity_DB2186 :
    inducedEdgeSupport [0, 1, 2] [(0, 1), (1, 2), (2, 3)] = 2 ∧
    totalPageCost (fun p => p + 1) [0, 1, 2] = 6 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch754D4D6.Domain5
