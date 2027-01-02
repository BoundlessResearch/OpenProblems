-- Standalone Core Lean 4 formalization for DB2194 (zero external dependencies)

namespace CuratedFormal10Batch758D4D6.Common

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

end CuratedFormal10Batch758D4D6.Common

namespace CuratedFormal10Batch758D4D6.Domain5

open CuratedFormal10Batch758D4D6.Common

/-!
## DB2194 (CCF-D5, PathA_frontier)
Polynomial-Time Optimal Static Seed-Set Selection Maximizing Worst-Case
Ephemeral Recall under Posting-List Size Budgets.
Source: Joseph Zhu, Nicholas Yang, Hongxi Jin, Haoteng Yin, Hui Miao
(2026-11-30), arXiv:2612.00284v1 [cs.IR], Approximate Reverse Indexing for
Ephemeral Content Retrieval.
-/

structure AriSeedInstance where
  numCandidates : Nat
  numStreams : Nat
  seedBudget : Nat
  postingBudget : Nat
  matchGain : List (Nat × Nat × Nat)
  hCand : numCandidates >= 1
  hStreams : numStreams >= 1
  hSeedBudget : seedBudget >= 1
  hPostBudget : postingBudget >= 1

def memNat : List Nat -> Nat -> Bool
  | [], _ => false
  | x :: xs, v => (x == v) || memNat xs v

def seedStreamGain (gains : List (Nat × Nat × Nat)) (seeds : List Nat) (streamId : Nat) : Nat :=
  match gains with
  | [] => 0
  | (s, d, w) :: rest =>
      (if d == streamId && memNat seeds s then w else 0) + seedStreamGain rest seeds streamId

def IsValidSeedSelection (inst : AriSeedInstance) (seeds : List Nat) (minRecall : Nat) : Prop :=
  seeds.length <= inst.seedBudget ∧
  (forall s : Nat, s ∈ seeds -> s < inst.numCandidates) ∧
  (forall streamId : Nat, streamId < inst.numStreams ->
    seedStreamGain inst.matchGain seeds streamId >= minRecall ∧
    (inst.matchGain.filter (fun e => e.2.1 == streamId && memNat seeds e.1)).length <= inst.postingBudget)

def DB2194_ApproxReverseIndexOptimalSeedSelectionPolyTime : Prop :=
  exists (prog : WordRAMProgram) (T : Nat -> Nat)
      (encode : AriSeedInstance -> List Nat),
    PolyTimeBound T ∧
    forall inst : AriSeedInstance,
      prog.stepLimit ((encode inst).length) <= T ((encode inst).length) ∧
      let bestRecall := prog.eval (encode inst)
      (exists seedsOpt : List Nat, IsValidSeedSelection inst seedsOpt bestRecall) ∧
      (forall (seeds : List Nat) (r : Nat),
        IsValidSeedSelection inst seeds r -> r <= bestRecall)

theorem sanity_DB2194 :
    seedStreamGain [(0, 0, 4), (1, 0, 3), (0, 1, 5)] [0] 0 = 4 ∧
    seedStreamGain [(0, 0, 4), (1, 0, 3), (0, 1, 5)] [0, 1] 0 = 7 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch758D4D6.Domain5
