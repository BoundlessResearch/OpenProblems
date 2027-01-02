-- Standalone Core Lean 4 formalization for DB2176 (zero external dependencies)

namespace CuratedFormal10Batch749D4D6.Common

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

end CuratedFormal10Batch749D4D6.Common

namespace CuratedFormal10Batch749D4D6.Domain5

open CuratedFormal10Batch749D4D6.Common

-- ============================================================================
-- DB2176: Optimal Centroid Codebook Selection for Progressive MaxSim Pruning
-- Source: Zeng et al. (2026-12-01), arXiv:2612.00706v1 [cs.IR; cs.DB]
-- ============================================================================

def dotNat : List Nat -> List Nat -> Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotNat xs ys

def maxDotToDoc (qTok : List Nat) : List (List Nat) -> Nat
  | [] => 0
  | dTok :: rest =>
      let cur := dotNat qTok dTok
      let rem := maxDotToDoc qTok rest
      if cur >= rem then cur else rem

def maxSimScore : List (List Nat) -> List (List Nat) -> Nat
  | [], _ => 0
  | qTok :: qs, doc => maxDotToDoc qTok doc + maxSimScore qs doc

structure MaxSimQuantInstance where
  queries : List (List (List Nat))
  docs : List (List (List Nat))
  numCentroids : Nat
  errorBudget : Nat
  hQueries : queries.length >= 1
  hDocs : docs.length >= 1
  hCentroids : numCentroids >= 1
  encoding : List Nat
  hEnc : encoding.length >= 1

def HasBoundedErrorCodebook (inst : MaxSimQuantInstance) : Prop :=
  exists (centroids : List (List Nat)) (assign : List Nat -> Nat),
    centroids.length = inst.numCentroids ∧
    forall (q : List (List Nat)) (d : List (List Nat)),
      q ∈ inst.queries ->
      d ∈ inst.docs ->
      let qApproxDoc := d.map (fun tok =>
        match centroids[assign tok]? with
        | some c => c
        | none => tok)
      absDiff (maxSimScore q d) (maxSimScore q qApproxDoc) <= inst.errorBudget

def DB2176_OptimalMaxSimQuantizationCodebook : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : MaxSimQuantInstance,
      let enc := inst.numCentroids :: inst.errorBudget :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> HasBoundedErrorCodebook inst))

theorem sanity_DB2176 :
    let q : List (List Nat) := [[1, 2], [2, 1]]
    let d : List (List Nat) := [[2, 0], [1, 3]]
    dotNat [1, 2] [1, 3] = 7 ∧ maxSimScore q d = 12 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch749D4D6.Domain5
