-- Standalone Core Lean 4 formalization for SE2181 (zero external dependencies)

namespace CuratedFormal10Batch751D4D6.Common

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

end CuratedFormal10Batch751D4D6.Common

namespace CuratedFormal10Batch751D4D6.Domain4

open CuratedFormal10Batch751D4D6.Common

-- ============================================================================
-- SE2181: Sound and Complete Fixpoint Retention Verification for CP Solvers
-- Source: Demirovic et al. (2026-12-23), arXiv:2612.38733v1 [cs.LO; cs.PL]
-- ============================================================================

structure CPConstraintInstance where
  numVars : Nat
  domainUpper : Nat
  hVars : numVars >= 1
  hDom : domainUpper >= 1
  allowed : List Nat -> Bool
  candidateDomains : Nat -> List Nat
  encoding : List Nat
  hEnc : encoding.length >= 1

def inDomains (doms : Nat -> List Nat) (assign : List Nat) : Bool :=
  let rec go : Nat -> List Nat -> Bool
    | _, [] => true
    | idx, v :: rest => containsNat (doms idx) v && go (idx + 1) rest
  go 0 assign

def IsRetentionCompleteFixpoint (inst : CPConstraintInstance) : Prop :=
  forall (vIdx val : Nat),
    vIdx < inst.numVars ->
    containsNat (inst.candidateDomains vIdx) val = true ->
    exists assign : List Nat,
      assign.length = inst.numVars ∧
      inDomains inst.candidateDomains assign = true ∧
      getAtNat assign vIdx = val ∧
      inst.allowed assign = true

def SE2181_PolyTimeGlobalConstraintRetentionCheck : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : CPConstraintInstance,
      let enc := inst.numVars :: inst.domainUpper :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> IsRetentionCompleteFixpoint inst))

theorem sanity_SE2181 :
    let doms : Nat -> List Nat := fun _ => [0, 1]
    inDomains doms [0, 1] = true ∧ inDomains doms [0, 2] = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch751D4D6.Domain4
