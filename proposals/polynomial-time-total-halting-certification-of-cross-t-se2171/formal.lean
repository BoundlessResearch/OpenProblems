-- Standalone Core Lean 4 formalization for SE2171 (zero external dependencies)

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

namespace CuratedFormal10Batch746D4D6.Domain4

open CuratedFormal10Batch746D4D6.Common

-- ============================================================================
-- SE2171: Cross-Tool Coding-Agent Instruction Conflict Certifier
-- Source: Aditi Patodiya (2026-11-30), arXiv:2612.00485v1 [cs.SE]
-- ============================================================================

inductive InstrModality where
  | must
  | mustNot
  | should
  | prefer
  deriving DecidableEq, Repr

structure ScopePattern where
  pathPrefix : Nat
  toolMask : Nat
  hMask : toolMask >= 1

structure InstructionAtom where
  modality : InstrModality
  subject : Nat
  actionVal : Nat
  scope : ScopePattern

def scopesOverlap (s1 s2 : ScopePattern) : Bool :=
  let pathMatch := (s1.pathPrefix == 0) || (s2.pathPrefix == 0) || (s1.pathPrefix == s2.pathPrefix)
  let toolMatch := (Nat.land s1.toolMask s2.toolMask) != 0
  pathMatch && toolMatch

def atomsConflict (a1 a2 : InstructionAtom) : Bool :=
  if (a1.subject == a2.subject) && scopesOverlap a1.scope a2.scope then
    match a1.modality, a2.modality with
    | InstrModality.must, InstrModality.mustNot => a1.actionVal == a2.actionVal
    | InstrModality.mustNot, InstrModality.must => a1.actionVal == a2.actionVal
    | InstrModality.must, InstrModality.must => a1.actionVal != a2.actionVal
    | _, _ => false
  else
    false

def atomConflictsWithList (a : InstructionAtom) : List InstructionAtom -> Bool
  | [] => false
  | b :: bs => atomsConflict a b || atomConflictsWithList a bs

def filePairConflicts : List InstructionAtom -> List InstructionAtom -> Bool
  | [], _ => false
  | a :: as, f2 => atomConflictsWithList a f2 || filePairConflicts as f2

def modalityCode : InstrModality -> Nat
  | InstrModality.must => 0
  | InstrModality.mustNot => 1
  | InstrModality.should => 2
  | InstrModality.prefer => 3

def encodeAtom (a : InstructionAtom) : List Nat :=
  [modalityCode a.modality, a.subject, a.actionVal, a.scope.pathPrefix, a.scope.toolMask]

def encodeAtomList : List InstructionAtom -> List Nat
  | [] => []
  | a :: as => encodeAtom a ++ encodeAtomList as

def encodeFilePair (f1 f2 : List InstructionAtom) : List Nat :=
  [f1.length, f2.length] ++ encodeAtomList f1 ++ encodeAtomList f2

def SE2171_CrossToolInstructionConflictCertifier : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (f1 f2 : List InstructionAtom),
      f1.length >= 1 ->
      f2.length >= 1 ->
      let enc := encodeFilePair f1 f2
      D.steps enc <= T enc.length ∧
      D.decide enc = filePairConflicts f1 f2)

theorem sanity_SE2171 :
    let scRoot : ScopePattern := ⟨0, 3, by decide⟩
    let scToolA : ScopePattern := ⟨1, 1, by decide⟩
    let scToolB : ScopePattern := ⟨2, 2, by decide⟩
    let aMust : InstructionAtom := ⟨InstrModality.must, 7, 1, scRoot⟩
    let aForbid : InstructionAtom := ⟨InstrModality.mustNot, 7, 1, scToolA⟩
    let aDisjoint : InstructionAtom := ⟨InstrModality.mustNot, 7, 1, scToolB⟩
    filePairConflicts [aMust] [aForbid] = true ∧
    filePairConflicts [aForbid] [aDisjoint] = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch746D4D6.Domain4
