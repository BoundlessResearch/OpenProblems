-- Standalone Core Lean 4 formalization for SE2179 (zero external dependencies)

namespace CuratedFormal10Batch750D4D6.Common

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

end CuratedFormal10Batch750D4D6.Common

namespace CuratedFormal10Batch750D4D6.Domain4

open CuratedFormal10Batch750D4D6.Common

-- ============================================================================
-- SE2179: Polarized Maximal-Contract and Minimal-Invariant Horn Synthesis
-- Source: Kurashige, Lehmann, Jhala (2026-12-22), arXiv:2612.36265v1 [cs.PL]
-- ============================================================================

structure HornClause where
  bodyVars : List Nat
  headVar : Nat
  deriving DecidableEq

structure PolarizedHornInstance where
  numInternal : Nat
  numContract : Nat
  clauses : List HornClause
  minContractWeight : Nat
  hInternal : numInternal >= 1
  hContract : numContract >= 1
  encoding : List Nat
  hEnc : encoding.length >= 1

def evalClause (assign : Nat -> Bool) (cl : HornClause) : Bool :=
  let bodyTrue := cl.bodyVars.all assign
  if bodyTrue then assign cl.headVar else true

def countTrueRange : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | k + 1, f => (if f k then 1 else 0) + countTrueRange k f

def IsPolarizedMaxMinSolution (inst : PolarizedHornInstance) (assign : Nat -> Bool) : Prop :=
  (forall cl : HornClause, cl ∈ inst.clauses -> evalClause assign cl = true) ∧
  countTrueRange inst.numContract (fun i => assign (inst.numInternal + i)) >= inst.minContractWeight

def SE2179_PolarizedHornContractMaxMinPolyTime : Prop :=
  exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall inst : PolarizedHornInstance,
      let enc := inst.numInternal :: inst.numContract :: inst.minContractWeight :: inst.encoding
      D.steps enc <= T enc.length ∧
      (D.decide enc = true <-> exists assign : Nat -> Bool, IsPolarizedMaxMinSolution inst assign))

theorem sanity_SE2179 :
    let cl : HornClause := ⟨[0], 1⟩
    let assign : Nat -> Bool := fun v => v == 0 || v == 1
    evalClause assign cl = true ∧ countTrueRange 2 assign = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch750D4D6.Domain4
