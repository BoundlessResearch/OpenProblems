-- Standalone Core Lean 4 formalization for DB2192 (zero external dependencies)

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

namespace CuratedFormal10Batch757D4D6.Domain5

open CuratedFormal10Batch757D4D6.Common

/-!
## DB2192 (CCF-D5, PathA_frontier)
Polynomial-Time Constant-Factor Approximation for Maximum Example-Guided
Conjunctive Query Synthesis Under Hard Constraints.
Source: Satpreet Makhija (2026-12-31), arXiv:2612.50075v1 [cs.PL],
Maximum Synthesis of Conjunctive Queries by Example-Guided Branch and Bound.
-/

structure CQAtom where
  rel : Nat
  v1 : Nat
  v2 : Nat

structure MaxEGSInstance where
  db : List (Nat × Nat × Nat)
  hardPos : List (Nat × Nat)
  hardNeg : List (Nat × Nat)
  softPos : List (Nat × Nat)
  maxAtoms : Nat
  hMaxAtoms : maxAtoms >= 1

def cqDerives (db : List (Nat × Nat × Nat)) (atoms : List CQAtom) (pair : Nat × Nat) : Prop :=
  exists val : Nat -> Nat,
    val 0 = pair.1 ∧ val 1 = pair.2 ∧
    forall a : CQAtom, a ∈ atoms -> (a.rel, val a.v1, val a.v2) ∈ db

def IsFeasibleCQ (inst : MaxEGSInstance) (atoms : List CQAtom) : Prop :=
  atoms.length <= inst.maxAtoms ∧
  (forall p : Nat × Nat, p ∈ inst.hardPos -> cqDerives inst.db atoms p) ∧
  (forall p : Nat × Nat, p ∈ inst.hardNeg -> ¬ cqDerives inst.db atoms p)

def softScoreBound (inst : MaxEGSInstance) (atoms : List CQAtom) (score : Nat) : Prop :=
  exists covered : List (Nat × Nat),
    covered.length = score ∧
    (forall p : Nat × Nat, p ∈ covered -> p ∈ inst.softPos ∧ cqDerives inst.db atoms p)

def DB2192_MaxEGSCQSynthesisConstApprox : Prop :=
  exists (alpha : Nat) (prog : WordRAMProgram) (T : Nat -> Nat)
      (encode : MaxEGSInstance -> List Nat) (decode : Nat -> List CQAtom),
    alpha >= 1 ∧ PolyTimeBound T ∧
    forall inst : MaxEGSInstance,
      (exists q0 : List CQAtom, IsFeasibleCQ inst q0) ->
      let qOut := decode (prog.eval (encode inst))
      prog.stepLimit ((encode inst).length) <= T ((encode inst).length) ∧
      IsFeasibleCQ inst qOut ∧
      forall (qOpt : List CQAtom) (sOpt : Nat),
        IsFeasibleCQ inst qOpt ->
        softScoreBound inst qOpt sOpt ->
        exists sOut : Nat, softScoreBound inst qOut sOut ∧ alpha * sOut >= sOpt

theorem sanity_DB2192 :
    let a : CQAtom := { rel := 1, v1 := 0, v2 := 1 }
    a.rel = 1 ∧ a.v2 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch757D4D6.Domain5
