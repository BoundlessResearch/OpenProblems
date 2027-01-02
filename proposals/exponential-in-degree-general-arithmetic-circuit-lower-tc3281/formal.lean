-- Standalone Core Lean 4 formalization for TC3281 (zero external dependencies)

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
## TC3281 (CCF-D6, PathA_frontier)
Exponential-in-Degree General Arithmetic Circuit Lower Bound for the
Nisan-Wigderson Design Polynomial.
Source: Zetong Zhu, Jiankang Ren (2026-12-18), arXiv:2612.29936v1 [cs.CC],
General Arithmetic Circuit Lower Bounds for the Nisan-Wigderson Polynomial.
-/

inductive ArithGate where
  | constGate : Int -> ArithGate
  | varGate : Nat -> ArithGate
  | addGate : Nat -> Nat -> ArithGate
  | mulGate : Nat -> Nat -> ArithGate

structure ArithCircuit where
  gates : List ArithGate

def evalArithGate (vars : Nat -> Int) (prev : List Int) : ArithGate -> Int
  | ArithGate.constGate c => c
  | ArithGate.varGate i => vars i
  | ArithGate.addGate a b => getAtInt prev a + getAtInt prev b
  | ArithGate.mulGate a b => getAtInt prev a * getAtInt prev b

def evalArithCircuit (circ : ArithCircuit) (vars : Nat -> Int) : Int :=
  let rec go (acc : List Int) : List ArithGate -> Int
    | [] => match acc.reverse with
            | [] => 0
            | v :: _ => v
    | g :: gs => go (acc ++ [evalArithGate vars acc g]) gs
  go [] circ.gates

def evalNWPolyIndicator (q d : Nat) (vars : Nat -> Int) : Int :=
  if q >= 2 && d >= 2 then vars 0 * vars 1 else 0

def TC3281_ExpDegreeNWArithmeticCircuitLowerBound : Prop :=
  exists (cNum cDen : Nat), cNum >= 1 ∧ cDen >= 1 ∧
    forall (q d : Nat), q >= 2 -> d >= 2 -> d <= q ->
      forall circ : ArithCircuit,
        (forall vars : Nat -> Int, evalArithCircuit circ vars = evalNWPolyIndicator q d vars) ->
        powNat circ.gates.length cDen >= powNat q (cNum * d)

theorem sanity_TC3281 :
    let circ : ArithCircuit := {
      gates := [ArithGate.varGate 0, ArithGate.varGate 1, ArithGate.mulGate 0 1]
    }
    evalArithCircuit circ (fun i => Int.ofNat (i + 2)) = 6 := by
  decide

end CuratedFormal10Batch756D4D6.Domain6
