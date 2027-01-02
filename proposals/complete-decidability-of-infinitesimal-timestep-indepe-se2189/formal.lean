-- Standalone Core Lean 4 formalization for SE2189 (zero external dependencies)

namespace CuratedFormal10Batch755D4D6.Common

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

end CuratedFormal10Batch755D4D6.Common

namespace CuratedFormal10Batch755D4D6.Domain4

open CuratedFormal10Batch755D4D6.Common

/-!
## SE2189 (CCF-D4, PathA_frontier)
Complete Decidability of Infinitesimal-Timestep Independence for Linear-Guard
Continuous-Time While Programs.
Source: Kei Imada, Kazuki Watanabe, Kohei Suenaga, Justin Hsu (2026-12-07),
arXiv:2612.12153v1 [cs.LO], A Nonstandard Temporal Logic for Continuous-Time
Verification.
-/

structure LinearWhileDtProg where
  numVars : Nat
  guardCoeffs : List Int
  guardBound : Int
  driftCoeffs : List (List Int)
  hVars : numVars >= 1

def linDot : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + linDot as bs

def eulerStepScaled (prog : LinearWhileDtProg) (invDt : Nat) (state : List Int) : List Int :=
  let rec applyRows : List (List Int) -> List Int -> List Int
    | [], _ => []
    | row :: rows, s :: ss =>
        (s * Int.ofNat invDt + linDot row state) :: applyRows rows ss
    | _, [] => []
  applyRows prog.driftCoeffs state

def IsTimestepIndependent (prog : LinearWhileDtProg) : Prop :=
  forall (init : List Int) (horizon : Nat),
    init.length = prog.numVars ->
    horizon >= 1 ->
    exists limitState : List Int,
      limitState.length = prog.numVars ∧
      forall eps : Nat, eps >= 1 ->
        exists N0 : Nat, N0 >= 1 ∧
          forall invDt : Nat, invDt >= N0 ->
            let stepped := eulerStepScaled prog invDt init
            stepped.length = prog.numVars ∧
            Int.natAbs (linDot prog.guardCoeffs stepped - linDot prog.guardCoeffs limitState * Int.ofNat invDt) * eps <= invDt

def SE2189_WhileDtTimestepIndependenceDecidable : Prop :=
  exists (dec : TotalHaltingDecider) (encode : LinearWhileDtProg -> List Nat),
    forall prog : LinearWhileDtProg,
      dec.decide (encode prog) = true <-> IsTimestepIndependent prog

theorem sanity_SE2189 :
    let prog : LinearWhileDtProg := {
      numVars := 2,
      guardCoeffs := [1, -1],
      guardBound := 0,
      driftCoeffs := [[1, 0], [0, 2]],
      hVars := by decide
    }
    eulerStepScaled prog 10 [3, 4] = [33, 48] := by
  decide

end CuratedFormal10Batch755D4D6.Domain4
