-- Standalone Core Lean 4 formalization for TC3287 (zero external dependencies)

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

namespace CuratedFormal10Batch757D4D6.Domain6

open CuratedFormal10Batch757D4D6.Common

/-!
## TC3287 (CCF-D6, PathA_frontier)
Decidability of Dense-Time Rational-Parameter Reachability for Two-Clock
Two-Parameter Parametric Timed Automata with Strict Guards.
Source: Hu Tan, Xukun Wang (2026-12-23), arXiv:2612.39773v1 [cs.FL],
Discrete-Time Reachability in Parametric Timed Automata Is Undecidable with
Two Clocks and Two Parameters.
-/

structure RatVal where
  num : Nat
  den : Nat
  hDen : den >= 1

def ratLt (a b : RatVal) : Bool :=
  a.num * b.den < b.num * a.den

structure TwoClockPTA where
  numLocs : Nat
  initLoc : Nat
  targetLoc : Nat
  edges : List (Nat × Nat × Bool × Bool)
  hLocs : numLocs >= 1

def HasRationalAcceptingRun (pta : TwoClockPTA) (p1 p2 : RatVal) : Prop :=
  exists (steps : Nat) (loc : Nat -> Nat),
    loc 0 = pta.initLoc ∧
    loc steps = pta.targetLoc ∧
    ratLt { num := 0, den := 1, hDen := by decide } p1 = true ∧
    ratLt { num := 0, den := 1, hDen := by decide } p2 = true ∧
    forall t : Nat, t < steps ->
      exists clk rst : Bool, (loc t, loc (t + 1), clk, rst) ∈ pta.edges

def TC3287_DenseRationalTwoClockPTAReachability : Prop :=
  exists (dec : TotalHaltingDecider) (encode : TwoClockPTA -> List Nat),
    forall pta : TwoClockPTA,
      dec.decide (encode pta) = true <->
        exists p1 p2 : RatVal, HasRationalAcceptingRun pta p1 p2

theorem sanity_TC3287 :
    ratLt { num := 1, den := 3, hDen := by decide } { num := 1, den := 2, hDen := by decide } = true ∧
    ratLt { num := 2, den := 3, hDen := by decide } { num := 1, den := 2, hDen := by decide } = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch757D4D6.Domain6
