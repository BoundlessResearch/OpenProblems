-- Standalone Core Lean 4 formalization for TC3253 (zero external dependencies)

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

namespace CuratedFormal10Batch749D4D6.Domain6

open CuratedFormal10Batch749D4D6.Common

-- ============================================================================
-- TC3253: Deterministic Worst-Case Polylog Fully Dynamic Exact Global Min-Cut
-- Source: El-Hayek, Henzinger, Lolck, Zheng (2026-12-22), arXiv:2612.37916v1 [cs.DS]
-- ============================================================================

structure UndirectedEdge where
  u : Nat
  v : Nat
  deriving DecidableEq

def cutEdgesCount (edges : List UndirectedEdge) (side : Nat -> Bool) : Nat :=
  match edges with
  | [] => 0
  | e :: rest =>
      (if side e.u != side e.v then 1 else 0) + cutEdgesCount rest side

def IsNontrivialCut (n : Nat) (side : Nat -> Bool) : Prop :=
  (exists u : Nat, u < n ∧ side u = true) ∧
  (exists v : Nat, v < n ∧ side v = false)

def IsExactGlobalMinCut (n : Nat) (edges : List UndirectedEdge) (k : Nat) : Prop :=
  (exists side : Nat -> Bool, IsNontrivialCut n side ∧ cutEdgesCount edges side = k) ∧
  (forall side : Nat -> Bool, IsNontrivialCut n side -> k <= cutEdgesCount edges side)

structure DynamicMinCutAlg where
  queryAfterPrefix : Nat -> List (Bool × UndirectedEdge) -> Nat
  worstCaseUpdateSteps : Nat -> List (Bool × UndirectedEdge) -> Nat
  querySteps : Nat -> Nat
  hQueryConst : exists cQ : Nat, cQ >= 1 ∧ forall n : Nat, querySteps n <= cQ

def applyEdgeUpdates : List (Bool × UndirectedEdge) -> List UndirectedEdge
  | [] => []
  | (true, e) :: rest => e :: applyEdgeUpdates rest
  | (false, e) :: rest => (applyEdgeUpdates rest).filter (fun x => x != e)

def TC3253_DetPolylogFullyDynamicExactMinCut : Prop :=
  exists (A : DynamicMinCutAlg) (U : Nat -> Nat),
    PolyLogBound U ∧
    forall (n : Nat) (ops : List (Bool × UndirectedEdge)),
      n >= 2 ->
      A.worstCaseUpdateSteps n ops <= U n ∧
      IsExactGlobalMinCut n (applyEdgeUpdates ops) (A.queryAfterPrefix n ops)

theorem sanity_TC3253 :
    let edges : List UndirectedEdge := [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩]
    cutEdgesCount edges (fun v => v < 2) = 2 := by
  decide

end CuratedFormal10Batch749D4D6.Domain6
