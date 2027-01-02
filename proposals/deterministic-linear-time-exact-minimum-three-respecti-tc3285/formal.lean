-- Standalone Core Lean 4 formalization for TC3285 (zero external dependencies)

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
## TC3285 (CCF-D6, PathA_frontier)
Deterministic Linear-Time Exact Minimum Three-Respecting Cut in Weighted
Undirected Graphs.
Source: Mu-Xia Sun (2026-12-24), arXiv:2612.41440v1 [cs.DS],
Near-Minimum Cuts and Minimum Cuts in Weighted Graphs: Structure and
Deterministic Linear-Time Algorithms.
-/

structure WEdge where
  u : Nat
  v : Nat
  w : Nat

structure ThreeRespectInstance where
  numVerts : Nat
  edges : List WEdge
  treeEdges : List (Nat × Nat)
  hVerts : numVerts >= 2

def cutWeightW (edges : List WEdge) (side : Nat -> Bool) : Nat :=
  match edges with
  | [] => 0
  | e :: es => (if side e.u != side e.v then e.w else 0) + cutWeightW es side

def treeCrossings (treeEdges : List (Nat × Nat)) (side : Nat -> Bool) : Nat :=
  match treeEdges with
  | [] => 0
  | (u, v) :: ts => (if side u != side v then 1 else 0) + treeCrossings ts side

def IsThreeRespectingCut (inst : ThreeRespectInstance) (side : Nat -> Bool) : Prop :=
  (exists a : Nat, a < inst.numVerts ∧ side a = true) ∧
  (exists b : Nat, b < inst.numVerts ∧ side b = false) ∧
  treeCrossings inst.treeEdges side >= 1 ∧
  treeCrossings inst.treeEdges side <= 3

def TC3285_DetLinearTimeMin3RespectingCut : Prop :=
  exists (c : Nat) (prog : WordRAMProgram) (encode : ThreeRespectInstance -> List Nat),
    c >= 1 ∧
    forall inst : ThreeRespectInstance,
      (exists s : Nat -> Bool, IsThreeRespectingCut inst s) ->
      prog.stepLimit ((encode inst).length) <= c * (inst.numVerts + inst.edges.length + 1) ∧
      (exists sOpt : Nat -> Bool,
        IsThreeRespectingCut inst sOpt ∧
        cutWeightW inst.edges sOpt = prog.eval (encode inst) ∧
        forall other : Nat -> Bool,
          IsThreeRespectingCut inst other ->
          cutWeightW inst.edges sOpt <= cutWeightW inst.edges other)

theorem sanity_TC3285 :
    treeCrossings [(0, 1), (1, 2), (2, 3)] (fun v => v <= 1) = 1 ∧
    cutWeightW [{ u := 0, v := 1, w := 4 }, { u := 1, v := 2, w := 7 }] (fun v => v <= 1) = 7 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch757D4D6.Domain6
