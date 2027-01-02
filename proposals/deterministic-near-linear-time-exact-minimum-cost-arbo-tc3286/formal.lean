-- Standalone Core Lean 4 formalization for TC3286 (zero external dependencies)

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
## TC3286 (CCF-D6, PathA_frontier)
Deterministic Near-Linear-Time Exact Minimum-Cost Arborescence Packing in
Directed Graphs.
Source: Henry Fleischmann, Thatchaphol Saranurak, Benyu Wang, Zhaienhe Zhou
(2026-12-16), arXiv:2612.22926v2 [cs.DS], Exact (Min-Cost) Arborescence
Packing and Tree Packing in Almost-Linear Time.
-/

structure DirArc where
  src : Nat
  dst : Nat
  cost : Nat

structure ArbPackInstance where
  numVerts : Nat
  root : Nat
  k : Nat
  arcs : List DirArc
  hVerts : numVerts >= 2
  hRoot : root < numVerts
  hK : k >= 1

def sumArcCosts : List DirArc -> Nat
  | [] => 0
  | a :: as => a.cost + sumArcCosts as

def IsValidKArbPacking (inst : ArbPackInstance) (chosen : List DirArc) : Prop :=
  chosen.length = inst.k * (inst.numVerts - 1) ∧
  (forall a : DirArc, a ∈ chosen -> a ∈ inst.arcs) ∧
  (forall v : Nat, v < inst.numVerts -> v != inst.root ->
    (chosen.filter (fun a => a.dst == v)).length = inst.k)

def TC3286_DetNearLinearMinCostArbPacking : Prop :=
  exists (prog : WordRAMProgram) (T : Nat -> Nat) (encode : ArbPackInstance -> List Nat),
    NearLinearBound T ∧
    forall inst : ArbPackInstance,
      (exists p0 : List DirArc, IsValidKArbPacking inst p0) ->
      prog.stepLimit ((encode inst).length) <= T (inst.numVerts + inst.arcs.length) ∧
      exists pOpt : List DirArc,
        IsValidKArbPacking inst pOpt ∧
        sumArcCosts pOpt = prog.eval (encode inst) ∧
        forall other : List DirArc,
          IsValidKArbPacking inst other ->
          sumArcCosts pOpt <= sumArcCosts other

theorem sanity_TC3286 :
    sumArcCosts [{ src := 0, dst := 1, cost := 3 }, { src := 0, dst := 2, cost := 5 }] = 8 := by
  decide

end CuratedFormal10Batch757D4D6.Domain6
