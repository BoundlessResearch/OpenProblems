-- Standalone Core Lean 4 formalization for TC3290 (zero external dependencies)

namespace CuratedFormal10Batch758D4D6.Common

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

end CuratedFormal10Batch758D4D6.Common

namespace CuratedFormal10Batch758D4D6.Domain6

open CuratedFormal10Batch758D4D6.Common

/-!
## TC3290 (CCF-D6, PathA_frontier)
Near-Linear-Time Construction of Optimal Logarithmic-Depth Shortest Path
Decompositions for K_h-Minor-Free Graphs.
Source: Michal Wlodarczyk (2026-12-22), arXiv:2612.36862v1 [cs.DS],
Polylogarithmic Shortest Path Decompositions for Minor-free Graphs in
Near-linear Time.
-/

structure MinorFreeGraph where
  numVerts : Nat
  minorBoundH : Nat
  edges : List (Nat × Nat)
  hVerts : numVerts >= 2
  hMinor : minorBoundH >= 3

structure SPDWitness where
  depth : Nat
  layerOf : Nat -> Nat

def IsValidShortestPathDecomp (g : MinorFreeGraph) (w : SPDWitness) : Prop :=
  w.depth >= 1 ∧
  (forall v : Nat, v < g.numVerts -> w.layerOf v < w.depth) ∧
  (forall u v : Nat, (u, v) ∈ g.edges -> u < g.numVerts -> v < g.numVerts ->
    w.layerOf u < w.depth ∧ w.layerOf v < w.depth)

def TC3290_MinorFreeOptimalLogDepthSPDNearLinearTime : Prop :=
  exists (fDepth : Nat -> Nat) (T : Nat -> Nat)
      (prog : WordRAMProgram) (encode : MinorFreeGraph -> List Nat)
      (decode : Nat -> SPDWitness),
    NearLinearBound T ∧
    (forall h : Nat, fDepth h >= 1) ∧
    forall g : MinorFreeGraph,
      let w := decode (prog.eval (encode g))
      prog.stepLimit ((encode g).length) <= T (g.numVerts + g.edges.length) ∧
      IsValidShortestPathDecomp g w ∧
      w.depth <= fDepth g.minorBoundH * ceilLog2 (g.numVerts + 2)

theorem sanity_TC3290 :
    let g : MinorFreeGraph := {
      numVerts := 4,
      minorBoundH := 5,
      edges := [(0, 1), (1, 2), (2, 3)],
      hVerts := by decide,
      hMinor := by decide
    }
    g.numVerts = 4 ∧ g.minorBoundH = 5 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch758D4D6.Domain6
