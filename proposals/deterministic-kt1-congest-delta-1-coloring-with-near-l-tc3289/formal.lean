-- Standalone Core Lean 4 formalization for TC3289 (zero external dependencies)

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
## TC3289 (CCF-D6, PathA_frontier)
Deterministic KT1 CONGEST (Delta+1)-Coloring with Near-Linear Total
Communication Bits in Polylogarithmic Rounds.
Source: Magnus M. Halldorsson, Amirhossein Janfaza (2026-12-22),
arXiv:2612.37184v1 [cs.DS], Fast Distributed (Delta+1)-Coloring with
Near-Linear Total Communication.
-/

structure KT1GraphInstance where
  numVerts : Nat
  maxDeg : Nat
  edges : List (Nat × Nat)
  hVerts : numVerts >= 2
  hDeg : maxDeg >= 1

def IsValidDeltaPlusOneColoring (g : KT1GraphInstance) (col : Nat -> Nat) : Prop :=
  (forall v : Nat, v < g.numVerts -> col v <= g.maxDeg) ∧
  (forall u v : Nat, (u, v) ∈ g.edges -> u != v -> col u != col v)

def TC3289_DetKT1CongestNearLinearBitsDeltaPlusOneColoring : Prop :=
  exists (c k : Nat) (totalBits : KT1GraphInstance -> Nat)
      (rounds : KT1GraphInstance -> Nat)
      (detColoring : KT1GraphInstance -> Nat -> Nat),
    c >= 1 ∧ k >= 1 ∧
    forall g : KT1GraphInstance,
      let lg := ceilLog2 (g.numVerts + 2)
      rounds g <= c * (lg ^ k) ∧
      totalBits g <= c * g.numVerts * (lg ^ k) ∧
      IsValidDeltaPlusOneColoring g (detColoring g)

theorem sanity_TC3289 :
    let g : KT1GraphInstance := {
      numVerts := 3,
      maxDeg := 2,
      edges := [(0, 1), (1, 2), (0, 2)],
      hVerts := by decide,
      hDeg := by decide
    }
    g.edges.length = 3 ∧ g.maxDeg = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch758D4D6.Domain6
