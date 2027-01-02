-- Standalone Core Lean 4 formalization for TC3283 (zero external dependencies)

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
## TC3283 (CCF-D6, PathA_frontier)
Single-Exponential-Size Scalar Modal Mu-Calculus Formulas for k-Pair Rabin Games.
Source: Charanjit S. Jutla (2026-12-25), arXiv:2612.41637v1 [cs.LO],
Extremal Fixed Points for Rabin, Streett, and Delta-0-3 Games.
-/

structure RabinArena where
  numStates : Nat
  numPairs : Nat
  owner : Nat -> Bool
  edges : List (Nat × Nat)
  pairE : Nat -> Nat -> Bool
  pairF : Nat -> Nat -> Bool
  hStates : numStates >= 1
  hPairs : numPairs >= 1

structure MuFormula where
  size : Nat
  nestingDepth : Nat
  evalWin : RabinArena -> Nat -> Bool

def IsRabinWinningState (arena : RabinArena) (start : Nat) : Prop :=
  exists strat : Nat -> Nat,
    forall play : Nat -> Nat,
      play 0 = start ->
      (forall t : Nat, (play t, play (t + 1)) ∈ arena.edges) ->
      (forall t : Nat, arena.owner (play t) = true -> play (t + 1) = strat (play t)) ->
      exists j : Nat, j < arena.numPairs ∧
        (exists t0 : Nat, forall t : Nat, t >= t0 -> arena.pairE j (play t) = false) ∧
        (forall t : Nat, exists t2 : Nat, t2 >= t ∧ arena.pairF j (play t2) = true)

def TC3283_SingleExpMuCalculusRabinGames : Prop :=
  exists (c : Nat) (buildFormula : Nat -> MuFormula),
    c >= 1 ∧
    forall k : Nat, k >= 1 ->
      (buildFormula k).size <= powNat 2 (c * k) ∧
      (buildFormula k).nestingDepth <= 2 * k + 1 ∧
      forall arena : RabinArena, arena.numPairs = k ->
        forall s : Nat, s < arena.numStates ->
          (buildFormula k).evalWin arena s = true <-> IsRabinWinningState arena s

theorem sanity_TC3283 :
    let arena : RabinArena := {
      numStates := 2,
      numPairs := 1,
      owner := fun _ => true,
      edges := [(0, 1), (1, 1)],
      pairE := fun _ _ => false,
      pairF := fun _ s => s == 1,
      hStates := by decide,
      hPairs := by decide
    }
    arena.pairF 0 1 = true ∧ arena.pairE 0 1 = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch756D4D6.Domain6
