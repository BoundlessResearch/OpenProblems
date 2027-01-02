-- Standalone Core Lean 4 formalization for TC3277 (zero external dependencies)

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

namespace CuratedFormal10Batch755D4D6.Domain6

open CuratedFormal10Batch755D4D6.Common

/-!
## TC3277 (CCF-D6, PathA_frontier)
Deterministic Logarithmic-Recourse Online Consensus Clustering Breaking the
Four-Thirds Approximation Barrier.
Source: Sk Ruhul Azgor, Diptarka Chakraborty, Kushagra Chatterjee, Debarati Das,
Tien-Long Nguyen (2026-12-07), arXiv:2612.11343v1 [cs.DS],
Consensus Clustering: Online and Fully Dynamic.
-/

def pairDisagree (p1 p2 : Nat -> Nat) (u v : Nat) : Nat :=
  if (p1 u == p1 v) == (p2 u == p2 v) then 0 else 1

def totalPairDisagreements (n : Nat) (inputs : List (Nat -> Nat)) (cand : Nat -> Nat) : Nat :=
  let rec overInputs : List (Nat -> Nat) -> Nat
    | [] => 0
    | inp :: rest =>
        let rec overU : Nat -> Nat
          | 0 => 0
          | u + 1 =>
              let rec overV : Nat -> Nat
                | 0 => 0
                | v + 1 => (if v < u then pairDisagree inp cand v u else 0) + overV v
              overV u + overU u
        overU n + overInputs rest
  overInputs inputs

def labelChanges (t : Nat) (hist : Nat -> Nat -> Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | u + 1 => (if hist t u == hist (t + 1) u then 0 else 1) + go u
  go t

def TC3277_DetOnlineConsensusClusteringSub43 : Prop :=
  exists (c : Nat) (onlineAlg : Nat -> List (Nat -> Nat) -> Nat -> Nat -> Nat),
    c >= 1 ∧
    forall (n : Nat) (inputs : List (Nat -> Nat)),
      n >= 2 -> inputs.length >= 1 ->
      let hist := onlineAlg n inputs
      (forall t : Nat, t + 1 < n -> labelChanges t hist <= c * (ceilLog2 (n + 2) + 1)) ∧
      forall opt : Nat -> Nat,
        100 * totalPairDisagreements n inputs (hist n) <=
          130 * totalPairDisagreements n inputs opt

theorem sanity_TC3277 :
    totalPairDisagreements 3 [fun u => u / 2] (fun _ => 0) = 2 ∧
    totalPairDisagreements 3 [fun u => u / 2] (fun u => u / 2) = 0 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch755D4D6.Domain6
