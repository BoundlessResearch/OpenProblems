-- Standalone Core Lean 4 formalization for TC3242 (zero external dependencies)

namespace CuratedFormal10Batch746D4D6.Common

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

end CuratedFormal10Batch746D4D6.Common

namespace CuratedFormal10Batch746D4D6.Domain6

open CuratedFormal10Batch746D4D6.Common

-- ============================================================================
-- TC3242: Super-Linear Growth of Deterministic Two-Probe Implicit Membership
-- Source: Songhua He (Rutgers University, 2026-09-15), arXiv:2609.14032v2
-- ============================================================================

def IsValidSubset (m n : Nat) (S : List Nat) : Prop :=
  S.length = n ∧
  (forall v : Nat, containsNat S v = true -> v < m) ∧
  (dedupNat S).length = n

structure TwoProbeScheme (m n : Nat) where
  store : List Nat -> List Nat
  probe1 : Nat -> Nat
  probe2 : Nat -> Nat -> Nat
  decideQuery : Nat -> Nat -> Nat -> Bool
  hStoreLen : forall S : List Nat, IsValidSubset m n S -> (store S).length = n
  hStoreMem : forall (S : List Nat) (v : Nat),
    IsValidSubset m n S -> containsNat (store S) v = containsNat S v
  hProbe1 : forall x : Nat, x < m -> probe1 x < n
  hProbe2 : forall (x v : Nat), x < m -> probe2 x v < n
  hCorrect : forall (S : List Nat) (x : Nat),
    IsValidSubset m n S ->
    x < m ->
    let T := store S
    let v1 := getAtNat T (probe1 x)
    let v2 := getAtNat T (probe2 x v1)
    decideQuery x v1 v2 = containsNat S x

def HasTwoProbeScheme (m n : Nat) : Prop :=
  Nonempty (TwoProbeScheme m n)

def TC3242_TwoProbeImplicitMembershipSuperlinear : Prop :=
  forall c : Nat, c >= 1 ->
    exists n m : Nat, n >= 2 ∧ m > c * n ∧ HasTwoProbeScheme m n

theorem sanity_TC3242 : HasTwoProbeScheme 2 2 := by
  refine ⟨{
    store := fun S => S,
    probe1 := fun _ => 0,
    probe2 := fun _ _ => 1,
    decideQuery := fun x v1 v2 => (v1 == x) || (v2 == x),
    hStoreLen := fun _ hS => hS.1,
    hStoreMem := fun _ _ _ => rfl,
    hProbe1 := fun _ _ => by decide,
    hProbe2 := fun _ _ _ => by decide,
    hCorrect := fun S x hS _ => by
      rcases hS with ⟨hLen, _, _⟩
      match S, hLen with
      | [a, b], _ =>
          cases h1 : (a == x) <;> cases h2 : (b == x) <;> simp [getAtNat, containsNat, h1, h2]
  }⟩

end CuratedFormal10Batch746D4D6.Domain6
