-- Standalone Core Lean 4 formalization for TC3274 (zero external dependencies)

namespace CuratedFormal10Batch754D4D6.Common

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

end CuratedFormal10Batch754D4D6.Common

namespace CuratedFormal10Batch754D4D6.Domain6

open CuratedFormal10Batch754D4D6.Common

/-!
## TC3274 (CCF-D6, PathA_frontier)
Polynomial-Time Nash Equilibrium Data Pricing for Heterogeneous Leontief Buyers
Across Multiple Sellers.
Source: Pooja Kulkarni, Parnian Shahkar, Ruta Mehta (2026-12-23),
arXiv:2612.38478v1 [cs.GT], How to Price Data: A Market Equilibrium Based Approach.
-/

structure DataMarketInstance where
  numBuyers : Nat
  numSellers : Nat
  budget : Nat -> Nat
  leontiefReq : Nat -> Nat -> Nat
  hBuyers : numBuyers >= 1
  hSellers : numSellers >= 1

def buyerTotalPrice (m : Nat) (prices : Nat -> Nat) (req : Nat -> Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | s + 1 => prices s * req s + go s
  go m

def sellerRevenue (inst : DataMarketInstance) (prices : Nat -> Nat) (s : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | i + 1 =>
        let unitCost := buyerTotalPrice inst.numSellers prices (inst.leontiefReq i)
        let units := if unitCost == 0 then 0 else inst.budget i / unitCost
        units * prices s * inst.leontiefReq i s + go i
  go inst.numBuyers

def IsDataPricingNashEq (inst : DataMarketInstance) (prices : Nat -> Nat) : Prop :=
  (forall s : Nat, s < inst.numSellers -> prices s >= 1) ∧
  forall s : Nat, s < inst.numSellers ->
    forall altPrice : Nat, altPrice >= 1 ->
      sellerRevenue inst prices s >=
        sellerRevenue inst (fun t => if t == s then altPrice else prices t) s

def TC3274_HeterogeneousLeontiefDataPricingPolyTime : Prop :=
  exists (dec : TotalHaltingDecider) (T : Nat -> Nat) (encode : DataMarketInstance -> List Nat),
    PolyTimeBound T ∧
    (forall inst : DataMarketInstance,
      dec.steps (encode inst) <= T ((encode inst).length) ∧
      (dec.decide (encode inst) = true <-> exists prices : Nat -> Nat, IsDataPricingNashEq inst prices))

theorem sanity_TC3274 :
    buyerTotalPrice 2 (fun s => s + 1) (fun _ => 2) = 6 := by
  decide

end CuratedFormal10Batch754D4D6.Domain6
