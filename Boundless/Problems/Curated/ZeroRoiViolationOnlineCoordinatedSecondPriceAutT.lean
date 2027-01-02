-- Standalone Core Lean 4 formalization for TC3279 (zero external dependencies)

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
## TC3279 (CCF-D6, PathA_frontier)
Zero-ROI-Violation Online Coordinated Second-Price Auto-Bidding Achieving
Sublinear Shapley-Credit Welfare Regret.
Source: Xiaodong Liu, Yuan Guo, Yuanze Chen, Lihua Zhang, Jian Wu, Weiran Shen
(2026-12-08), arXiv:2612.12716v1 [cs.GT], Coordinated Bidding Mechanism for
Value Maximizers with Budget and ROI Constraints in Second Price Auctions.
-/

structure CoordAuctionSeq where
  numBuyers : Nat
  horizon : Nat
  budget : Nat -> Nat
  val : Nat -> Nat -> Nat
  extMaxBid : Nat -> Nat
  hBuyers : numBuyers >= 1
  hHorizon : horizon >= 1

def buyerSpent (seq : CoordAuctionSeq) (winner : Nat -> Nat) (pay : Nat -> Nat) (i : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | t + 1 => (if winner t == i then pay t else 0) + go t
  go seq.horizon

def buyerValue (seq : CoordAuctionSeq) (winner : Nat -> Nat) (i : Nat) : Nat :=
  let rec go : Nat -> Nat
    | 0 => 0
    | t + 1 => (if winner t == i then seq.val t i else 0) + go t
  go seq.horizon

def TC3279_ZeroROIViolationCoordinatedBidding : Prop :=
  exists (c : Nat) (mech : CoordAuctionSeq -> (Nat -> Nat) × (Nat -> Nat)),
    c >= 1 ∧
    forall seq : CoordAuctionSeq,
      let res := mech seq
      (forall i : Nat, i < seq.numBuyers ->
        buyerSpent seq res.1 res.2 i <= seq.budget i ∧
        buyerSpent seq res.1 res.2 i <= buyerValue seq res.1 i) ∧
      forall (optW : Nat -> Nat) (optP : Nat -> Nat),
        (forall i : Nat, i < seq.numBuyers ->
          buyerSpent seq optW optP i <= seq.budget i ∧
          buyerSpent seq optW optP i <= buyerValue seq optW i) ->
        let rec sumVal (w : Nat -> Nat) : Nat -> Nat
          | 0 => 0
          | i + 1 => buyerValue seq w i + sumVal w i
        sumVal res.1 seq.numBuyers + c * (ceilLog2 (seq.horizon + 2) + 1) * seq.numBuyers >=
          sumVal optW seq.numBuyers

theorem sanity_TC3279 :
    let seq : CoordAuctionSeq := {
      numBuyers := 2,
      horizon := 2,
      budget := fun _ => 10,
      val := fun _ i => (i + 1) * 4,
      extMaxBid := fun _ => 2,
      hBuyers := by decide,
      hHorizon := by decide
    }
    buyerValue seq (fun _ => 1) 1 = 16 ∧ buyerSpent seq (fun _ => 1) (fun _ => 3) 1 = 6 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch755D4D6.Domain6
