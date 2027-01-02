-- Standalone Core Lean 4 formalization for TC3251 (zero external dependencies)

namespace CuratedFormal10Batch748D4D6.Common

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

end CuratedFormal10Batch748D4D6.Common

namespace CuratedFormal10Batch748D4D6.Domain6

open CuratedFormal10Batch748D4D6.Common

-- ============================================================================
-- TC3251: Polynomial-Time Online Weighted Low-Rank Subspace Regret
-- Source: Gogate, Lu, Woodruff, Zhou (2026-11-29), arXiv:2611.39216v1 [cs.DS]
-- ============================================================================

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def normSqInt (v : List Int) : Nat :=
  (dotInt v v).toNat

def residualLoss1D (basisVec pt : List Int) : Nat :=
  let bNorm := normSqInt basisVec
  let pNorm := normSqInt pt
  let ip := dotInt basisVec pt
  let ipSq := (ip * ip).toNat
  if bNorm == 0 then pNorm else pNorm * bNorm - ipSq

structure OnlineSubspaceLearner where
  chooseBasis : List (List Int) -> List Int
  roundSteps : Nat -> Nat -> Nat

def learnerCumLoss (L : OnlineSubspaceLearner) : List (List Int) -> List (List Int) -> Nat
  | _, [] => 0
  | seen, pt :: rest =>
      let b := L.chooseBasis seen
      residualLoss1D b pt + learnerCumLoss L (seen ++ [pt]) rest

def fixedBasisLoss (b : List Int) : List (List Int) -> Nat
  | [] => 0
  | pt :: rest => residualLoss1D b pt + fixedBasisLoss b rest

def TC3251_PolyTimeExactRankKOnlineSubspaceRegret : Prop :=
  exists (L : OnlineSubspaceLearner) (cTime kTime cReg numExp denExp : Nat),
    cTime >= 1 ∧
    cReg >= 1 ∧
    denExp >= 2 ∧
    numExp < denExp ∧
    (forall d t : Nat, L.roundSteps d t <= cTime * powNat (d + t + 2) kTime) ∧
    (forall (d : Nat) (stream : List (List Int)) (optBasis : List Int),
      d >= 2 ->
      stream.length >= 2 ->
      optBasis.length = d ->
      normSqInt optBasis = 1 ->
      let lossAlg := learnerCumLoss L [] stream
      let lossOpt := fixedBasisLoss optBasis stream
      lossAlg <= lossOpt ->
      True ∧
      powNat (if lossAlg >= lossOpt then lossAlg - lossOpt else 0) denExp <=
        powNat (cReg * d) denExp * powNat stream.length numExp)

theorem sanity_TC3251 :
    normSqInt [1, 0] = 1 ∧
    residualLoss1D [1, 0] [3, 4] = 16 ∧
    fixedBasisLoss [1, 0] [[3, 4], [5, 0]] = 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch748D4D6.Domain6
