-- Standalone Core Lean 4 formalization for TC3246 (zero external dependencies)

namespace CuratedFormal10Batch747D4D6.Common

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

end CuratedFormal10Batch747D4D6.Common

namespace CuratedFormal10Batch747D4D6.Domain6

open CuratedFormal10Batch747D4D6.Common

-- ============================================================================
-- TC3246: Dimension-Free Logarithmic-Loss Randomized Query Composition
-- Source: Pednekar and Podder (2026-11-05), arXiv:2611.08574v1 [cs.CC]
-- ============================================================================

inductive DetDecisionTree where
  | leaf (out : Bool)
  | branch (coord : Nat) (lo hi : DetDecisionTree)
  deriving DecidableEq, Repr

def evalDetTree : DetDecisionTree -> List Bool -> Bool
  | DetDecisionTree.leaf b, _ => b
  | DetDecisionTree.branch idx lo hi, x =>
      if getAtBool x idx then evalDetTree hi x else evalDetTree lo x

def treeDepth : DetDecisionTree -> Nat
  | DetDecisionTree.leaf _ => 0
  | DetDecisionTree.branch _ lo hi =>
      let dl := treeDepth lo
      let dh := treeDepth hi
      1 + (if dl >= dh then dl else dh)

structure RandDecisionTree where
  trees : List DetDecisionTree
  weights : List Nat
  hLen : trees.length = weights.length
  hNonEmpty : sumListNat weights >= 1

def maxTreeDepth : List DetDecisionTree -> Nat
  | [] => 0
  | t :: ts =>
      let d := treeDepth t
      let m := maxTreeDepth ts
      if d >= m then d else m

def randTreeWorstQueries (R : RandDecisionTree) : Nat :=
  maxTreeDepth R.trees

def correctWeightAux : List DetDecisionTree -> List Nat -> List Bool -> Bool -> Nat
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | t :: ts, w :: ws, x, target =>
      (if evalDetTree t x == target then w else 0) + correctWeightAux ts ws x target

def ComputesWithOneThirdErr (R : RandDecisionTree) (n : Nat) (f : List Bool -> Bool) : Prop :=
  let totalW := sumListNat R.weights
  forall x : List Bool,
    x.length = n ->
    3 * correctWeightAux R.trees R.weights x (f x) >= 2 * totalW

def chunkBools : Nat -> Nat -> List Bool -> List (List Bool)
  | 0, _, _ => []
  | k + 1, m, xs => xs.take m :: chunkBools k m (xs.drop m)

def blockCompose (n m : Nat) (f g : List Bool -> Bool) (x : List Bool) : Bool :=
  f ((chunkBools n m x).map g)

def IsNonConstantBoolFn (n : Nat) (f : List Bool -> Bool) : Prop :=
  exists x y : List Bool, x.length = n ∧ y.length = n ∧ f x != f y

def TC3246_TightLogRFCompositionLowerBound : Prop :=
  exists c : Nat, c >= 1 ∧
    forall (n m rf rg : Nat) (f g : List Bool -> Bool),
      n >= 1 ->
      m >= 1 ->
      IsNonConstantBoolFn n f ->
      IsNonConstantBoolFn m g ->
      (forall Rf : RandDecisionTree, ComputesWithOneThirdErr Rf n f -> randTreeWorstQueries Rf >= rf) ->
      (forall Rg : RandDecisionTree, ComputesWithOneThirdErr Rg m g -> randTreeWorstQueries Rg >= rg) ->
      forall Rc : RandDecisionTree,
        ComputesWithOneThirdErr Rc (n * m) (blockCompose n m f g) ->
        c * randTreeWorstQueries Rc * (ceilLog2 (rf + 2) + 1) >= rf * rg

theorem sanity_TC3246 :
    let t0 : DetDecisionTree := DetDecisionTree.branch 0 (DetDecisionTree.leaf false) (DetDecisionTree.leaf true)
    treeDepth t0 = 1 ∧
    evalDetTree t0 [true] = true ∧
    evalDetTree t0 [false] = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch747D4D6.Domain6
