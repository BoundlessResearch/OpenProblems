-- Standalone Core Lean 4 formalization for TC3241 (zero external dependencies)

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
-- TC3241: Super-Linear Wire Lower Bounds for Constant-Depth Sigmoid Circuits
-- Source: Li, Reichman, Williams, Wu (MIT & WPI, 2026-11-16), arXiv:2611.21910v1
-- ============================================================================

def clampInt (lo hi v : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

def scaledSigmoid (scale : Nat) (z : Int) : Int :=
  let s : Int := Int.ofNat scale
  clampInt 0 s ((z + 2 * s) / 4)

structure SigmoidGate where
  inIdx : List Nat
  weights : List Int
  bias : Int
  hLen : inIdx.length = weights.length

def weightedSum : List Int -> List Nat -> List Int -> Int
  | _, [], _ => 0
  | _, _, [] => 0
  | vals, i :: is, w :: ws =>
      w * getAtInt vals i + weightedSum vals is ws

def evalGate (scale : Nat) (vals : List Int) (g : SigmoidGate) : Int :=
  scaledSigmoid scale (weightedSum vals g.inIdx g.weights + g.bias)

def evalLayer (scale : Nat) (vals : List Int) : List SigmoidGate -> List Int
  | [] => []
  | g :: gs => evalGate scale vals g :: evalLayer scale vals gs

def evalLayers (scale : Nat) (vals : List Int) : List (List SigmoidGate) -> List Int
  | [] => vals
  | layer :: rest => evalLayers scale (evalLayer scale vals layer) rest

def boolsToScaledInts (scale : Nat) : List Bool -> List Int
  | [] => []
  | b :: bs => (if b then Int.ofNat scale else 0) :: boolsToScaledInts scale bs

structure LayeredSigmoidCircuit where
  numInputs : Nat
  depth : Nat
  scale : Nat
  layers : List (List SigmoidGate)
  hInputs : numInputs >= 1
  hDepth : depth >= 4
  hScale : scale >= 4
  hLayers : layers.length = depth

def layerWireCount : List SigmoidGate -> Nat
  | [] => 0
  | g :: gs => g.inIdx.length + layerWireCount gs

def circuitWireCountAux : List (List SigmoidGate) -> Nat
  | [] => 0
  | l :: ls => layerWireCount l + circuitWireCountAux ls

def circuitWireCount (C : LayeredSigmoidCircuit) : Nat :=
  circuitWireCountAux C.layers

def absIntToNat (z : Int) : Nat :=
  if z >= 0 then z.toNat else (-z).toNat

def gateMaxWeight (g : SigmoidGate) : Nat :=
  let rec maxList : List Int -> Nat
    | [] => 0
    | w :: ws =>
        let m := maxList ws
        let a := absIntToNat w
        if a >= m then a else m
  let bw := absIntToNat g.bias
  let mw := maxList g.weights
  if bw >= mw then bw else mw

def layerMaxWeight : List SigmoidGate -> Nat
  | [] => 0
  | g :: gs =>
      let m := layerMaxWeight gs
      let a := gateMaxWeight g
      if a >= m then a else m

def circuitMaxWeightAux : List (List SigmoidGate) -> Nat
  | [] => 0
  | l :: ls =>
      let m := circuitMaxWeightAux ls
      let a := layerMaxWeight l
      if a >= m then a else m

def circuitMaxWeight (C : LayeredSigmoidCircuit) : Nat :=
  circuitMaxWeightAux C.layers

def evalSigmoidCircuit (C : LayeredSigmoidCircuit) (x : List Bool) : Int :=
  getAtInt (evalLayers C.scale (boolsToScaledInts C.scale x) C.layers) 0

def ComputesWithNoticeableSep (C : LayeredSigmoidCircuit) (f : List Bool -> Bool) (sepDenom : Nat) : Prop :=
  sepDenom >= 2 ∧
  forall x : List Bool,
    x.length = C.numInputs ->
    let out := evalSigmoidCircuit C x
    let halfScale : Int := Int.ofNat (C.scale / 2)
    let sd : Int := Int.ofNat sepDenom
    if f x then
      out * sd >= (sd + 1) * halfScale
    else
      out * sd <= (sd - 1) * halfScale

def encodeBoolInput : List Bool -> List Nat
  | [] => []
  | b :: bs => (if b then 1 else 0) :: encodeBoolInput bs

def TC3241_ConstantDepthSigmoidSuperlinearWires : Prop :=
  exists (F : Nat -> List Bool -> Bool) (D : TotalHaltingDecider) (T : Nat -> Nat),
    PolyTimeBound T ∧
    (forall (n : Nat) (x : List Bool),
      x.length = n ->
      D.steps (n :: encodeBoolInput x) <= T (n + 1) ∧
      D.decide (n :: encodeBoolInput x) = F n x) ∧
    (forall (d wC wK sepDenom wireC : Nat),
      d >= 4 ->
      wC >= 1 ->
      sepDenom >= 2 ->
      wireC >= 1 ->
      exists n : Nat, n >= 2 ∧
        forall (C : LayeredSigmoidCircuit),
          C.numInputs = n ->
          C.depth = d ->
          circuitMaxWeight C <= wC * powNat (n + 2) wK ->
          ComputesWithNoticeableSep C (F n) sepDenom ->
          circuitWireCount C > wireC * n)

theorem sanity_TC3241 :
    let g : SigmoidGate := ⟨[0], [1], 0, rfl⟩
    let C : LayeredSigmoidCircuit :=
      ⟨1, 4, 8, [[g], [g], [g], [g]], by decide, by decide, by decide, rfl⟩
    circuitWireCount C = 4 ∧ circuitMaxWeight C = 1 ∧ C.depth = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end CuratedFormal10Batch746D4D6.Domain6
