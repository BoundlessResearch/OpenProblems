-- Standalone Core Lean 4 formalization for SE2169 (zero external dependencies)

namespace CuratedFormal10Batch745D4D6.Common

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

end CuratedFormal10Batch745D4D6.Common

namespace CuratedFormal10Batch745D4D6.Domain4

open CuratedFormal10Batch745D4D6.Common

-- ============================================================================
-- SE2169: Compositional Uncertainty Propagation Across Heterogeneous Boundaries
-- ============================================================================

/-- An uncertainty statement tuple u = <source, object, formalism, role, (value, scale)>
    represented with exact integer scaled confidence numerators/denominators. -/
structure UncertaintyTuple where
  sourceId : Nat
  objectScope : Nat
  formalismTag : Nat
  consumerRole : Nat
  confNum : Nat
  confDen : Nat
  hDenPos : confDen >= 1
  hConfLe : confNum <= confDen

/-- A heterogeneous boundary stage transforming an input uncertainty formalism
    and role into a target formalism and role with an exact error budget epsNum/epsDen. -/
structure HandoffBoundary where
  inFormalism : Nat
  outFormalism : Nat
  inRole : Nat
  outRole : Nat
  epsNum : Nat
  epsDen : Nat
  hEpsDenPos : epsDen >= 1

/-- A multi-stage compound LLM pipeline of heterogeneous component handoffs. -/
structure HeterogeneousPipeline where
  stages : List HandoffBoundary
  initTuple : UncertaintyTuple
  hNonEmpty : stages.length >= 1

/-- Calibration preservation across a single boundary: |out - in| <= eps (cross-multiplied). -/
def CalibrationPreserved (uIn uOut : UncertaintyTuple) (b : HandoffBoundary) : Prop :=
  let lhs := uOut.confNum * uIn.confDen
  let rhs := uIn.confNum * uOut.confDen
  absDiff lhs rhs * b.epsDen <= b.epsNum * (uIn.confDen * uOut.confDen)

/-- Scope and role preservation across a boundary: objectScope preserved and formalism/role match. -/
def ScopePreserved (uIn uOut : UncertaintyTuple) (b : HandoffBoundary) : Prop :=
  uIn.formalismTag = b.inFormalism ∧
  uOut.formalismTag = b.outFormalism ∧
  uIn.consumerRole = b.inRole ∧
  uOut.consumerRole = b.outRole ∧
  uOut.objectScope = uIn.objectScope

/-- A valid compositional propagation trace through all pipeline stages. -/
def ValidPropagationTrace : List HandoffBoundary -> UncertaintyTuple -> List UncertaintyTuple -> Prop
  | [], _, [] => True
  | b :: bs, uCur, uNext :: us =>
      CalibrationPreserved uCur uNext b ∧
      ScopePreserved uCur uNext b ∧
      ValidPropagationTrace bs uNext us
  | _, _, _ => False

def PipelineHasValidPropagation (P : HeterogeneousPipeline) : Prop :=
  exists trace : List UncertaintyTuple, ValidPropagationTrace P.stages P.initTuple trace

def encodeBoundary (b : HandoffBoundary) : List Nat :=
  [b.inFormalism, b.outFormalism, b.inRole, b.outRole, b.epsNum, b.epsDen]

def encodeBoundaries : List HandoffBoundary -> List Nat
  | [] => []
  | b :: bs => encodeBoundary b ++ encodeBoundaries bs

def encodePipeline (P : HeterogeneousPipeline) : List Nat :=
  [P.stages.length, P.initTuple.sourceId, P.initTuple.objectScope,
   P.initTuple.formalismTag, P.initTuple.consumerRole,
   P.initTuple.confNum, P.initTuple.confDen] ++ encodeBoundaries P.stages

/-- Open Problem SE2169: Does there exist a polynomial-time total halting certifier
    that decides, for every heterogeneous multi-stage LLM pipeline, whether a
    compositional uncertainty propagation trace simultaneously preserving
    calibration and object/role scope exists? -/
def SE2169_CompositionalUncertaintyPropagation : Prop :=
  exists (D : TotalHaltingDecider),
    PolyTimeBound (fun n =>
      let _ := n
      D.steps (List.replicate n 0)) ∧
    (exists c k : Nat, c >= 1 ∧
      forall P : HeterogeneousPipeline,
        D.steps (encodePipeline P) <= c * powNat ((encodePipeline P).length + 2) k) ∧
    (forall P : HeterogeneousPipeline,
      D.decide (encodePipeline P) = true <-> PipelineHasValidPropagation P)

theorem sanity_SE2169 :
    let u0 : UncertaintyTuple := ⟨1, 42, 0, 0, 8, 10, by decide, by decide⟩
    let b0 : HandoffBoundary := ⟨0, 1, 0, 1, 1, 10, by decide⟩
    let P : HeterogeneousPipeline := ⟨[b0], u0, by decide⟩
    PipelineHasValidPropagation P := by
  refine ⟨[⟨2, 42, 1, 1, 7, 10, by decide, by decide⟩], ?_⟩
  refine ⟨?_, ?_, trivial⟩
  · dsimp [CalibrationPreserved]; decide
  · refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end CuratedFormal10Batch745D4D6.Domain4
