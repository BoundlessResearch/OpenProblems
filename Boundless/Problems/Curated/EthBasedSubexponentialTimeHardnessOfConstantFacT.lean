-- Standalone Core Lean 4 formalization for TC3237 (zero external dependencies)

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

namespace CuratedFormal10Batch745D4D6.Domain6

open CuratedFormal10Batch745D4D6.Common

-- ============================================================================
-- TC3237: ETH Hardness of Constant-Factor Euclidean SVP (SVP_2_gamma)
-- ============================================================================

/-- A 3-CNF Boolean formula over numVars variables. Each literal is (varIdx, isNegated). -/
structure ThreeCNF where
  numVars : Nat
  clauses : List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool))
  hVars : numVars >= 1
  hClauses : clauses.length >= 1

def evalLiteral (assign : List Bool) (lit : Nat × Bool) : Bool :=
  let v := getAtBool assign lit.1
  if lit.2 then !v else v

def evalClause (assign : List Bool) (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) : Bool :=
  evalLiteral assign c.1 || evalLiteral assign c.2.1 || evalLiteral assign c.2.2

def evalThreeCNF (assign : List Bool) : List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool)) -> Bool
  | [] => true
  | c :: cs => evalClause assign c && evalThreeCNF assign cs

def IsSatisfiable3CNF (phi : ThreeCNF) : Prop :=
  exists assign : List Bool, assign.length = phi.numVars ∧ evalThreeCNF assign phi.clauses = true

def encodeClause (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) : List Nat :=
  [c.1.1, if c.1.2 then 1 else 0,
   c.2.1.1, if c.2.1.2 then 1 else 0,
   c.2.2.1, if c.2.2.2 then 1 else 0]

def encodeClauses : List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool)) -> List Nat
  | [] => []
  | c :: cs => encodeClause c ++ encodeClauses cs

def encodeThreeCNF (phi : ThreeCNF) : List Nat :=
  phi.numVars :: phi.clauses.length :: encodeClauses phi.clauses

/-- Subexponential time 2^(o(n)): for every integer scale k >= 1, there exists N0
    such that for all inputs of parameter n >= N0, steps <= 2^(n / k). -/
def SubexpInParam (steps : Nat -> Nat) : Prop :=
  forall k : Nat, k >= 1 ->
    exists n0 : Nat, forall n : Nat, n >= n0 ->
      steps n <= powNat 2 (n / k)

/-- Exponential Time Hypothesis (ETH): no total halting decider solves 3SAT in 2^(o(n)) time. -/
def ETH_Holds : Prop :=
  Not (exists (D : TotalHaltingDecider) (T : Nat -> Nat),
    SubexpInParam T ∧
    (forall phi : ThreeCNF, D.steps (encodeThreeCNF phi) <= T phi.numVars) ∧
    (forall phi : ThreeCNF, D.decide (encodeThreeCNF phi) = true <-> IsSatisfiable3CNF phi))

/-- An integer lattice basis B in Z^(dim x rank) with threshold squared Euclidean norm targetSq. -/
structure EuclideanSVPInstance where
  dim : Nat
  rank : Nat
  basis : List (List Int)
  targetSq : Nat
  hDim : dim >= 1
  hRank : rank >= 1
  hBasisLen : basis.length = rank
  hTargetPos : targetSq >= 1

def sumScaledCoord (basis : List (List Int)) (coeffs : List Int) (coord : Nat) : Int :=
  match basis, coeffs with
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs => c * getAtInt b coord + sumScaledCoord bs cs coord

def normSqAux (basis : List (List Int)) (coeffs : List Int) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
      let v := sumScaledCoord basis coeffs k
      Int.toNat (v * v) + normSqAux basis coeffs k

def latticeVectorNormSq (inst : EuclideanSVPInstance) (coeffs : List Int) : Nat :=
  normSqAux inst.basis coeffs inst.dim

def NonZeroCoeffs : List Int -> Prop
  | [] => False
  | c :: cs => c ≠ 0 ∨ NonZeroCoeffs cs

/-- YES instance of GapSVP_(2, gamma): exists nonzero lattice vector with ||v||_2^2 <= targetSq. -/
def SVP_Yes (inst : EuclideanSVPInstance) : Prop :=
  exists coeffs : List Int,
    coeffs.length = inst.rank ∧ NonZeroCoeffs coeffs ∧ latticeVectorNormSq inst coeffs <= inst.targetSq

/-- NO instance of GapSVP_(2, gamma) with rational factor gamma = gammaNum / gammaDen > 1:
    every nonzero lattice vector has ||v||_2^2 * gammaDen^2 > targetSq * gammaNum^2. -/
def SVP_No (gammaNum gammaDen : Nat) (inst : EuclideanSVPInstance) : Prop :=
  forall coeffs : List Int,
    coeffs.length = inst.rank -> NonZeroCoeffs coeffs ->
    latticeVectorNormSq inst coeffs * (gammaDen * gammaDen) > inst.targetSq * (gammaNum * gammaNum)

def encodeIntNat (z : Int) : Nat :=
  if z >= 0 then 2 * Int.toNat z else 2 * Int.toNat (-z) + 1

def encodeIntList : List Int -> List Nat
  | [] => []
  | z :: zs => encodeIntNat z :: encodeIntList zs

def encodeBasis : List (List Int) -> List Nat
  | [] => []
  | row :: rows => row.length :: encodeIntList row ++ encodeBasis rows

def encodeSVP (inst : EuclideanSVPInstance) : List Nat :=
  inst.dim :: inst.rank :: inst.targetSq :: encodeBasis inst.basis

/-- Open Problem TC3237 (Aggarwal-Gupta-Morolia 2025, Open Problem 2 for p = 2):
    Under ETH, does there exist a constant rational approximation factor gamma = gammaNum/gammaDen > 1
    such that no total halting decider solves GapSVP_(2, gamma) in 2^(o(rank)) time? -/
def TC3237_ETHHardnessEuclideanSVP : Prop :=
  ETH_Holds ->
    exists gammaNum gammaDen : Nat,
      gammaDen >= 1 ∧ gammaNum > gammaDen ∧
      Not (exists (D : TotalHaltingDecider) (T : Nat -> Nat),
        SubexpInParam T ∧
        (forall inst : EuclideanSVPInstance, D.steps (encodeSVP inst) <= T inst.rank) ∧
        (forall inst : EuclideanSVPInstance, SVP_Yes inst -> D.decide (encodeSVP inst) = true) ∧
        (forall inst : EuclideanSVPInstance, SVP_No gammaNum gammaDen inst -> D.decide (encodeSVP inst) = false))

theorem sanity_TC3237 :
    let inst : EuclideanSVPInstance := ⟨2, 2, [[1, 0], [0, 2]], 1, by decide, by decide, by decide, by decide⟩
    SVP_Yes inst := by
  refine ⟨[1, 0], by decide, Or.inl (by decide), by decide⟩

end CuratedFormal10Batch745D4D6.Domain6
