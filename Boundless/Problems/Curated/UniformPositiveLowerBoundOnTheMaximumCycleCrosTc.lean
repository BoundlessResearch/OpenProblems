-- Standalone Core Lean 4 formalization for TC3238 (zero external dependencies)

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
-- TC3238: Uniform Cycle Crossing Ratio in One-Sided Crossing Minimization
-- ============================================================================

/-- A bipartite graph G = (A, B, E) for One-Sided Crossing Minimization (OSCM),
    where A = [0, numA) has fixed linear order 0 < 1 < ... < numA - 1,
    and B = [0, numB). Each vertex v in B has a neighbor list in A. -/
structure OSCMInstance where
  numA : Nat
  numB : Nat
  adjB : List (List Nat)
  hA : numA >= 2
  hB : numB >= 3
  hAdjLen : adjB.length = numB

def getAdjB (inst : OSCMInstance) (v : Nat) : List Nat :=
  match inst.adjB[v]? with
  | some xs => xs
  | none => []

/-- Number of pairs (a1, a2) with a1 in N(u), a2 in N(v), and a1 > a2.
    This is the exact crossing number c_(u, v) when u is placed left of v. -/
def countGreaterThan (a : Nat) : List Nat -> Nat
  | [] => 0
  | b :: bs => (if a > b then 1 else 0) + countGreaterThan a bs

def crossingNumberAux : List Nat -> List Nat -> Nat
  | [], _ => 0
  | a :: as, bs => countGreaterThan a bs + crossingNumberAux as bs

def crossingNum (inst : OSCMInstance) (u v : Nat) : Nat :=
  crossingNumberAux (getAdjB inst u) (getAdjB inst v)

/-- A directed preference cycle v_0, ..., v_(t-1) in B (t >= 3) where for each i,
    c_(v_i, v_(i+1 mod t)) <= c_(v_(i+1 mod t), v_i) and c_(v_(i+1 mod t), v_i) > 0. -/
def ValidCrossingCycle (inst : OSCMInstance) (cyc : List Nat) : Prop :=
  cyc.length >= 3 ∧
  (forall i, i < cyc.length -> getAtNat cyc i < inst.numB) ∧
  (forall i, i < cyc.length ->
    let u := getAtNat cyc i
    let v := getAtNat cyc ((i + 1) % cyc.length)
    crossingNum inst u v <= crossingNum inst v u ∧
    crossingNum inst v u >= 1)

/-- Open Problem TC3238 (Rauch-Rautenbach 2025, Question 2):
    Does there exist a uniform positive rational constant c = p / q (p >= 1, q >= 1)
    such that for every OSCM instance and every valid crossing preference cycle
    v_0, ..., v_(t-1) (t >= 3), some consecutive pair achieves
    c_(v_i, v_(i+1)) / c_(v_(i+1), v_i) >= p / q? -/
def TC3238_UniformCycleCrossingRatioOSCM : Prop :=
  exists p q : Nat,
    p >= 1 ∧ q >= 1 ∧
    forall (inst : OSCMInstance) (cyc : List Nat),
      ValidCrossingCycle inst cyc ->
      exists i : Nat,
        i < cyc.length ∧
        let u := getAtNat cyc i
        let v := getAtNat cyc ((i + 1) % cyc.length)
        crossingNum inst u v * q >= crossingNum inst v u * p

theorem sanity_TC3238 :
    let inst : OSCMInstance := ⟨3, 3, [[0, 2], [1], [0, 1]], by decide, by decide, by decide⟩
    crossingNum inst 0 1 = 1 ∧ crossingNum inst 1 0 = 1 := by
  refine ⟨by decide, by decide⟩

end CuratedFormal10Batch745D4D6.Domain6
