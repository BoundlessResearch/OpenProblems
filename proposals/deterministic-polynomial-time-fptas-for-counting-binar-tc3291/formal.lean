-- Standalone Core Lean 4 formalization for TC3291 (zero external dependencies)

namespace CuratedFormal10Batch758D4D6.Common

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

end CuratedFormal10Batch758D4D6.Common

namespace CuratedFormal10Batch758D4D6.Domain6

open CuratedFormal10Batch758D4D6.Common

/-!
## TC3291 (CCF-D6, PathA_frontier)
Deterministic Polynomial-Time FPTAS for Counting Binary Matrices with
Prescribed Uniform Row and Column Margins.
Source: Chenghua Liu, Boning Meng (2026-12-21), arXiv:2612.34544v1 [cs.CC],
A Complexity Dichotomy for Counting Matrices with Prescribed Margins.
-/

structure UniformMarginInstance where
  dim : Nat
  margin : Nat
  epsDen : Nat
  hDim : dim >= 1
  hMargin : margin <= dim
  hEps : epsDen >= 1

def rowSum (mat : List (List Bool)) (r : Nat) : Nat :=
  match mat[r]? with
  | none => 0
  | some row => (row.filter (fun b => b)).length

def colSum (mat : List (List Bool)) (c : Nat) : Nat :=
  (mat.filter (fun row => row[c]? == some true)).length

def IsUniformMarginMatrix (n d : Nat) (mat : List (List Bool)) : Prop :=
  mat.length = n ∧
  (forall r : Nat, r < n ->
    (forall row : List Bool, mat[r]? = some row -> row.length = n) ∧
    rowSum mat r = d) ∧
  (forall c : Nat, c < n -> colSum mat c = d)

def TC3291_BinaryMatrixUniformMarginsFPTAS : Prop :=
  exists (prog : WordRAMProgram) (T : Nat -> Nat)
      (encode : UniformMarginInstance -> List Nat)
      (exactCount : Nat -> Nat -> Nat),
    PolyTimeBound T ∧
    (forall n d : Nat, d <= n -> exactCount n d >= 1) ∧
    forall inst : UniformMarginInstance,
      let est := prog.eval (encode inst)
      let exact := exactCount inst.dim inst.margin
      prog.stepLimit ((encode inst).length) <= T (inst.dim + inst.epsDen) ∧
      inst.epsDen * exact <= (inst.epsDen + 1) * est ∧
      inst.epsDen * est <= (inst.epsDen + 1) * exact

theorem sanity_TC3291 :
    let id2 : List (List Bool) := [[true, false], [false, true]]
    rowSum id2 0 = 1 ∧ colSum id2 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch758D4D6.Domain6
