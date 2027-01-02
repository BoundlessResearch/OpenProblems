-- Standalone Core Lean 4 formalization for TC3278 (zero external dependencies)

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
## TC3278 (CCF-D6, PathA_frontier)
Deterministic Polynomial-Time Many-One NP-Hardness Reduction for
Nisan-Wigderson Polynomial Nonzero Testing.
Source: Abhiram Aravind, Agrim Dewan, Nikhil Gupta, Chandan Saha (2026-12-19),
arXiv:2612.31954v1 [cs.CC], On the Hardness of the Nisan-Wigderson Polynomial
and of Andreev's Problem.
-/

structure NWInstance where
  q : Nat
  d : Nat
  grid : Nat -> Nat -> Bool
  hQ : q >= 2
  hD : d >= 1 ∧ d < q

def evalPolyMod (q : Nat) (coeffs : List Nat) (x : Nat) : Nat :=
  let rec go : Nat -> List Nat -> Nat
    | _, [] => 0
    | pwr, c :: cs => (c * pwr + go ((pwr * x) % q) cs) % q
  go 1 coeffs

def IsNWNonzero (inst : NWInstance) : Prop :=
  exists coeffs : List Nat,
    coeffs.length = inst.d ∧
    (forall c : Nat, c ∈ coeffs -> c < inst.q) ∧
    forall x : Nat, x < inst.q ->
      inst.grid x (evalPolyMod inst.q coeffs x) = true

structure ThreeCNF where
  numVars : Nat
  clauses : List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool))
  hVars : numVars >= 1

def evalLit (asgn : Nat -> Bool) (lit : Nat × Bool) : Bool :=
  if lit.2 then asgn lit.1 else !(asgn lit.1)

def IsThreeCNFSat (f : ThreeCNF) : Prop :=
  exists asgn : Nat -> Bool,
    forall cl, cl ∈ f.clauses ->
      evalLit asgn cl.1 = true ∨ evalLit asgn cl.2.1 = true ∨ evalLit asgn cl.2.2 = true

def TC3278_DetPolyTimeNPHardnessNWNonzero : Prop :=
  exists (red : ThreeCNF -> NWInstance) (T : Nat -> Nat) (encCNF : ThreeCNF -> List Nat)
      (encNW : NWInstance -> List Nat),
    PolyTimeBound T ∧
    forall f : ThreeCNF,
      (encNW (red f)).length <= T ((encCNF f).length) ∧
      (IsThreeCNFSat f <-> IsNWNonzero (red f))

theorem sanity_TC3278 :
    evalPolyMod 5 [1, 2] 3 = 2 ∧
    evalLit (fun _ => true) (0, false) = false := by
  refine ⟨?_, ?_⟩ <;> decide

end CuratedFormal10Batch755D4D6.Domain6
