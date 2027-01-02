-- Standalone Core Lean 4 formalization for TC3255 (zero external dependencies)

namespace CuratedFormal10Batch749D4D6.Common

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

end CuratedFormal10Batch749D4D6.Common

namespace CuratedFormal10Batch749D4D6.Domain6

open CuratedFormal10Batch749D4D6.Common

-- ============================================================================
-- TC3255: Binary-Alphabet Exact 4n-3 Lower Bound for 2DFA Complementation
-- Source: Sudais Arif (2026-12-23), arXiv:2612.39593v1 [cs.FL; cs.CC]
-- ============================================================================

structure Binary2DFA where
  numStates : Nat
  hStates : numStates >= 1
  startState : Nat
  acceptState : Nat
  hStart : startState < numStates
  hAccept : acceptState < numStates
  transState : Nat -> Nat -> Nat
  transDir : Nat -> Nat -> Int

def tapeSymbol (word : List Bool) (pos : Nat) : Nat :=
  if pos == 0 then 2
  else if pos > word.length then 3
  else if getAtBool word (pos - 1) then 1 else 0

def run2DFA (M : Binary2DFA) (word : List Bool) : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => false
  | fuel + 1, st, pos =>
      if st == M.acceptState then true
      else
        let sym := tapeSymbol word pos
        let nxtSt := M.transState st sym
        let dir := M.transDir st sym
        let nxtPos :=
          if dir > 0 then pos + 1
          else if dir < 0 then (if pos > 0 then pos - 1 else 0)
          else pos
        run2DFA M word fuel nxtSt nxtPos

def AcceptsBinary2DFA (M : Binary2DFA) (word : List Bool) : Prop :=
  exists fuel : Nat, run2DFA M word fuel M.startState 1 = true

def TC3255_BinaryAlphabet2DFAComplementLowerBound : Prop :=
  exists n0 : Nat, n0 >= 2 ∧
    forall n : Nat, n >= n0 ->
      exists M : Binary2DFA,
        M.numStates = n ∧
        forall C : Binary2DFA,
          (forall w : List Bool, AcceptsBinary2DFA C w <-> ¬ AcceptsBinary2DFA M w) ->
          C.numStates + 3 >= 4 * n

theorem sanity_TC3255 :
    let M : Binary2DFA :=
      { numStates := 2,
        hStates := by decide,
        startState := 0,
        acceptState := 1,
        hStart := by decide,
        hAccept := by decide,
        transState := fun st sym => if st == 0 && sym == 1 then 1 else st,
        transDir := fun _ _ => 1 }
    run2DFA M [true] 3 M.startState 1 = true := by
  decide

end CuratedFormal10Batch749D4D6.Domain6
