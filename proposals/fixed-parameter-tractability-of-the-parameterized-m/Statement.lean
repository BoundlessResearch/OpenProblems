/-!
Open Problem DB1068 (`arXiv:2001.10298v1`, Section 5 Conclusion, p. 11):
Is the Parameterized Middle Curve problem under discrete Fréchet distance,
parameterized by the target middle-curve complexity `l`, fixed-parameter
tractable (FPT)?

Primary Source:
- Maike Buchin, Nicole Funk, and Amer Krivošija,
  "On the complexity of the middle curve problem",
  arXiv:2001.10298v1 [cs.CG], Jan 28, 2020 (SoCG 2019),
  Section 2 (Preliminaries) and Section 5 (Conclusion).
-/

namespace DriveCurated.Batch259.DB1068

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machines
-- =========================================================================

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

def encodeBoolPF (b : Bool) : List Bool := [b]

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeInt (z : Int) : Nat :=
  if z ≥ 0 then 2 * z.natAbs else 2 * z.natAbs - 1

def encodeIntPF (z : Int) : List Bool :=
  encodeNatPF (encodeInt z)

def encodeListPF {α : Type} (ea : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (ea x ++ encodeListPF ea xs)

inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

structure DetTM : Type where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (decide (q = tm.accept))
    | some (q', w, m) =>
      runDetLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDet (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetLoop tm tm.start (inp.map some) 0 fuel

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

-- =========================================================================
-- Polygonal Curves in `Z^d` & Discrete Fréchet Middle Curve (`arXiv:2001.10298v1`, Sec. 2)
-- =========================================================================

/-- Point in `Z^d` (rational inputs reduce to `Z^d` by clearing denominators). -/
abbrev Point := List Int

/-- Polygonal curve represented as a sequence of vertices in `Z^d`. -/
abbrev Curve := List Point

def sqDist : Point → Point → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (x - y).natAbs ^ 2 + sqDist xs ys
  | x :: xs, [] => x.natAbs ^ 2 + sqDist xs []
  | [], y :: ys => y.natAbs ^ 2 + sqDist [] ys

def getPt? : Curve → Nat → Option Point
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: ps, k + 1 => getPt? ps k

/-- Monotone traversal (coupling) witnessing discrete Fréchet distance `<= sqrt(deltaSq)`. -/
inductive DiscreteFrechetLe (P Q : Curve) (deltaSq : Nat) : Nat → Nat → Prop where
  | base {p q : Point} :
      getPt? P 0 = some p → getPt? Q 0 = some q → sqDist p q ≤ deltaSq →
      DiscreteFrechetLe P Q deltaSq 0 0
  | stepP {i j : Nat} {p q : Point} :
      DiscreteFrechetLe P Q deltaSq i j →
      getPt? P (i + 1) = some p → getPt? Q j = some q → sqDist p q ≤ deltaSq →
      DiscreteFrechetLe P Q deltaSq (i + 1) j
  | stepQ {i j : Nat} {p q : Point} :
      DiscreteFrechetLe P Q deltaSq i j →
      getPt? P i = some p → getPt? Q (j + 1) = some q → sqDist p q ≤ deltaSq →
      DiscreteFrechetLe P Q deltaSq i (j + 1)
  | stepBoth {i j : Nat} {p q : Point} :
      DiscreteFrechetLe P Q deltaSq i j →
      getPt? P (i + 1) = some p → getPt? Q (j + 1) = some q → sqDist p q ≤ deltaSq →
      DiscreteFrechetLe P Q deltaSq (i + 1) (j + 1)

def CurveFrechetLe (P Q : Curve) (deltaSq : Nat) : Prop :=
  0 < P.length ∧ 0 < Q.length ∧
  DiscreteFrechetLe P Q deltaSq (P.length - 1) (Q.length - 1)

def ValidCurves (d : Nat) (curves : List Curve) : Prop :=
  0 < d ∧ 0 < curves.length ∧
  ∀ C ∈ curves, 0 < C.length ∧ ∀ p ∈ C, p.length = d

/-- Parameterized Middle Curve yes-instance (`arXiv:2001.10298v1`, Section 2 & 4):
    there exists a curve `M` of length `1 <= M.length <= l` whose vertices are chosen
    from the input curve vertices (`m_i in union_{P in curves} V(P)`) such that
    `d_DF(M, P) <= sqrt(deltaSq)` for every `P in curves`. -/
def MiddleCurveYes (curves : List Curve) (l deltaSq : Nat) : Prop :=
  1 ≤ l ∧
  ∃ M : Curve,
    1 ≤ M.length ∧ M.length ≤ l ∧
    (∀ m ∈ M, ∃ C ∈ curves, m ∈ C) ∧
    ∀ C ∈ curves, CurveFrechetLe M C deltaSq

-- =========================================================================
-- Prefix-Free Binary Encoding & Open Problem Statement
-- =========================================================================

def encodeDB1068PF (d : Nat) (curves : List Curve) (l deltaSq : Nat) : List Bool :=
  encodeNatPF d ++
  encodeNatPF l ++
  encodeNatPF deltaSq ++
  encodeListPF (encodeListPF (encodeListPF encodeIntPF)) curves

/-- Open Problem DB1068 (`arXiv:2001.10298v1`, Section 5 Conclusion, p. 11):
    Is the Parameterized Middle Curve problem (under discrete Fréchet distance,
    parameterized by target curve complexity `l`) in FPT? -/
def DB1068_ParameterizedMiddleCurveFPT : Prop :=
  ∃ (tm : DetTM) (fTM : DetOutTM) (f : Nat → Nat) (c k : Nat),
    (∀ l : Nat, ∃ tf : Nat, runDetOut fTM (encodeNatPF l) tf = some (encodeNatPF (f l))) ∧
    ∀ (d : Nat) (curves : List Curve) (l deltaSq : Nat),
      ValidCurves d curves →
      1 ≤ l →
      let inp := encodeDB1068PF d curves l deltaSq
      ∃ b : Bool,
        runDet tm inp (f l * polyBound c k inp.length) = some b ∧
        (MiddleCurveYes curves l deltaSq ↔ b = true)

-- =========================================================================
-- Sanity Witness: 2 Curves in `Z^2`, `l = 1`, `deltaSq = 1`
-- =========================================================================

def db1068CurveA : Curve := [[0, 0], [0, 1]]
def db1068CurveB : Curve := [[1, 0], [0, 0]]
def db1068Middle : Curve := [[0, 0]]

theorem db1068_sanity_witness :
    ValidCurves 2 [db1068CurveA, db1068CurveB] ∧
    MiddleCurveYes [db1068CurveA, db1068CurveB] 1 1 := by
  refine ⟨⟨Nat.zero_lt_succ 1, Nat.zero_lt_succ 1, ?_⟩, Nat.le_refl 1, db1068Middle,
    Nat.le_refl 1, Nat.le_refl 1, ?_, ?_⟩
  · intro C hC
    cases hC with
    | head =>
      refine ⟨Nat.zero_lt_succ 1, ?_⟩
      intro p hp
      cases hp with
      | head => rfl
      | tail _ hp2 =>
        cases hp2 with
        | head => rfl
        | tail _ hp3 => cases hp3
    | tail _ hC2 =>
      cases hC2 with
      | head =>
        refine ⟨Nat.zero_lt_succ 1, ?_⟩
        intro p hp
        cases hp with
        | head => rfl
        | tail _ hp2 =>
          cases hp2 with
          | head => rfl
          | tail _ hp3 => cases hp3
      | tail _ hC3 => cases hC3
  · intro m hm
    cases hm with
    | head => exact ⟨db1068CurveA, List.Mem.head _, List.Mem.head _⟩
    | tail _ hm2 => cases hm2
  · intro C hC
    cases hC with
    | head =>
      refine ⟨Nat.zero_lt_one, Nat.zero_lt_succ 1, ?_⟩
      exact DiscreteFrechetLe.stepQ
        (DiscreteFrechetLe.base rfl rfl (by simp [sqDist]))
        rfl rfl (by simp [sqDist])
    | tail _ hC2 =>
      cases hC2 with
      | head =>
        refine ⟨Nat.zero_lt_one, Nat.zero_lt_succ 1, ?_⟩
        exact DiscreteFrechetLe.stepQ
          (DiscreteFrechetLe.base rfl rfl (by simp [sqDist]))
          rfl rfl (by simp [sqDist])
      | tail _ hC3 => cases hC3

end DriveCurated.Batch259.DB1068
