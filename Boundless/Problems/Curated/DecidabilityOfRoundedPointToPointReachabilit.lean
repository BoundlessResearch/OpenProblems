/-!
Open Problem SE1094 (`LIPIcs.FSTTCS.2020.36`, Problem 1 & Section 5):
Is the Rounded Point-to-Point Reachability (Rounded P2P) Problem decidable for
2D rational rotation matrices under Argand minimal-error rounding?

Given a 2D rational rotation matrix `M = (1 / c) * [[a, -b], [b, a]]`
(`a, b in Z`, `c in N`, `c > 0`, `a^2 + b^2 = c^2`), an initial rational point
`x in Q^2`, a target point `y in Q^2`, and a positive granularity `g in Q_+`,
componentwise Argand minimal-error rounding `[q]_g = g * floor(q / g + 1 / 2)`
defines the rounded orbit `x_0 = [x]_g`, `x_{i+1} = [M x_i]_g`. The Rounded P2P
Problem asks whether `[y]_g` belongs to this orbit.

Primary Source:
- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine, and James Worrell,
  "What's Decidable About Discrete Linear Dynamical Systems?",
  40th IARCS Annual Conference on Foundations of Software Technology and
  Theoretical Computer Science (FSTTCS 2020), LIPIcs Vol. 182, Article 36
  (`10.4230/LIPIcs.FSTTCS.2020.36` / `arXiv:2009.13353`), Problem 1 & Section 5.
-/

namespace DriveCurated.Batch267.SE1094

-- =========================================================================
-- Core List Helpers and Prefix-Free Binary Encoding
-- =========================================================================

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def natBitsFuel : Nat → Nat → List Bool
  | _, 0 => []
  | 0, _ + 1 => []
  | n + 1, fuel + 1 =>
    decide ((n + 1) % 2 = 1) :: natBitsFuel ((n + 1) / 2) fuel

/-- Self-delimiting binary encoding of natural numbers. -/
def encodeNatPF (n : Nat) : List Bool :=
  concatMap (fun b => [false, b]) (natBitsFuel n (n + 1)) ++ [true]

/-- Self-delimiting binary encoding of integers via `Int` constructors. -/
def encodeIntPF : Int → List Bool
  | Int.ofNat n => false :: encodeNatPF n
  | Int.negSucc k => true :: encodeNatPF k

-- =========================================================================
-- Standalone Core Lean 4 Deterministic Turing Machine (`DetTM`)
-- =========================================================================

inductive Move : Type
  | left
  | stay
  | right
  deriving DecidableEq

def moveHead (head : Nat) : Move → Nat
  | .left => head - 1
  | .stay => head
  | .right => head + 1

def readTape {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => readTape xs n

def writeTape {α : Type} : List (Option α) → Nat → Option α → List (Option α)
  | [], 0, v => [v]
  | [], n + 1, v => none :: writeTape [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: writeTape xs n v

structure DetTM : Type where
  numStates : Nat
  hStates : 0 < numStates
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move)

def runDetDecideLoop (tm : DetTM) (q : Fin tm.numStates)
    (tape : List (Option Bool)) (head : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (q.val == tm.accept.val)
    | some (q', w, m) =>
      runDetDecideLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetDecide (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option Bool :=
  runDetDecideLoop tm tm.start (inp.map some) 0 fuel

def DecidableLang (L : List Bool → Prop) : Prop :=
  ∃ tm : DetTM, ∀ inp : List Bool, ∃ fuel : Nat, ∃ res : Bool,
    runDetDecide tm inp fuel = some res ∧ (res = true ↔ L inp)

-- =========================================================================
-- 2D Rational Rotations and Exact Argand Minimal-Error Rounding
-- =========================================================================

structure QNum : Type where
  num : Int
  den : Nat
  hDen : 0 < den

structure PosQNum : Type where
  num : Nat
  den : Nat
  hNum : 0 < num
  hDen : 0 < den

structure QVec2 : Type where
  x : QNum
  y : QNum

/-- Rational 2D rotation matrix `(1 / c) * [[a, -b], [b, a]]` with `a^2 + b^2 = c^2`. -/
structure Rot2D : Type where
  a : Int
  b : Int
  c : Nat
  hc : 0 < c
  hOrtho : a * a + b * b = Int.ofNat (c * c)

structure RoundedRot2PInst : Type where
  rot : Rot2D
  initVec : QVec2
  targetVec : QVec2
  gran : PosQNum

/-- Exact floor division `floor(n / d)` for positive `d : Nat`. -/
def floorDivPos (n : Int) (d : Nat) : Int :=
  match n with
  | Int.ofNat k => Int.ofNat (k / d)
  | Int.negSucc k => -Int.ofNat ((k + d) / d)

/-- Nearest-integer rounding `floor(num / den + 1/2)` with deterministic round-half-up tie-breaking. -/
def roundHalfUpZ (num : Int) (den : Nat) : Int :=
  floorDivPos (2 * num + Int.ofNat den) (2 * den)

/-- Lattice coordinate `k` such that `[q]_g = k * g`. -/
def roundQByGran (q : QNum) (g : PosQNum) : Int :=
  roundHalfUpZ (q.num * Int.ofNat g.den) (q.den * g.num)

/-- Lattice coordinates `(kx, ky)` of the Argand minimal-error rounded vector `[v]_g`. -/
def roundVecG (v : QVec2) (g : PosQNum) : Int × Int :=
  (roundQByGran v.x g, roundQByGran v.y g)

/-- One step `[M (p * g)]_g / g` on the granularity lattice `g * Z^2`. -/
def stepRotRounded (rot : Rot2D) (p : Int × Int) : Int × Int :=
  (roundHalfUpZ (rot.a * p.1 - rot.b * p.2) rot.c,
   roundHalfUpZ (rot.b * p.1 + rot.a * p.2) rot.c)

def orbitAt (rot : Rot2D) (p0 : Int × Int) : Nat → Int × Int
  | 0 => p0
  | n + 1 => stepRotRounded rot (orbitAt rot p0 n)

/-- Reachability of `[targetVec]_g` in the Argand minimal-error rounded orbit of `(rot, initVec)`. -/
def InRoundedRotOrbit (inst : RoundedRot2PInst) : Prop :=
  ∃ n : Nat, orbitAt inst.rot (roundVecG inst.initVec inst.gran) n =
    roundVecG inst.targetVec inst.gran

def encodeQNum (q : QNum) : List Bool :=
  encodeIntPF q.num ++ encodeNatPF q.den

def encodePosQNum (g : PosQNum) : List Bool :=
  encodeNatPF g.num ++ encodeNatPF g.den

def encodeQVec2 (v : QVec2) : List Bool :=
  encodeQNum v.x ++ encodeQNum v.y

def encodeRot2D (r : Rot2D) : List Bool :=
  encodeIntPF r.a ++ encodeIntPF r.b ++ encodeNatPF r.c

def encodeRot2P (inst : RoundedRot2PInst) : List Bool :=
  encodeRot2D inst.rot ++ encodeQVec2 inst.initVec ++
    encodeQVec2 inst.targetVec ++ encodePosQNum inst.gran

def RoundedRot2PLang (inp : List Bool) : Prop :=
  ∃ inst : RoundedRot2PInst, encodeRot2P inst = inp ∧ InRoundedRotOrbit inst

/-- Open Problem SE1094 (`LIPIcs.FSTTCS.2020.36`, Problem 1 & Section 5):
    Decidability of the Rounded P2P Problem for 2D rational rotation matrices under
    Argand minimal-error rounding. -/
def RoundedP2PRotation2DDecidable : Prop :=
  DecidableLang RoundedRot2PLang

-- =========================================================================
-- Sanity Witnesses: 90-degree Rotation from `(2, 1)` with Granularity `1`
-- =========================================================================

def rot90 : Rot2D where
  a := 0
  b := 1
  c := 1
  hc := by decide
  hOrtho := by decide

def gran1 : PosQNum where
  num := 1
  den := 1
  hNum := by decide
  hDen := by decide

def vecInt (x y : Int) : QVec2 where
  x := { num := x, den := 1, hDen := by decide }
  y := { num := y, den := 1, hDen := by decide }

theorem se1094_sanity_yes :
    InRoundedRotOrbit
      { rot := rot90
        initVec := vecInt 2 1
        targetVec := vecInt (-2) (-1)
        gran := gran1 } :=
  ⟨2, rfl⟩

private theorem orbit_rot90_mem (n : Nat) :
    orbitAt rot90 (2, 1) n = (2, 1) ∨
    orbitAt rot90 (2, 1) n = (-1, 2) ∨
    orbitAt rot90 (2, 1) n = (-2, -1) ∨
    orbitAt rot90 (2, 1) n = (1, -2) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hstep : orbitAt rot90 (2, 1) (k + 1) =
        stepRotRounded rot90 (orbitAt rot90 (2, 1) k) := rfl
    rcases ih with h | h | h | h
    · rw [hstep, h]; exact Or.inr (Or.inl rfl)
    · rw [hstep, h]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hstep, h]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hstep, h]; exact Or.inl rfl

theorem se1094_sanity_no :
    ¬ InRoundedRotOrbit
      { rot := rot90
        initVec := vecInt 2 1
        targetVec := vecInt 0 0
        gran := gran1 } := by
  rintro ⟨n, hn⟩
  have hinit : roundVecG (vecInt 2 1) gran1 = (2, 1) := rfl
  have htarget : roundVecG (vecInt 0 0) gran1 = (0, 0) := rfl
  rw [hinit, htarget] at hn
  have hr := orbit_rot90_mem n
  rcases hr with h | h | h | h
  · rw [h] at hn; exact absurd hn (by decide)
  · rw [h] at hn; exact absurd hn (by decide)
  · rw [h] at hn; exact absurd hn (by decide)
  · rw [h] at hn; exact absurd hn (by decide)

end DriveCurated.Batch267.SE1094
