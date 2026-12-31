/-!
Open Problem TC1306 (`LIPIcs.MFCS.2025.74` / `arXiv:2506.19452v1`, Section 4):
Is `2-Subcoloring` polynomial-time solvable on unit disk graphs of height at most `1`
(equivalently, is it NP-complete)?

Primary Source:
- Léo Marin and Rémi Watrigant,
  "Subcoloring of (Unit) Disk Graphs",
  50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025),
  LIPIcs Vol. 345, Article 74 (arXiv:2506.19452v1), Sections 2, 4, and 6.
-/

namespace DriveCurated.Batch262.TC1306

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Polynomial-Time Turing Machines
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

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

def encodeIntPF : Int → List Bool
  | Int.ofNat n => true :: encodeNatPF n
  | Int.negSucc n => false :: encodeNatPF n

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

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Exact Rational Points in R x [0, 1], Unit Disk Graphs (Diameter 1), and 2-Subcoloring
-- =========================================================================

structure RatQ : Type where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatQ.sub (a b : RatQ) : RatQ where
  num := a.num * Int.ofNat b.den - b.num * Int.ofNat a.den
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def RatQ.add (a b : RatQ) : RatQ where
  num := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def RatQ.mul (a b : RatQ) : RatQ where
  num := a.num * b.num
  den := a.den * b.den
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def RatQ.leBool (a b : RatQ) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def RatQ.zero : RatQ := ⟨0, 1, Nat.zero_lt_succ 0⟩
def RatQ.one : RatQ := ⟨1, 1, Nat.zero_lt_succ 0⟩
def RatQ.two : RatQ := ⟨2, 1, Nat.zero_lt_succ 0⟩

structure PointQ : Type where
  x : RatQ
  y : RatQ

/-- A point lies in the horizontal strip `R x [0, 1]`. -/
def ValidStripPoint (p : PointQ) : Prop :=
  0 ≤ p.y.num ∧ p.y.num ≤ Int.ofNat p.y.den

def listGetFin {α : Type} : (xs : List α) → Fin xs.length → α
  | [], ⟨_, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨i + 1, h⟩ => listGetFin xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Two unit disks of diameter `1` (radius `1/2`) intersect iff squared center distance `<= 1`. -/
def distSqLeOne (p q : PointQ) : Bool :=
  let dx := RatQ.sub p.x q.x
  let dy := RatQ.sub p.y q.y
  RatQ.leBool (RatQ.add (RatQ.mul dx dx) (RatQ.mul dy dy)) RatQ.one

def udgAdj (pts : List PointQ) (u v : Fin pts.length) : Bool :=
  decide (u.val ≠ v.val) && distSqLeOne (listGetFin pts u) (listGetFin pts v)

/-- A `2`-subcoloring assigns one of `2` colors (`Bool`) so each color class is `P_3`-free
    (equivalently, induces a disjoint union of cliques). -/
def Is2Subcoloring (n : Nat) (adj : Fin n → Fin n → Bool) (μ : Fin n → Bool) : Prop :=
  ∀ u v w : Fin n,
    u ≠ v → v ≠ w → u ≠ w →
    μ u = μ v → μ v = μ w →
    adj u v = true → adj v w = true →
    adj u w = true

def encodeRatQPF (q : RatQ) : List Bool :=
  encodeIntPF q.num ++ encodeNatPF q.den

def encodePointQPF (p : PointQ) : List Bool :=
  encodeRatQPF p.x ++ encodeRatQPF p.y

def encodePtsPF (pts : List PointQ) : List Bool :=
  encodeListPF encodePointQPF pts

/-- Open Problem TC1306 (Marin & Watrigant, MFCS 2025, `LIPIcs.MFCS.2025.74`, Section 4):
    Is `2-Subcoloring` solvable in deterministic polynomial time on unit disk graphs
    of height at most `1` (given the disk centers in `R x [0, 1]`)? -/
def TC1306_Height1UDG2SubcoloringInP : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    ∀ pts : List PointQ,
      (∀ p ∈ pts, ValidStripPoint p) →
      ∃ b : Bool,
        runDet tm (encodePtsPF pts) (polyBound c d (encodePtsPF pts).length) = some b ∧
        (b = true ↔ ∃ μ : Fin pts.length → Bool, Is2Subcoloring pts.length (udgAdj pts) μ)

-- =========================================================================
-- Sanity Witness: Three Collinear Unit Disks `(0,0), (1,0), (2,0)` Form an Induced `P_3`
-- =========================================================================

def p3StripPts : List PointQ :=
  [⟨RatQ.zero, RatQ.zero⟩, ⟨RatQ.one, RatQ.zero⟩, ⟨RatQ.two, RatQ.zero⟩]

theorem p3StripPts_valid : ∀ p ∈ p3StripPts, ValidStripPoint p := by
  intro p hp
  dsimp [p3StripPts] at hp
  cases hp with
  | head => exact ⟨Int.le_refl 0, Int.ofNat_le.mpr (Nat.zero_le 1)⟩
  | tail _ hp2 =>
    cases hp2 with
    | head => exact ⟨Int.le_refl 0, Int.ofNat_le.mpr (Nat.zero_le 1)⟩
    | tail _ hp3 =>
      cases hp3 with
      | head => exact ⟨Int.le_refl 0, Int.ofNat_le.mpr (Nat.zero_le 1)⟩
      | tail _ hp4 => cases hp4

theorem tc1306_sanity_p3_subcolorable :
    Is2Subcoloring p3StripPts.length (udgAdj p3StripPts) (fun i => decide (i.val ≠ 1)) := by
  intro u v w huv hvw huw hμuv hμvw _ _
  rcases u with ⟨uv, hu⟩
  rcases v with ⟨vv, hv⟩
  rcases w with ⟨wv, hw⟩
  dsimp [p3StripPts] at hu hv hw
  have hne1 : uv ≠ vv := fun h => huv (by subst h; rfl)
  have hne2 : vv ≠ wv := fun h => hvw (by subst h; rfl)
  have hne3 : uv ≠ wv := fun h => huw (by subst h; rfl)
  exfalso
  match uv, vv, wv with
  | 0, 1, _ => cases hμuv
  | 2, 1, _ => cases hμuv
  | _, 0, 1 => cases hμvw
  | _, 2, 1 => cases hμvw
  | 1, 0, _ => cases hμuv
  | 1, 2, _ => cases hμuv
  | 0, 2, 0 => exact hne3 rfl
  | 0, 2, 2 => exact hne2 rfl
  | 2, 0, 0 => exact hne2 rfl
  | 2, 0, 2 => exact hne3 rfl
  | 1, 1, _ => exact hne1 rfl
  | 0, 0, _ => exact hne1 rfl
  | 2, 2, _ => exact hne1 rfl
  | _ + 3, _, _ => omega
  | _, _ + 3, _ => omega
  | _, _, _ + 3 => omega

theorem tc1306_sanity_monochrome_fails :
    ¬ Is2Subcoloring p3StripPts.length (udgAdj p3StripPts) (fun _ => true) := by
  intro hsub
  have h02 : udgAdj p3StripPts ⟨0, Nat.zero_lt_succ 2⟩ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ = true :=
    hsub ⟨0, Nat.zero_lt_succ 2⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
      ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      rfl rfl (by decide) (by decide)
  cases h02

end DriveCurated.Batch262.TC1306
