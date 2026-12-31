/-!
Open Problem TC1316 (`LIPIcs.ESA.2019.8`, Abstract):
Is the Lower-Left-Anchored Rectangle Packing (LLARP) decision problem NP-hard?

Given a finite set `P` of distinct points in `[0, 1]^2` (scaled without loss of generality by a
common denominator `bound > 0` to integer grid coordinates in `[0, bound]^2`, because maximal
anchored rectangles have right/top coordinates in `{x_p} U {bound}` and `{y_p} U {bound}`) and a
rational target area `targetNum / targetDen`, LLARP asks whether there exist axis-aligned empty
rectangles inside `[0, bound]^2`, anchored at their lower-left corners at points of `P`, with
pairwise disjoint interiors and no input point strictly inside any rectangle's interior, whose
total area is at least `(targetNum / targetDen) * bound^2`.

Primary Source:
- Antonios Antoniadis, Felix Biermeier, Andrés Cristi, Christoph Damerius, Ruben Hoeksma,
  Dominik Kaaser, Peter Kling, and Lukas Nölke,
  "On the Complexity of Anchored Rectangle Packing",
  27th Annual European Symposium on Algorithms (ESA 2019),
  LIPIcs Vol. 144, Article 8 (`10.4230/LIPIcs.ESA.2019.8`), Abstract and Section 1.
-/

namespace DriveCurated.Batch264.TC1316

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

def encodePairPF (p : Nat × Nat) : List Bool :=
  encodeNatPF p.1 ++ encodeNatPF p.2

def encodeListPF {α : Type} (enc : α → List Bool) (xs : List α) : List Bool :=
  encodeNatPF xs.length ++ concatMap enc xs

def memPairBool (p : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | q :: qs => (decide (p.1 = q.1) && decide (p.2 = q.2)) || memPairBool p qs

def noDupPairs : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => (!memPairBool p ps) && noDupPairs ps

def listGetD : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

-- =========================================================================
-- Standalone Core Lean 4 Complexity Classes (`DetTM`, `NDTM`, `NP`, `KarpReduces`)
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

def extractOutput : List (Option Bool) → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: extractOutput rest

def runDetOutLoop (tm : DetTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some (extractOutput tape)
    | some (q', w, m) =>
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) fuel

def runDetOut (tm : DetTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 fuel

structure NDTM : Type where
  numStates : Nat
  hStates : 0 < numStates
  start : Fin numStates
  accept : Fin numStates
  step : Fin numStates → Option Bool → List (Fin numStates × Option Bool × Move)

inductive NDRun (tm : NDTM) : Fin tm.numStates → List (Option Bool) → Nat → Nat → Prop where
  | done (q : Fin tm.numStates) (tape : List (Option Bool)) (head fuel : Nat) :
      q = tm.accept →
      NDRun tm q tape head fuel
  | step (q q' : Fin tm.numStates) (tape : List (Option Bool)) (head fuel : Nat)
      (w : Option Bool) (m : Move) :
      (q', w, m) ∈ tm.step q (readTape tape head) →
      NDRun tm q' (writeTape tape head w) (moveHead head m) fuel →
      NDRun tm q tape head (fuel + 1)

def InNP (L : List Bool → Prop) : Prop :=
  ∃ (tm : NDTM) (c d : Nat),
    0 < c ∧ 0 < d ∧
    ∀ inp : List Bool,
      L inp ↔ NDRun tm tm.start (inp.map some) 0 (c * (inp.length + 2) ^ d)

def KarpReduces (A B : List Bool → Prop) : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    0 < c ∧ 0 < d ∧
    ∀ inp : List Bool,
      ∃ out : List Bool,
        runDetOut tm inp (c * (inp.length + 2) ^ d) = some out ∧
        (A inp ↔ B out)

-- =========================================================================
-- Lower-Left-Anchored Rectangle Packing (LLARP)
-- =========================================================================

/-- Scaled integer-grid LLARP instance: distinct points `P` in `[0, bound]^2`,
    and rational area threshold `targetNum / targetDen` of the container area `bound^2`. -/
structure LLARPInstance : Type where
  bound : Nat
  pts : List (Nat × Nat)
  targetNum : Nat
  targetDen : Nat
  hBound : 0 < bound
  hDen : 0 < targetDen
  hPts : ∀ p : Nat × Nat, p ∈ pts → p.1 ≤ bound ∧ p.2 ≤ bound
  hNodup : noDupPairs pts = true

def BoxInBounds (bound : Nat) (p dim : Nat × Nat) : Prop :=
  p.1 + dim.1 ≤ bound ∧ p.2 + dim.2 ≤ bound

/-- Two axis-aligned boxes `[p1, p1 + d1]` and `[p2, p2 + d2]` are interior-disjoint
    (a zero-width or zero-height box has empty interior). -/
def BoxesInteriorDisjoint (p1 d1 p2 d2 : Nat × Nat) : Prop :=
  (d1.1 = 0 ∨ d1.2 = 0) ∨
  (d2.1 = 0 ∨ d2.2 = 0) ∨
  (p1.1 + d1.1 ≤ p2.1 ∨ p2.1 + d2.1 ≤ p1.1 ∨ p1.2 + d1.2 ≤ p2.2 ∨ p2.2 + d2.2 ≤ p1.2)

/-- Empty-rectangle constraint: no input point `q` lies strictly in the interior of
    rectangle `[p, p + d]`. -/
def AnchorOutsideInterior (p d q : Nat × Nat) : Prop :=
  ¬ (p.1 < q.1 ∧ q.1 < p.1 + d.1 ∧ p.2 < q.2 ∧ q.2 < p.2 + d.2)

def sumBoxAreas : List (Nat × Nat) → Nat
  | [] => 0
  | d :: ds => d.1 * d.2 + sumBoxAreas ds

/-- A list of dimensions `(w_i, h_i)` aligned with `inst.pts` is a valid LLARP packing
    covering at least `(targetNum / targetDen) * bound^2` area. -/
def ValidLLARP (inst : LLARPInstance) (dims : List (Nat × Nat)) : Prop :=
  dims.length = inst.pts.length ∧
  (∀ i : Fin inst.pts.length,
    BoxInBounds inst.bound (listGetD inst.pts i.val) (listGetD dims i.val)) ∧
  (∀ i j : Fin inst.pts.length, i ≠ j →
    BoxesInteriorDisjoint
      (listGetD inst.pts i.val) (listGetD dims i.val)
      (listGetD inst.pts j.val) (listGetD dims j.val) ∧
    AnchorOutsideInterior
      (listGetD inst.pts i.val) (listGetD dims i.val)
      (listGetD inst.pts j.val)) ∧
  inst.targetNum * (inst.bound * inst.bound) ≤ inst.targetDen * sumBoxAreas dims

def HasLLARP (inst : LLARPInstance) : Prop :=
  ∃ dims : List (Nat × Nat), ValidLLARP inst dims

def encodeLLARP (inst : LLARPInstance) : List Bool :=
  encodeNatPF inst.bound ++
    encodeListPF encodePairPF inst.pts ++
    encodeNatPF inst.targetNum ++
    encodeNatPF inst.targetDen

def LLARPLang (inp : List Bool) : Prop :=
  ∃ inst : LLARPInstance, encodeLLARP inst = inp ∧ HasLLARP inst

/-- Open Problem TC1316 (`LIPIcs.ESA.2019.8`, Abstract):
    Is the Lower-Left-Anchored Rectangle Packing (LLARP) decision problem NP-hard? -/
def LLARPNPHard : Prop :=
  ∀ A : List Bool → Prop, InNP A → KarpReduces A LLARPLang

-- =========================================================================
-- Sanity Witness: 2 Diagonal Points `(0,0)` and `(1,1)` in `[0,2]^2`
-- =========================================================================

private def idx0 : Fin 2 := ⟨0, by decide⟩
private def idx1 : Fin 2 := ⟨1, by decide⟩

private theorem fin2_cases (i : Fin 2) : i = idx0 ∨ i = idx1 := by
  rcases i with ⟨iv, hi⟩
  have h : iv = 0 ∨ iv = 1 := by omega
  rcases h with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

def twoDiagInst (tNum tDen : Nat) (hDen : 0 < tDen) : LLARPInstance where
  bound := 2
  pts := [(0, 0), (1, 1)]
  targetNum := tNum
  targetDen := tDen
  hBound := by decide
  hDen := hDen
  hPts p hp := by
    cases hp with
    | head => decide
    | tail _ h2 =>
      cases h2 with
      | head => decide
      | tail _ h3 => cases h3
  hNodup := rfl

theorem tc1316_sanity_yes : HasLLARP (twoDiagInst 3 4 (by decide)) := by
  refine ⟨[(1, 2), (1, 1)], rfl, ?_, ?_, by decide⟩
  · intro i
    rcases fin2_cases i with rfl | rfl <;>
      (dsimp [twoDiagInst, idx0, idx1, listGetD, BoxInBounds]; decide)
  · intro i j hne
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl
    · exact False.elim (hne rfl)
    · constructor
      · dsimp [twoDiagInst, idx0, idx1, listGetD, BoxesInteriorDisjoint]
        decide
      · dsimp [twoDiagInst, idx0, idx1, listGetD, AnchorOutsideInterior]
        decide
    · constructor
      · dsimp [twoDiagInst, idx0, idx1, listGetD, BoxesInteriorDisjoint]
        decide
      · dsimp [twoDiagInst, idx0, idx1, listGetD, AnchorOutsideInterior]
        decide
    · exact False.elim (hne rfl)

theorem tc1316_sanity_no : ¬ HasLLARP (twoDiagInst 4 4 (by decide)) := by
  intro h
  rcases h with ⟨dims, hLen, hBnd, hDisj, hArea⟩
  dsimp [twoDiagInst] at hLen hBnd hDisj hArea
  cases dims with
  | nil => cases hLen
  | cons d0 rest0 =>
    cases rest0 with
    | nil => cases hLen
    | cons d1 rest1 =>
      cases rest1 with
      | cons _ _ =>
        simp [List.length] at hLen
      | nil =>
        rcases d0 with ⟨w0, h0⟩
        rcases d1 with ⟨w1, h1⟩
        have hb0 := hBnd idx0
        have hb1 := hBnd idx1
        dsimp [idx0, idx1, listGetD, BoxInBounds] at hb0 hb1
        have hne : idx0 ≠ idx1 := fun hc => by
          have hv := congrArg Fin.val hc
          cases hv
        have hno := (hDisj idx0 idx1 hne).2
        dsimp [idx0, idx1, listGetD, AnchorOutsideInterior] at hno
        have h0le : w0 ≤ 1 ∨ h0 ≤ 1 := by omega
        dsimp [sumBoxAreas] at hArea
        have hsum : 4 ≤ w0 * h0 + w1 * h1 := by omega
        have hw1h1 : w1 * h1 ≤ 1 := Nat.mul_le_mul (by omega : w1 ≤ 1) (by omega : h1 ≤ 1)
        rcases h0le with hw0 | hh0
        · have hbox0 : w0 * h0 ≤ 2 := Nat.mul_le_mul hw0 (by omega : h0 ≤ 2)
          omega
        · have hbox0 : w0 * h0 ≤ 2 := Nat.mul_le_mul (by omega : w0 ≤ 2) hh0
          omega

end DriveCurated.Batch264.TC1316
