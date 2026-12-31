/-!
# DB970: Insufficiency of Two Firefighters on the Infinite Square Grid Under Distance Restriction d = 2

Primary source:
  Andrea Burgess, John Marcoux, and David Pike,
  "Firefighting with a Distance-Based Restriction",
  Discrete Applied Mathematics 378 (2026), arXiv:2204.01908v2 [math.CO] (31 Jul 2024),
  Abstract & Section 3.2 (Conjecture 3.6).
  URL: https://arxiv.org/abs/2204.01908

Verbatim open quote (arXiv:2204.01908v2, Abstract & Conjecture 3.6):
  "We conjecture that two firefighters are insufficient on the infinite square grid when d = 2,
  and we pose some questions about how many firefighters are required in general when d = 1."
  (Conjecture 3.6: "Two firefighters do not suffice to contain the fire on the infinite square
  grid when d = 2.")

Formalization notes:
  - Re-formalized from scratch against Section 1 and Conjecture 3.6 of arXiv:2204.01908v2,
    fixing two fatal defects in Batch 226 `Domain5_DatabasesDMIR.lean`:
    1. Turn order: on each turn `t ≥ 1`, fire FIRST spreads to all unprotected neighbors of
       burning vertices (`st'.burnt` depends on `st.prot`, NOT `st'.prot`), and THEN firefighters
       move to unburnt vertices and protect them. (Batch 226 reversed this order, making its
       conjecture provably false at `T = 1` via `(1,0),(-1,0) → (0,1),(0,-1)`.)
    2. Movement metric: Conjecture 3.6 concerns `f_2(G_□)` where firefighters CANNOT move through
       burning vertices, so a move of distance `≤ 2` must take a path of length `0`, `1`, or `2`
       entirely within the unburnt subgraph `ℤ² \ st'.burnt`.
  - Sanity theorem proves both that turn 0 is not contained and that on turn 1 from initial
    placements `(1, 0), (-1, 0)`, the fire burns `(0, 1)` and `(0, -1)` before firefighters move.
-/

namespace DriveCurated.Batch226.DB970

/-- A vertex in the infinite 2D square grid `ℤ × ℤ`. -/
abbrev GridPt := Int × Int

/-- L1 (graph) distance on `ℤ × ℤ`. -/
def gridDist (p q : GridPt) : Nat :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- Adjacency in the infinite square grid `ℤ × ℤ` (L1 distance = 1). -/
def gridAdj (p q : GridPt) : Prop :=
  gridDist p q = 1

/-- State of distance-restricted firefighting with `k = 2` firefighters on `ℤ × ℤ`. -/
structure FireState where
  burnt : List GridPt
  prot : List GridPt
  pos1 : GridPt
  pos2 : GridPt

/-- Reachability within distance `≤ 2` in the subgraph induced by unburnt vertices
    `ℤ² \ burnt` (firefighters cannot pass through or land on burning vertices). -/
def UnburntDistLe2 (burnt : List GridPt) (u v : GridPt) : Prop :=
  ¬ (v ∈ burnt) ∧
  (u = v ∨
   gridAdj u v ∨
   ∃ mid : GridPt, ¬ (mid ∈ burnt) ∧ gridAdj u mid ∧ gridAdj mid v)

/-- Turn 0 (Burgess, Marcoux & Pike §1): fire breaks out at `(0, 0)` and 2 firefighters
    are placed on unburnt vertices `pos1, pos2`, protecting them permanently. -/
def IsValidInitialState (st0 : FireState) : Prop :=
  st0.pos1 ≠ (0, 0) ∧
  st0.pos2 ≠ (0, 0) ∧
  st0.burnt = [(0, 0)] ∧
  st0.prot = [st0.pos1, st0.pos2]

/-- One turn `t ≥ 1` of `d = 2` distance-restricted firefighting (`f_2`) with 2 firefighters:
    FIRST fire spreads to all neighbors of `st.burnt` not yet in `st.prot`, yielding `st'.burnt`;
    THEN each firefighter moves within distance `≤ 2` in the unburnt subgraph `ℤ² \ st'.burnt`
    and protects their destination vertex, yielding `st'.prot`. -/
def ValidFireStep (st st' : FireState) : Prop :=
  (∀ p : GridPt, p ∈ st'.burnt ↔
    p ∈ st.burnt ∨ (¬ (p ∈ st.prot) ∧ ∃ b ∈ st.burnt, gridAdj b p)) ∧
  UnburntDistLe2 st'.burnt st.pos1 st'.pos1 ∧
  UnburntDistLe2 st'.burnt st.pos2 st'.pos2 ∧
  (∀ p : GridPt, p ∈ st'.prot ↔ p ∈ st.prot ∨ p = st'.pos1 ∨ p = st'.pos2)

/-- The fire is contained at state `st` if every neighbor of every burnt vertex is either
    burnt or protected (so no further spreading is possible). -/
def FireContained (st : FireState) : Prop :=
  ∀ b ∈ st.burnt, ∀ p : GridPt, gridAdj b p → p ∈ st.burnt ∨ p ∈ st.prot

/-- Existence of a `T`-turn containment strategy on `ℤ × ℤ` with 2 firefighters at `d = 2`. -/
def CanContainFire (T : Nat) : Prop :=
  ∃ seq : Fin (T + 1) → FireState,
    IsValidInitialState (seq ⟨0, Nat.zero_lt_succ T⟩) ∧
    (∀ i : Nat, (hi : i < T) →
      ValidFireStep (seq ⟨i, Nat.lt_succ_of_lt hi⟩) (seq ⟨i + 1, Nat.succ_lt_succ hi⟩)) ∧
    FireContained (seq ⟨T, Nat.lt_succ_self T⟩)

/-- **DB970 (Burgess, Marcoux & Pike 2022/2026, Conjecture 3.6)**:
    Two firefighters with movement distance restriction `d = 2` (forbidden from moving through
    burning vertices) cannot contain a fire on the infinite square grid `ℤ × ℤ` in any finite
    number of turns. -/
def TwoFirefightersInsufficientGridD2 : Prop :=
  ∀ T : Nat, ¬ CanContainFire T

/-! ### Sanity Theorems -/

/-- Sanity theorem 1: Turn 0 from `(1, 0)` and `(-1, 0)` is valid and not yet contained. -/
theorem sanity_turn0_not_contained :
    ∃ st0 : FireState, IsValidInitialState st0 ∧ ¬ FireContained st0 := by
  let st0 : FireState := {
    burnt := [(0, 0)]
    prot := [(1, 0), (-1, 0)]
    pos1 := (1, 0)
    pos2 := (-1, 0)
  }
  refine ⟨st0, ⟨by decide, by decide, rfl, rfl⟩, ?_⟩
  intro hcont
  have h := hcont (0, 0) (List.Mem.head _) (0, 1) rfl
  rcases h with hb | hp
  · simp [st0] at hb
  · simp [st0] at hp

/-- Sanity theorem 2: Under the corrected turn order, any valid turn-1 state following
    `st0 = { burnt := [(0,0)], prot := [(1,0), (-1,0)] }` MUST burn `(0, 1)` and `(0, -1)`
    before the firefighters move. -/
theorem sanity_turn1_spreads_first (st1 : FireState) :
    let st0 : FireState := {
      burnt := [(0, 0)]
      prot := [(1, 0), (-1, 0)]
      pos1 := (1, 0)
      pos2 := (-1, 0)
    }
    ValidFireStep st0 st1 → (0, 1) ∈ st1.burnt ∧ (0, -1) ∈ st1.burnt := by
  intro st0 hstep
  have hburnt := hstep.1
  constructor
  · exact (hburnt (0, 1)).2 (Or.inr ⟨by decide, (0, 0), List.Mem.head _, rfl⟩)
  · exact (hburnt (0, -1)).2 (Or.inr ⟨by decide, (0, 0), List.Mem.head _, rfl⟩)

end DriveCurated.Batch226.DB970
