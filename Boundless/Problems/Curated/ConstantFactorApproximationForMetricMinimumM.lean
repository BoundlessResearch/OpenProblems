/-!
Open Problem TC1320 (`LIPIcs.SWAT.2018.7`, Section 5 Conclusions):
Does there exist a polynomial-time constant-factor approximation algorithm for
the Metric Minimum Multistage Perfect Matching problem (`Metric-Min-MPM`) when
the number of time steps satisfies `T > 3`?

Primary Source:
- Evripidis Bampis, Bruno Escoffier, Michael Lampis, and Vangelis Th. Paschos,
  "Multistage Matchings",
  SWAT 2018, LIPIcs vol. 101, pp. 7:1-7:13, Section 1 and Section 5.
-/

namespace DriveCurated.Batch265.TC1320

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Output Turing Machines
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

def untagBitsAux : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
    match untagBitsAux rest with
    | some (bs, rem) => some (b :: bs, rem)
    | none => none
  | _ => none

def bitsToNat : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 1 + 2 * bitsToNat bs

def decodeNatPF? (bits : List Bool) : Option (Nat × List Bool) :=
  match untagBitsAux bits with
  | some (nb, rem) => some (bitsToNat nb, rem)
  | none => none

def decodeNatListFuel : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | _, [] => none
  | _, false :: _ => some []
  | fuel + 1, true :: rest =>
    match decodeNatPF? rest with
    | some (x, rem) =>
      match decodeNatListFuel fuel rem with
      | some xs => some (x :: xs)
      | none => none
    | none => none

def decodeNatListPF? (bits : List Bool) : Option (List Nat) :=
  decodeNatListFuel (bits.length + 1) bits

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

def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d

-- =========================================================================
-- Metric Minimum Multistage Perfect Matching (`LIPIcs.SWAT.2018.7`, Sec. 1 & 3)
-- =========================================================================

/-- Instance of Metric-Min-MPM for `T > 3` (`4 <= T`) on `2 * halfN` vertices
    with stage edge costs `c t` satisfying the metric conditions and transition
    weight multiplier `M`. -/
structure MetricMPMInstance : Type where
  halfN : Nat
  hHalfN : 0 < halfN
  T : Nat
  hT : 4 ≤ T
  M : Nat
  c : Fin T → Fin (2 * halfN) → Fin (2 * halfN) → Nat
  cZero : ∀ (t : Fin T) (u : Fin (2 * halfN)), c t u u = 0
  cSymm : ∀ (t : Fin T) (u v : Fin (2 * halfN)), c t u v = c t v u
  cTri : ∀ (t : Fin T) (u v w : Fin (2 * halfN)), c t u w ≤ c t u v + c t v w

def IsPerfectMatching {n : Nat} (mate : Fin n → Fin n) : Prop :=
  (∀ u : Fin n, mate u ≠ u) ∧ (∀ u : Fin n, mate (mate u) = u)

def IsMatchingSchedule (inst : MetricMPMInstance)
    (mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) : Prop :=
  ∀ t : Fin inst.T, IsPerfectMatching (mates t)

def sumStageEdgesAux (n : Nat) (cost : Fin n → Fin n → Nat) (mate : Fin n → Fin n) :
    (i : Nat) → i ≤ n → Nat
  | 0, _ => 0
  | i + 1, hi =>
    let u : Fin n := ⟨i, hi⟩
    let v := mate u
    let term := match decide (u.val < v.val) with | true => cost u v | false => 0
    sumStageEdgesAux n cost mate i (Nat.le_of_succ_le hi) + term

def stageMatchingCost (inst : MetricMPMInstance) (t : Fin inst.T)
    (mate : Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) : Nat :=
  sumStageEdgesAux (2 * inst.halfN) (inst.c t) mate (2 * inst.halfN) (Nat.le_refl _)

def totalMatchingCostAux (inst : MetricMPMInstance)
    (mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) :
    (i : Nat) → i ≤ inst.T → Nat
  | 0, _ => 0
  | i + 1, hi =>
    totalMatchingCostAux inst mates i (Nat.le_of_succ_le hi) +
    stageMatchingCost inst ⟨i, hi⟩ (mates ⟨i, hi⟩)

/-- Exact edge symmetric difference `|M_{t+1} \ M_t| = |M_t \ M_{t+1}|`:
    counts each edge `{u, v}` (`u < v`) present in `M_t` whose endpoint `u`
    has a different partner in `M_{t+1}`. -/
def stageRemovedEdgesAux (n : Nat) (m1 m2 : Fin n → Fin n) : (i : Nat) → i ≤ n → Nat
  | 0, _ => 0
  | i + 1, hi =>
    let u : Fin n := ⟨i, hi⟩
    let v1 := m1 u
    let diff := match decide (u.val < v1.val) && decide (m2 u ≠ v1) with
      | true => 1
      | false => 0
    stageRemovedEdgesAux n m1 m2 i (Nat.le_of_succ_le hi) + diff

def stageTransitionCount (inst : MetricMPMInstance)
    (mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN))
    (t : Nat) (ht : t + 1 < inst.T) : Nat :=
  stageRemovedEdgesAux (2 * inst.halfN)
    (mates ⟨t, Nat.lt_of_succ_lt ht⟩)
    (mates ⟨t + 1, ht⟩)
    (2 * inst.halfN)
    (Nat.le_refl _)

def totalTransitionPairsAux (inst : MetricMPMInstance)
    (mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) :
    (k : Nat) → k + 1 ≤ inst.T → Nat
  | 0, _ => 0
  | t + 1, ht =>
    totalTransitionPairsAux inst mates t (Nat.le_of_succ_le ht) +
    stageTransitionCount inst mates t ht

def totalMPMCost (inst : MetricMPMInstance)
    (mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) : Nat :=
  totalMatchingCostAux inst mates inst.T (Nat.le_refl inst.T) +
  inst.M * totalTransitionPairsAux inst mates (inst.T - 1) (by
    have hT := inst.hT
    omega)

-- =========================================================================
-- Prefix-Free Binary Encoding & Schedule Output Decoding
-- =========================================================================

def encodeNatRowAux (n : Nat) (f : Fin n → Nat) : (j : Nat) → j ≤ n → List Bool
  | 0, _ => []
  | j + 1, hj => encodeNatRowAux n f j (Nat.le_of_succ_le hj) ++ encodeNatPF (f ⟨j, hj⟩)

def encodeNatMatrixAux (n : Nat) (m : Fin n → Fin n → Nat) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi =>
    encodeNatMatrixAux n m i (Nat.le_of_succ_le hi) ++
    encodeNatRowAux n (m ⟨i, hi⟩) n (Nat.le_refl n)

def encodeStageMatricesAux (inst : MetricMPMInstance) : (t : Nat) → t ≤ inst.T → List Bool
  | 0, _ => []
  | t + 1, ht =>
    encodeStageMatricesAux inst t (Nat.le_of_succ_le ht) ++
    encodeNatMatrixAux (2 * inst.halfN) (inst.c ⟨t, ht⟩) (2 * inst.halfN) (Nat.le_refl _)

def encodeTC1320PF (inst : MetricMPMInstance) : List Bool :=
  encodeNatPF inst.halfN ++
  encodeNatPF inst.T ++
  encodeNatPF inst.M ++
  encodeStageMatricesAux inst inst.T (Nat.le_refl inst.T)

def listGetD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD xs k

def allLt : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, bound => decide (x < bound) && allLt xs bound

def decodeSchedule (inst : MetricMPMInstance) (bits : List Bool) :
    Option (Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN)) :=
  match decodeNatListPF? bits with
  | none => none
  | some xs =>
    let n := 2 * inst.halfN
    if xs.length = inst.T * n then
      if allLt xs n = true then
        some (fun t u =>
          let idx := t.val * n + u.val
          let raw := listGetD xs idx
          ⟨raw % n, Nat.mod_lt raw (Nat.mul_pos (Nat.zero_lt_succ 1) inst.hHalfN)⟩)
      else none
    else none

/-- Open Problem TC1320 (`LIPIcs.SWAT.2018.7`, Section 5 Conclusions):
    Does there exist a polynomial-time constant-factor approximation algorithm for
    Metric Minimum Multistage Perfect Matching (`Metric-Min-MPM`) when `T > 3`? -/
def TC1320_MetricMinMPMConstApprox : Prop :=
  ∃ (alpha : Nat) (tm : DetOutTM) (c d : Nat),
    1 ≤ alpha ∧
    ∀ inst : MetricMPMInstance,
      let inp := encodeTC1320PF inst
      ∃ out : List Bool,
        runDetOut tm inp (polyBound c d inp.length) = some out ∧
        ∃ mates : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN),
          decodeSchedule inst out = some mates ∧
          IsMatchingSchedule inst mates ∧
          ∀ opt : Fin inst.T → Fin (2 * inst.halfN) → Fin (2 * inst.halfN),
            IsMatchingSchedule inst opt →
            totalMPMCost inst mates ≤ alpha * totalMPMCost inst opt

-- =========================================================================
-- Sanity Witness: 4 Vertices, T = 4 Stages, Transition Weight M = 5
-- =========================================================================

def uniformMetric (_ : Fin 4) (u v : Fin 4) : Nat :=
  if u = v then 0 else 1

def witnessInst : MetricMPMInstance where
  halfN := 2
  hHalfN := Nat.zero_lt_succ 1
  T := 4
  hT := Nat.le_refl 4
  M := 5
  c := uniformMetric
  cZero := by
    intro _ u
    simp [uniformMetric]
  cSymm := by
    intro _ u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu4 : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
    have hv4 : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 := by omega
    rcases hu4 with rfl | rfl | rfl | rfl <;>
    rcases hv4 with rfl | rfl | rfl | rfl <;> rfl
  cTri := by
    intro _ u v w
    dsimp [uniformMetric]
    split
    · exact Nat.zero_le _
    · next h1 =>
      split
      · next h2 =>
        split
        · next h3 => exact False.elim (h1 (h2.trans h3))
        · exact Nat.le_refl 1
      · exact Nat.le_add_right 1 _

def matchingA (u : Fin 4) : Fin 4 :=
  match u.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨2, by omega⟩

def matchingB (u : Fin 4) : Fin 4 :=
  match u.val with
  | 0 => ⟨2, by omega⟩
  | 2 => ⟨0, by omega⟩
  | 1 => ⟨3, by omega⟩
  | _ => ⟨1, by omega⟩

def staticSchedule (_ : Fin 4) : Fin 4 → Fin 4 := matchingA

def switchSchedule (t : Fin 4) : Fin 4 → Fin 4 :=
  if t.val = 1 then matchingB else matchingA

private theorem fin4_eq_cases (u : Fin 4) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  rcases u with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => exact False.elim (by omega)

private theorem matchingA_pm : IsPerfectMatching matchingA := by
  refine ⟨?_, ?_⟩
  · intro u
    rcases fin4_eq_cases u with rfl | rfl | rfl | rfl <;> decide
  · intro u
    rcases fin4_eq_cases u with rfl | rfl | rfl | rfl <;> rfl

private theorem matchingB_pm : IsPerfectMatching matchingB := by
  refine ⟨?_, ?_⟩
  · intro u
    rcases fin4_eq_cases u with rfl | rfl | rfl | rfl <;> decide
  · intro u
    rcases fin4_eq_cases u with rfl | rfl | rfl | rfl <;> rfl

theorem tc1320_sanity_witness :
    IsMatchingSchedule witnessInst staticSchedule ∧
    IsMatchingSchedule witnessInst switchSchedule ∧
    totalMPMCost witnessInst staticSchedule = 8 ∧
    totalMPMCost witnessInst switchSchedule = 28 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro _
    exact matchingA_pm
  · intro t
    dsimp [switchSchedule]
    split
    · exact matchingB_pm
    · exact matchingA_pm

end DriveCurated.Batch265.TC1320
