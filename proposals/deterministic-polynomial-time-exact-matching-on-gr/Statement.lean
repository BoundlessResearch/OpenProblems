/-!
Open Problem TC1318 (`LIPIcs.STACS.2024.33`, Section 5 Conclusion; `arXiv:2401.03924`):
Can one find a deterministic polynomial-time algorithm for the Exact Matching
problem on those graph classes where the weak Karzanov property holds
(specifically interval graphs, bipartite interval graphs, strongly chordal
graphs, and bipartite chordal graphs)?

Primary Source:
- Nicolas El Maalouly, Sebastian Haslebacher, and Lasse Wulf,
  "On the Exact Matching Problem in Dense Graphs",
  STACS 2024, LIPIcs vol. 289, pp. 33:1-33:18, Section 2 and Section 5.
-/

namespace DriveCurated.Batch265.TC1318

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
-- Finite Colored Graphs, Perfect Matchings & Weak Karzanov Property
-- =========================================================================

structure ColoredGraph : Type where
  n : Nat
  hVerts : 0 < n
  adj : Fin n → Fin n → Bool
  red : Fin n → Fin n → Bool
  adjIrrefl : ∀ v : Fin n, adj v v = false
  adjSymm : ∀ u v : Fin n, adj u v = adj v u
  redSymm : ∀ u v : Fin n, red u v = red v u
  redSub : ∀ u v : Fin n, red u v = true → adj u v = true

def countPredFinAux (n : Nat) (p : Fin n → Bool) : (i : Nat) → i ≤ n → Nat
  | 0, _ => 0
  | i + 1, hi =>
    countPredFinAux n p i (Nat.le_of_succ_le hi) +
    (if p ⟨i, hi⟩ then 1 else 0)

def countPredFin (n : Nat) (p : Fin n → Bool) : Nat :=
  countPredFinAux n p n (Nat.le_refl n)

def IsPerfectMatching {n : Nat} (adj : Fin n → Fin n → Bool) (m : Fin n → Fin n) : Prop :=
  (∀ u : Fin n, m u ≠ u) ∧
  (∀ u : Fin n, m (m u) = u) ∧
  (∀ u : Fin n, adj u (m u) = true)

def countMatchingRedEdges {n : Nat} (red : Fin n → Fin n → Bool) (m : Fin n → Fin n) : Nat :=
  countPredFin n (fun u => decide (u.val < (m u).val) && red u (m u))

def HasExactMatching (G : ColoredGraph) (k : Nat) : Prop :=
  ∃ m : Fin G.n → Fin G.n,
    IsPerfectMatching G.adj m ∧ countMatchingRedEdges G.red m = k

/-- Karzanov's weak property (`LIPIcs.STACS.2024.33`, Definition 13):
    for any two perfect matchings `m1`, `m2` and integer `k` with
    `r(m1) <= k <= r(m2)`, there is a perfect matching `m3` with `r(m3) in {k, k + 1}`. -/
def HasWeakKarzanov (G : ColoredGraph) : Prop :=
  ∀ (m1 m2 : Fin G.n → Fin G.n) (k : Nat),
    IsPerfectMatching G.adj m1 →
    IsPerfectMatching G.adj m2 →
    countMatchingRedEdges G.red m1 ≤ k →
    k ≤ countMatchingRedEdges G.red m2 →
    ∃ m3 : Fin G.n → Fin G.n,
      IsPerfectMatching G.adj m3 ∧
      (countMatchingRedEdges G.red m3 = k ∨ countMatchingRedEdges G.red m3 = k + 1)

-- =========================================================================
-- The Four Graph Classes (`LIPIcs.STACS.2024.33`, Section 2 & Lemma 14)
-- =========================================================================

/-- Interval graphs (integer closed intervals suffice for any finite graph). -/
def IsIntervalGraph (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ (a b : Fin n → Nat),
    (∀ u : Fin n, a u ≤ b u) ∧
    (∀ u v : Fin n, u ≠ v → (adj u v = true ↔ (a u ≤ b v ∧ a v ≤ b u)))

/-- Bipartite graphs via a two-coloring `side : Fin n -> Bool`. -/
def IsBipartite (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ side : Fin n → Bool, ∀ u v : Fin n, adj u v = true → side u ≠ side v

/-- Bipartite interval graphs (`LIPIcs.STACS.2024.33`, Section 2). -/
def IsBipartiteIntervalGraph (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ (side : Fin n → Bool) (a b : Fin n → Nat),
    (∀ u : Fin n, a u ≤ b u) ∧
    (∀ u v : Fin n, adj u v = true → side u ≠ side v) ∧
    (∀ u v : Fin n, side u ≠ side v → (adj u v = true ↔ (a u ≤ b v ∧ a v ≤ b u)))

def IsCycleOfLen {n : Nat} (adj : Fin n → Fin n → Bool)
    (len : Nat) (hLen : 0 < len) (cyc : Fin len → Fin n) : Prop :=
  (∀ i j : Fin len, i ≠ j → cyc i ≠ cyc j) ∧
  ∀ i : Fin len, adj (cyc i) (cyc ⟨(i.val + 1) % len, Nat.mod_lt _ hLen⟩) = true

def IsCycleChord {n : Nat} (adj : Fin n → Fin n → Bool)
    (len : Nat) (cyc : Fin len → Fin n) (i j : Fin len) : Prop :=
  i ≠ j ∧
  (i.val + 1) % len ≠ j.val ∧
  (j.val + 1) % len ≠ i.val ∧
  adj (cyc i) (cyc j) = true

/-- Strongly chordal graphs (`LIPIcs.STACS.2024.33`, Section 2):
    every cycle of length `>= 4` has a chord, and every even cycle of length `>= 6`
    has an odd chord (chord splitting the cycle into two odd-length paths). -/
def IsStronglyChordalGraph (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ (len : Nat) (hLen : 4 ≤ len) (cyc : Fin len → Fin n),
    IsCycleOfLen adj len (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hLen) cyc →
    ∃ i j : Fin len, IsCycleChord adj len cyc i j) ∧
  (∀ (len : Nat) (hLen : 6 ≤ len) (cyc : Fin len → Fin n),
    len % 2 = 0 →
    IsCycleOfLen adj len (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 5) hLen) cyc →
    ∃ i j : Fin len, IsCycleChord adj len cyc i j ∧ (i.val + j.val) % 2 = 1)

/-- Bipartite chordal graphs (`LIPIcs.STACS.2024.33`, Section 2):
    bipartite graphs in which every cycle of length `>= 6` has a chord. -/
def IsBipartiteChordalGraph (n : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  IsBipartite n adj ∧
  ∀ (len : Nat) (hLen : 6 ≤ len) (cyc : Fin len → Fin n),
    IsCycleOfLen adj len (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 5) hLen) cyc →
    ∃ i j : Fin len, IsCycleChord adj len cyc i j

-- =========================================================================
-- Prefix-Free Binary Encoding & Open Problem Statement
-- =========================================================================

def encodeBoolRowAux (n : Nat) (f : Fin n → Bool) : (j : Nat) → j ≤ n → List Bool
  | 0, _ => []
  | j + 1, hj => encodeBoolRowAux n f j (Nat.le_of_succ_le hj) ++ [f ⟨j, hj⟩]

def encodeBoolMatrixAux (n : Nat) (m : Fin n → Fin n → Bool) : (i : Nat) → i ≤ n → List Bool
  | 0, _ => []
  | i + 1, hi =>
    encodeBoolMatrixAux n m i (Nat.le_of_succ_le hi) ++
    encodeBoolRowAux n (m ⟨i, hi⟩) n (Nat.le_refl n)

def encodeTC1318PF (G : ColoredGraph) (k : Nat) : List Bool :=
  encodeNatPF G.n ++
  encodeNatPF k ++
  encodeBoolMatrixAux G.n G.adj G.n (Nat.le_refl G.n) ++
  encodeBoolMatrixAux G.n G.red G.n (Nat.le_refl G.n)

def DecidesExactMatchingOn (ClassPred : (n : Nat) → (Fin n → Fin n → Bool) → Prop) : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    ∀ (G : ColoredGraph) (k : Nat),
      ClassPred G.n G.adj →
      let inp := encodeTC1318PF G k
      ∃ b : Bool,
        runDet tm inp (polyBound c d inp.length) = some b ∧
        (HasExactMatching G k ↔ b = true)

/-- Open Problem TC1318 (`LIPIcs.STACS.2024.33`, Section 5 Conclusion):
    Does Exact Matching possess a deterministic polynomial-time algorithm on each of
    the four graph classes satisfying the weak Karzanov property (interval graphs,
    bipartite interval graphs, strongly chordal graphs, and bipartite chordal graphs)? -/
def TC1318_ExactMatchingWeakKarzanovClasses : Prop :=
  DecidesExactMatchingOn IsIntervalGraph ∧
  DecidesExactMatchingOn IsBipartiteIntervalGraph ∧
  DecidesExactMatchingOn IsStronglyChordalGraph ∧
  DecidesExactMatchingOn IsBipartiteChordalGraph

-- =========================================================================
-- Sanity Witness: 4-Vertex Diamond Interval Graph with 1 Red Edge `(0, 1)`
-- =========================================================================

def witnessAdj (u v : Fin 4) : Bool :=
  if u = v then false
  else if (u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 0) then false
  else true

def witnessRed (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0)

def witnessGraph : ColoredGraph where
  n := 4
  hVerts := Nat.zero_lt_succ 3
  adj := witnessAdj
  red := witnessRed
  adjIrrefl := by
    intro v
    simp [witnessAdj]
  adjSymm := by
    intro u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu4 : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
    have hv4 : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 := by omega
    rcases hu4 with rfl | rfl | rfl | rfl <;>
    rcases hv4 with rfl | rfl | rfl | rfl <;> rfl
  redSymm := by
    intro u v
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu4 : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
    have hv4 : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 := by omega
    rcases hu4 with rfl | rfl | rfl | rfl <;>
    rcases hv4 with rfl | rfl | rfl | rfl <;> rfl
  redSub := by
    intro u v hred
    rcases u with ⟨uv, hu⟩
    rcases v with ⟨vv, hv⟩
    have hu4 : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
    have hv4 : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 := by omega
    rcases hu4 with rfl | rfl | rfl | rfl <;>
    rcases hv4 with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact rfl
      | exact Bool.noConfusion hred

private theorem fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  rcases u with ⟨uv, hu⟩
  have hu4 : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
  rcases hu4 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

def mateZeroRed (u : Fin 4) : Fin 4 :=
  match u.val with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | _ + 3 => 1

def mateOneRed (u : Fin 4) : Fin 4 :=
  match u.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ + 3 => 2

private theorem witness_red_one_false (k : Nat) :
    (decide (1 < k) && ((1 == 0 && k == 1) || (1 == 1 && k == 0))) = false := by
  cases k with
  | zero => decide
  | succ k' =>
    cases k' with
    | zero => decide
    | succ _ => rfl

private theorem witness_red_two_false (k : Nat) :
    (decide (2 < k) && ((2 == 0 && k == 1) || (2 == 1 && k == 0))) = false := by
  cases (decide (2 < k)) <;> rfl

private theorem witness_red_three_false (k : Nat) :
    (decide (3 < k) && ((3 == 0 && k == 1) || (3 == 1 && k == 0))) = false := by
  cases (decide (3 < k)) <;> rfl

private theorem witness_red_count_le_one (m : Fin 4 → Fin 4) :
    countMatchingRedEdges witnessGraph.red m ≤ 1 := by
  have h1 : ¬ (1 < (m 1).val ∧ m 1 = 0) := by
    rintro ⟨hlt, heq⟩
    rw [heq] at hlt
    exact Nat.not_lt_zero 1 hlt
  simp [countMatchingRedEdges, countPredFin, countPredFinAux, witnessGraph, witnessRed, h1]
  split <;> omega

private theorem mateZeroRed_pm : IsPerfectMatching witnessGraph.adj mateZeroRed := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      (intro h; have hv := congrArg Fin.val h; dsimp [mateZeroRed] at hv; omega)
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl

private theorem mateOneRed_pm : IsPerfectMatching witnessGraph.adj mateOneRed := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      (intro h; have hv := congrArg Fin.val h; dsimp [mateOneRed] at hv; omega)
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl
  · intro u; rcases fin4_cases u with rfl | rfl | rfl | rfl <;> rfl

def witnessIntervalA (u : Fin 4) : Nat :=
  match u.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ + 3 => 2

def witnessIntervalB (u : Fin 4) : Nat :=
  match u.val with
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | _ + 3 => 3

theorem tc1318_sanity_witness :
    IsIntervalGraph witnessGraph.n witnessGraph.adj ∧
    HasWeakKarzanov witnessGraph ∧
    HasExactMatching witnessGraph 0 ∧
    HasExactMatching witnessGraph 1 ∧
    ¬ HasExactMatching witnessGraph 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨witnessIntervalA, witnessIntervalB, ?_, ?_⟩
    · change ∀ u : Fin 4, witnessIntervalA u ≤ witnessIntervalB u
      intro u
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;> decide
    · change ∀ u v : Fin 4, u ≠ v →
        (witnessGraph.adj u v = true ↔
          witnessIntervalA u ≤ witnessIntervalB v ∧ witnessIntervalA v ≤ witnessIntervalB u)
      intro u v huv
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (huv rfl)
      | (clear huv; decide)
  · intro m1 m2 k _ _ _ hk2
    have hle := witness_red_count_le_one m2
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · refine ⟨mateZeroRed, mateZeroRed_pm, Or.inl rfl⟩
    · refine ⟨mateOneRed, mateOneRed_pm, Or.inl rfl⟩
  · exact ⟨mateZeroRed, mateZeroRed_pm, rfl⟩
  · exact ⟨mateOneRed, mateOneRed_pm, rfl⟩
  · rintro ⟨m, _, h2⟩
    have hle := witness_red_count_le_one m
    omega

end DriveCurated.Batch265.TC1318
