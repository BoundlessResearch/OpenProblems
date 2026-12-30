/-!
Open Problem TC1293 (`arXiv:2611.03906v1`, Section 6 Question 4, p. 20):
What is the computational complexity of deciding exact Proper Conflict-Free (PCF)
`k`-colorability on convex bipartite graphs when `k` is part of the input (where
an `n^{O(log n)}` algorithm is known, leaving polynomial-time vs NP-hardness open)?

Primary Source:
- Kamal Santra,
  "Proper Conflict-Free Coloring on Structured Graph Classes: Bounds, Exact
   Algorithms, and Hardness",
  arXiv:2611.03906v1 [cs.DM], Nov 2, 2026, Sections 2, 5.2, and 6.
-/

namespace DriveCurated.Batch259.TC1293

-- =========================================================================
-- Prefix-Free Binary Encoding & Deterministic Halting Turing Machine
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
-- Convex Bipartite Graphs & Proper Conflict-Free Coloring
-- =========================================================================

structure SimpleGraph : Type where
  numVerts : Nat
  nonempty : 0 < numVerts
  adj : Fin numVerts → Fin numVerts → Bool
  irrefl : ∀ v : Fin numVerts, adj v v = false
  symm : ∀ u v : Fin numVerts, adj u v = adj v u

def getFinAt {n : Nat} : List (Fin n) → Nat → Option (Fin n)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getFinAt xs k

def memFin {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | y :: ys => decide (x = y) || memFin x ys

def noDupFin {n : Nat} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(memFin x xs) && noDupFin xs

/-- A bipartition `(X, Y)` of `G` such that `X` possesses a linear ordering `xs` in which
    every vertex `y in Y` has a consecutive neighborhood `N_G(y)` (`arXiv:2611.03906v1`, Sec. 2). -/
def IsConvexBipartite (G : SimpleGraph) : Prop :=
  ∃ (inX : Fin G.numVerts → Bool) (xs : List (Fin G.numVerts)),
    (∀ u v : Fin G.numVerts, G.adj u v = true → inX u ≠ inX v) ∧
    noDupFin xs = true ∧
    (∀ v : Fin G.numVerts, inX v = true ↔ v ∈ xs) ∧
    ∀ y : Fin G.numVerts, inX y = false →
      ∀ i j m : Nat, i ≤ j → j ≤ m →
        ∀ ui uj um : Fin G.numVerts,
          getFinAt xs i = some ui →
          getFinAt xs j = some uj →
          getFinAt xs m = some um →
          G.adj ui y = true → G.adj um y = true → G.adj uj y = true

/-- A proper conflict-free `k`-coloring of `G`: adjacent vertices have distinct colors,
    and every non-isolated vertex has at least one neighbor whose color appears
    uniquely in its open neighborhood (`arXiv:2611.03906v1`, Section 1). -/
def IsPCFColoring (G : SimpleGraph) (k : Nat) (col : Fin G.numVerts → Nat) : Prop :=
  (∀ v : Fin G.numVerts, col v < k) ∧
  (∀ u v : Fin G.numVerts, G.adj u v = true → col u ≠ col v) ∧
  (∀ v : Fin G.numVerts, (∃ u : Fin G.numVerts, G.adj v u = true) →
    ∃ w : Fin G.numVerts, G.adj v w = true ∧
      ∀ w' : Fin G.numVerts, G.adj v w' = true → col w' = col w → w' = w)

def PCFColorable (G : SimpleGraph) (k : Nat) : Prop :=
  ∃ col : Fin G.numVerts → Nat, IsPCFColoring G k col

-- =========================================================================
-- Prefix-Free Binary Encoding & Open Problem Statement (`in P`)
-- =========================================================================

def adjRowCol (G : SimpleGraph) (r : Nat) : Nat → List Bool
  | 0 => []
  | s + 1 =>
    let b :=
      if hr : r < G.numVerts then
        if hs : s < G.numVerts then G.adj ⟨r, hr⟩ ⟨s, hs⟩ else false
      else false
    adjRowCol G r s ++ [b]

def adjRowsAux (G : SimpleGraph) : Nat → List (List Bool)
  | 0 => []
  | r + 1 => adjRowsAux G r ++ [adjRowCol G r G.numVerts]

def adjRows (G : SimpleGraph) : List (List Bool) :=
  adjRowsAux G G.numVerts

def encodeTC1293PF (G : SimpleGraph) (k : Nat) : List Bool :=
  encodeNatPF G.numVerts ++
  encodeListPF (encodeListPF encodeBoolPF) (adjRows G) ++
  encodeNatPF k

/-- Open Problem TC1293 (`arXiv:2611.03906v1`, Section 6, Question 4):
    Is deciding exact proper conflict-free `k`-colorability on convex bipartite
    graphs solvable in deterministic polynomial time (`P`)? -/
def TC1293_ConvexBipartitePCFInP : Prop :=
  ∃ (tm : DetTM) (c d : Nat),
    ∀ (G : SimpleGraph) (k : Nat),
      IsConvexBipartite G →
      let inp := encodeTC1293PF G k
      ∃ b : Bool,
        runDet tm inp (polyBound c d inp.length) = some b ∧
        (PCFColorable G k ↔ b = true)

-- =========================================================================
-- Sanity Witness: 3-Vertex Path `P_3` (`chi_pcf(P_3) = 3`)
-- =========================================================================

def tc1293Path3 : SimpleGraph :=
  { numVerts := 3
    nonempty := (Nat.zero_lt_succ 2),
    adj := fun u v =>
      (decide (u.val = 0 ∧ v.val = 1)) || (decide (u.val = 1 ∧ v.val = 0)) ||
      (decide (u.val = 1 ∧ v.val = 2)) || (decide (u.val = 2 ∧ v.val = 1))
    irrefl := by
      intro v
      rcases v with ⟨vv, hv⟩
      have h : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
      rcases h with rfl | rfl | rfl <;> rfl
    symm := by
      intro u v
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
      rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> rfl }

theorem tc1293_sanity_witness :
    IsConvexBipartite tc1293Path3 ∧ PCFColorable tc1293Path3 3 := by
  refine ⟨⟨fun v => decide (v.val ≠ 1),
      [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)⟩],
      ?_, rfl, ?_, ?_⟩,
    fun v => v.val, fun v => v.isLt, ?_, ?_⟩
  · intro u v huv
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    dsimp [tc1293Path3] at hu hv
    have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
    rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
    · cases huv
    · intro hd; cases hd
    · cases huv
    · intro hd; cases hd
    · cases huv
    · intro hd; cases hd
    · cases huv
    · intro hd; cases hd
    · cases huv
  · intro v
    rcases v with ⟨vv, hv⟩
    dsimp [tc1293Path3] at hv
    have h : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
    · constructor
      · intro hd; cases hd
      · intro hm
        have hmem : ∀ {x : Fin 3},
            x ∈ [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ Nat.zero_lt_one)⟩] →
            x.val = 0 ∨ x.val = 2 := by
          intro x hx
          cases hx with
          | head => exact Or.inl rfl
          | tail _ hx2 =>
            cases hx2 with
            | head => exact Or.inr rfl
            | tail _ hx3 => cases hx3
        rcases hmem hm with h0 | h2
        · cases h0
        · cases h2
    · exact ⟨fun _ => List.Mem.tail _ (List.Mem.head _), fun _ => rfl⟩
  · intro y hy i j m hij hjm ui uj um hi hj hm hadj1 hadj3
    rcases y with ⟨yv, hyl⟩
    dsimp [tc1293Path3] at hyl
    have h : yv = 0 ∨ yv = 1 ∨ yv = 2 := by omega
    rcases h with rfl | rfl | rfl
    · cases hy
    · match j with
      | 0 =>
        cases hj
        rfl
      | 1 =>
        cases hj
        rfl
      | _ + 2 => cases hj
    · cases hy
  · intro u v huv
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    dsimp [tc1293Path3] at hu hv
    have h : (uv = 0 ∨ uv = 1 ∨ uv = 2) ∧ (vv = 0 ∨ vv = 1 ∨ vv = 2) := by omega
    rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
    · cases huv
    · intro hc; cases hc
    · cases huv
    · intro hc; cases hc
    · cases huv
    · intro hc; cases hc
    · cases huv
    · intro hc; cases hc
    · cases huv
  · intro v _
    rcases v with ⟨vv, hv⟩
    dsimp [tc1293Path3] at hv
    have h : vv = 0 ∨ vv = 1 ∨ vv = 2 := by omega
    rcases h with rfl | rfl | rfl
    · refine ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, rfl, ?_⟩
      intro w' hw' _
      rcases w' with ⟨wv, hwl⟩
      dsimp [tc1293Path3] at hwl
      have hw : wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
      rcases hw with rfl | rfl | rfl
      · cases hw'
      · rfl
      · cases hw'
    · refine ⟨⟨0, Nat.zero_lt_succ 2⟩, rfl, ?_⟩
      intro w' hw' hcol
      rcases w' with ⟨wv, hwl⟩
      dsimp [tc1293Path3] at hwl
      have hw : wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
      rcases hw with rfl | rfl | rfl
      · rfl
      · cases hw'
      · cases hcol
    · refine ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, rfl, ?_⟩
      intro w' hw' _
      rcases w' with ⟨wv, hwl⟩
      dsimp [tc1293Path3] at hwl
      have hw : wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
      rcases hw with rfl | rfl | rfl
      · cases hw'
      · rfl
      · cases hw'

end DriveCurated.Batch259.TC1293
