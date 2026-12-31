/-!
Open Problem TC1313 (`LIPIcs.ESA.2024.36` / `arXiv:2407.04614`, Section 1 Obstacle 2 & Section 6):
Given an `n`-point finite metric space `M` (`n >= 2`), is there an `epsilon > 0` and a
polynomial-time algorithm that constructs a spanning tree `T` on `M` achieving an
`O(n^{1 - epsilon})`-approximation to the minimum dilation spanning tree problem?

Note on scope:
- `arXiv:2609.08990v2` (Nov 2026) resolved the Euclidean plane `R^2` case (`O~(n^{14/15})`-approx),
  whereas higher Euclidean dimensions and general finite metric spaces `M` remain open.
- Finite rational distance metrics scale without changing dilation ratios to positive
  integer-valued finite metrics (`dist : Fin n -> Fin n -> Nat`).

Primary Source:
- Kevin Buchin, Maike Buchin, Joachim Gudmundsson, and Sampson Wong,
  "Bicriteria Approximation for Minimum Dilation Graph Augmentation",
  32nd Annual European Symposium on Algorithms (ESA 2024),
  LIPIcs Vol. 308, Article 36 (arXiv:2407.04614), Section 1 (Problem 1, Obstacle 2) and Section 6.
-/

namespace DriveCurated.Batch264.TC1313

-- =========================================================================
-- Core List Helpers and Prefix-Free Binary Encoding
-- =========================================================================

def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def mapList {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: mapList f xs

def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

def listOfFinAux : (n i : Nat) → i ≤ n → List (Fin n)
  | _, 0, _ => []
  | n, i + 1, h => listOfFinAux n i (Nat.le_of_succ_le h) ++ [⟨i, h⟩]

def listOfFin (n : Nat) : List (Fin n) :=
  listOfFinAux n n (Nat.le_refl n)

def natBitsFuel : Nat → Nat → List Bool
  | _, 0 => []
  | 0, _ + 1 => []
  | n + 1, fuel + 1 =>
    decide ((n + 1) % 2 = 1) :: natBitsFuel ((n + 1) / 2) fuel

/-- Self-delimiting binary encoding of natural numbers. -/
def encodeNatPF (n : Nat) : List Bool :=
  concatMap (fun b => [false, b]) (natBitsFuel n (n + 1)) ++ [true]

-- =========================================================================
-- Standalone Core Lean 4 Deterministic Turing Machine Model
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

-- =========================================================================
-- Finite Metric Spaces, Spanning Trees, and Dilation
-- =========================================================================

/-- Finite positive integer-valued metric space on `n >= 2` points
    (representing scaled rational metrics without altering dilation ratios). -/
structure FiniteMetric : Type where
  numPts : Nat
  hPts : 2 ≤ numPts
  dist : Fin numPts → Fin numPts → Nat
  dist_zero : ∀ u : Fin numPts, dist u u = 0
  dist_pos : ∀ u v : Fin numPts, u ≠ v → 0 < dist u v
  dist_symm : ∀ u v : Fin numPts, dist u v = dist v u
  dist_tri : ∀ u v w : Fin numPts, dist u w ≤ dist u v + dist v w

structure SimpleGraph (n : Nat) : Type where
  adj : Fin n → Fin n → Bool

def IsSimpleGraph {n : Nat} (G : SimpleGraph n) : Prop :=
  (∀ u : Fin n, G.adj u u = false) ∧
  (∀ u v : Fin n, G.adj u v = G.adj v u)

inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Walk G u u
  | step {u v w : Fin n} : G.adj u v = true → Walk G v w → Walk G u w

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Walk G u v

def treeEdgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  countTrue
    (concatMap
      (fun u => mapList (fun v => decide (u.val < v.val) && G.adj u v) (listOfFin n))
      (listOfFin n))

/-- A spanning tree on `n` vertices is a connected simple graph with `n - 1` undirected edges. -/
def IsSpanningTree {n : Nat} (T : SimpleGraph n) : Prop :=
  IsSimpleGraph T ∧ IsConnected T ∧ treeEdgeCount T = n - 1

inductive TreeWalk {n : Nat} (T : SimpleGraph n) : Fin n → Fin n → List (Fin n) → Prop where
  | single (u : Fin n) : TreeWalk T u u [u]
  | step {u v w : Fin n} {rest : List (Fin n)} :
      T.adj u v = true → TreeWalk T v w rest → TreeWalk T u w (u :: rest)

def walkLen (M : FiniteMetric) : List (Fin M.numPts) → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: rest => M.dist u v + walkLen M (v :: rest)

/-- `HasDilation M T num den` holds iff for every distinct pair `u != v`, the shortest
    tree path distance `d_T(u, v)` is at most `(num / den) * d_M(u, v)`. -/
def HasDilation (M : FiniteMetric) (T : SimpleGraph M.numPts) (num den : Nat) : Prop :=
  ∀ u v : Fin M.numPts, u ≠ v →
    ∃ p : List (Fin M.numPts),
      TreeWalk T u v p ∧ walkLen M p * den ≤ num * M.dist u v

def encodeMetricPF (M : FiniteMetric) : List Bool :=
  let vs := listOfFin M.numPts
  encodeNatPF M.numPts ++
    concatMap (fun u => concatMap (fun v => encodeNatPF (M.dist u v)) vs) vs

def encodeAdjBits {n : Nat} (T : SimpleGraph n) : List Bool :=
  let vs := listOfFin n
  concatMap (fun u => mapList (fun v => T.adj u v) vs) vs

/-- Open Problem TC1313 (`LIPIcs.ESA.2024.36`, Obstacle 2 / Sec. 6):
    Does there exist `epsilon = 1 / k > 0` (`k >= 2`) and a deterministic polynomial-time
    algorithm computing a spanning tree `T` on any `n`-point finite metric `M` (`n >= 2`)
    with dilation at most `c * n^{1 - 1/k} * OPT(M)`? -/
def SublinearMetricDilationTreeApprox : Prop :=
  ∃ (tm : DetTM) (c0 d c k : Nat),
    0 < c0 ∧ 0 < d ∧ 0 < c ∧ 2 ≤ k ∧
    ∀ M : FiniteMetric,
      let inp := encodeMetricPF M
      ∃ (out : List Bool) (T : SimpleGraph M.numPts) (tNum tDen : Nat),
        runDetOut tm inp (c0 * (inp.length + 2) ^ d) = some out ∧
        out = encodeAdjBits T ∧
        IsSpanningTree T ∧
        0 < tDen ∧
        HasDilation M T tNum tDen ∧
        ∀ (Topt : SimpleGraph M.numPts) (optNum optDen : Nat),
          IsSpanningTree Topt →
          0 < optDen →
          HasDilation M Topt optNum optDen →
          (tNum * optDen) ^ k ≤ c ^ k * M.numPts ^ (k - 1) * (optNum * tDen) ^ k

-- =========================================================================
-- Sanity Witness: 3-Point Uniform Metric and Path Spanning Tree
-- =========================================================================

private def v0 : Fin 3 := ⟨0, by decide⟩
private def v1 : Fin 3 := ⟨1, by decide⟩
private def v2 : Fin 3 := ⟨2, by decide⟩

private theorem fin3_cases (u : Fin 3) : u = v0 ∨ u = v1 ∨ u = v2 := by
  rcases u with ⟨uv, hu⟩
  have h : uv = 0 ∨ uv = 1 ∨ uv = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))

def triangleMetric : FiniteMetric where
  numPts := 3
  hPts := by decide
  dist u v := if u.val = v.val then 0 else 1
  dist_zero u := by simp
  dist_pos u v hne := by
    have h : u.val ≠ v.val := fun h => hne (Fin.ext h)
    simp [h]
  dist_symm u v := by
    split <;> split <;> omega
  dist_tri u v w := by
    split <;> split <;> split <;> omega

def pathTree3 : SimpleGraph 3 where
  adj u v :=
    decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
      (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))

theorem tc1313_sanity_path_tree :
    IsSpanningTree pathTree3 ∧ HasDilation triangleMetric pathTree3 2 1 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, rfl⟩, ?_⟩
  · intro u
    rcases fin3_cases u with rfl | rfl | rfl <;> rfl
  · intro u v
    rcases fin3_cases u with rfl | rfl | rfl <;>
      rcases fin3_cases v with rfl | rfl | rfl <;> rfl
  · intro u v
    rcases fin3_cases u with rfl | rfl | rfl <;>
      rcases fin3_cases v with rfl | rfl | rfl
    · exact Walk.refl v0
    · exact Walk.step rfl (Walk.refl v1)
    · exact Walk.step (rfl : pathTree3.adj v0 v1 = true) (Walk.step rfl (Walk.refl v2))
    · exact Walk.step rfl (Walk.refl v0)
    · exact Walk.refl v1
    · exact Walk.step rfl (Walk.refl v2)
    · exact Walk.step (rfl : pathTree3.adj v2 v1 = true) (Walk.step rfl (Walk.refl v0))
    · exact Walk.step rfl (Walk.refl v1)
    · exact Walk.refl v2
  · intro u v huv
    rcases fin3_cases u with rfl | rfl | rfl <;>
      rcases fin3_cases v with rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · exact ⟨[v0, v1], TreeWalk.step rfl (TreeWalk.single v1), by decide⟩
    · exact ⟨[v0, v1, v2], TreeWalk.step rfl (TreeWalk.step rfl (TreeWalk.single v2)), by decide⟩
    · exact ⟨[v1, v0], TreeWalk.step rfl (TreeWalk.single v0), by decide⟩
    · exact False.elim (huv rfl)
    · exact ⟨[v1, v2], TreeWalk.step rfl (TreeWalk.single v2), by decide⟩
    · exact ⟨[v2, v1, v0], TreeWalk.step rfl (TreeWalk.step rfl (TreeWalk.single v0)), by decide⟩
    · exact ⟨[v2, v1], TreeWalk.step rfl (TreeWalk.single v1), by decide⟩
    · exact False.elim (huv rfl)

end DriveCurated.Batch264.TC1313
