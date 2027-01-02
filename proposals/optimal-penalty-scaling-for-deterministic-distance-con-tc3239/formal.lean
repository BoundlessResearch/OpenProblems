-- Standalone Core Lean 4 formalization for TC3239 (zero external dependencies)

namespace CuratedFormal10Batch745D4D6.Common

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

end CuratedFormal10Batch745D4D6.Common

namespace CuratedFormal10Batch745D4D6.Domain6

open CuratedFormal10Batch745D4D6.Common

-- ============================================================================
-- TC3239: Optimal Penalty Scaling for Distance-Constrained Graph Exploration
-- ============================================================================

/-- A simple connected undirected graph with vertex set [0, numV),
    source node 0, eccentricity r >= 6, and explicit edge list. -/
structure LabeledGraphInstance where
  numV : Nat
  edges : List (Nat × Nat)
  eccentricity : Nat
  hV : numV >= 7
  hEcc : eccentricity >= 6
  hEdgesValid : forall e, e ∈ edges -> e.1 < numV ∧ e.2 < numV ∧ e.1 ≠ e.2

def isUndirectedEdge (G : LabeledGraphInstance) (u v : Nat) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

/-- A walk is a list of visited vertices starting at 0 where consecutive pairs are edges. -/
def ValidWalkFrom (G : LabeledGraphInstance) : Nat -> List Nat -> Prop
  | _, [] => True
  | cur, nxt :: rest => isUndirectedEdge G cur nxt ∧ ValidWalkFrom G nxt rest

/-- Every edge of G is traversed at least once in the walk (in either direction). -/
def EdgeTraversedInWalk (u v : Nat) : Nat -> List Nat -> Prop
  | _, [] => False
  | cur, nxt :: rest =>
      ((cur = u ∧ nxt = v) ∨ (cur = v ∧ nxt = u)) ∨ EdgeTraversedInWalk u v nxt rest

def ExploresAllEdges (G : LabeledGraphInstance) (walk : List Nat) : Prop :=
  forall e, e ∈ G.edges -> EdgeTraversedInWalk e.1 e.2 0 walk

/-- Known-path distance constraint with rational slack alpha = alphaNum / alphaDen > 0:
    at every prefix step, there exists a path to source 0 of length L satisfying
    L * alphaDen <= (alphaDen + alphaNum) * r using only edges already traversed. -/
def PathUsesExploredEdges (prefixWalk : List Nat) : Nat -> List Nat -> Prop
  | _, [] => True
  | cur, nxt :: rest =>
      EdgeTraversedInWalk cur nxt 0 prefixWalk ∧ PathUsesExploredEdges prefixWalk nxt rest

def RespectsDistanceConstraint (G : LabeledGraphInstance) (alphaNum alphaDen : Nat) (walk : List Nat) : Prop :=
  forall k : Nat, k <= walk.length ->
    let prefixWalk := walk.take k
    let curNode := if k == 0 then 0 else getAtNat walk (k - 1)
    exists retPath : List Nat,
      ValidWalkFrom G curNode retPath ∧
      PathUsesExploredEdges prefixWalk curNode retPath ∧
      (retPath = [] ∧ curNode = 0 ∨ getAtNat retPath (retPath.length - 1) = 0) ∧
      retPath.length * alphaDen <= (alphaDen + alphaNum) * G.eccentricity

/-- Penalty of an exploration walk: excess edge traversals above |E|. -/
def explorationPenalty (G : LabeledGraphInstance) (walk : List Nat) : Nat :=
  walk.length - G.edges.length

/-- Open Problem TC3239 (Devismes-Dieudonne-Labourel 2024, Section 5):
    Authors prove lower bound Omega(|V|^2 / r^2) while best upper bound is O(|V|^2).
    Does there exist a deterministic exploration strategy (for any fixed alpha = alphaNum/alphaDen > 0)
    that solves distance-constrained exploration on every labeled graph with eccentricity r >= 6
    while achieving worst-case penalty O(|V|^2 / r)? -/
def TC3239_OptimalDistanceConstrainedExplorationPenalty : Prop :=
  forall alphaNum alphaDen : Nat,
    alphaNum >= 1 -> alphaDen >= 1 ->
    exists (c : Nat) (explore : LabeledGraphInstance -> List Nat),
      c >= 1 ∧
      forall G : LabeledGraphInstance,
        let w := explore G
        ValidWalkFrom G 0 w ∧
        ExploresAllEdges G w ∧
        RespectsDistanceConstraint G alphaNum alphaDen w ∧
        explorationPenalty G w * G.eccentricity <= c * (G.numV * G.numV)

theorem sanity_TC3239 :
    let G : LabeledGraphInstance :=
      ⟨7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)], 6, by decide, by decide, by
        intro e he
        simp at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩
    let w := [1, 2, 3, 4, 5, 6]
    ValidWalkFrom G 0 w ∧ ExploresAllEdges G w ∧ explorationPenalty G w = 0 := by
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp),
            Or.inl (by simp), Or.inl (by simp), Or.inl (by simp), trivial⟩
  · intro e he
    simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))

end CuratedFormal10Batch745D4D6.Domain6
