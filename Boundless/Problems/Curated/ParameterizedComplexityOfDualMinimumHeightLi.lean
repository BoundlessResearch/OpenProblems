import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Notation

/-!
# TC1110: Parameterized Complexity of Dual Minimum Height Lineal Topology (Dual MinHLT)

Primary source:
  Lars Jaffke, Paloma T. de Lima, Wojciech Nadara, and Emmanuel Sam,
  "A Parameterized Complexity Analysis of Bounded Height Depth-first Search Trees",
  arXiv:2502.16723 [cs.DS] (23 Feb 2025), Abstract & Section 7 (Conclusion).
  URL: https://arxiv.org/abs/2502.16723

Open question context:
  Whether Dual MinHLT (deciding if an `n`-vertex simple graph admits a DFS tree / lineal
  topology of vertex-height at most `n - k`) is fixed-parameter tractable (`FPT`) parameterized
  by `k` on general graphs (Section 7, Conjecture 2 conjectures that `DualMinHLT` is `W[1]`-hard).

Formalization notes:
  - Uses the exact `DFSTree`, `isLineal`, and `heightLe (n - k)` definitions with `rootDepth = 1`
    (measuring height by vertex count along root-to-leaf paths).
  - Replaces any bounded-workspace machine defect with a genuine deterministic finite-state
    Turing machine over an unbounded two-way tape (`Tape`, `Table q`, `runTM`), requiring both a
    Turing-computable parameter bound `f : ℕ → ℕ` (`IsComputableNatFun f`) and a halting time
    bound `steps ≤ f inst.k * (inst.n + 1) ^ c` on `encodeDualMinHLT inst`.
  - Sanity theorems `path3Inst_hasDualMinHLT` and `k3Inst_not_hasDualMinHLT` certify the
    `n = 3, k = 1` boundary (`P_3` admits a height-`2` DFS tree rooted at degree-`2` center;
    `K_3` forces any DFS tree of `K_3` to be a path of height `3 > 2`).
-/

namespace DriveCurated.Batch213.TC1110

/-! ### Lineal Topologies (DFS Trees) and Dual MinHLT Instances -/

/-- Boolean adjacency matrix representation of a finite graph on `n` vertices. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- A graph is simple if it has no self-loops and its adjacency matrix is symmetric. -/
def Simple {n : ℕ} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- A rooted spanning tree (DFS tree / lineal topology candidate) of `G`, where the root has
depth `1` and every non-root vertex attaches via an edge of `G` to its parent at depth `+1`. -/
structure DFSTree {n : ℕ} (G : Graph n) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → ℕ
  rootSelf : parent root = root
  rootDepth : depth root = 1
  parentEdge : ∀ v : Fin n, v ≠ root → G v (parent v) = true
  depthStep : ∀ v : Fin n, v ≠ root → depth v = depth (parent v) + 1

/-- Iterate the `parent` pointer `d` steps upward from `v`. -/
def DFSTree.ancestorSteps {n : ℕ} {G : Graph n} (T : DFSTree G) : ℕ → Fin n → Fin n
  | 0, v => v
  | d + 1, v => T.parent (T.ancestorSteps d v)

/-- `u` is an ancestor of `v` in `T` if `u` is reached within at most `n` parent steps. -/
def DFSTree.isAncestor {n : ℕ} {G : Graph n} (T : DFSTree G) (u v : Fin n) : Prop :=
  ∃ d ≤ n, T.ancestorSteps d v = u

/-- Every edge of `G` joins an ancestor and a descendant in `T` (no cross edges). -/
def DFSTree.isLineal {n : ℕ} {G : Graph n} (T : DFSTree G) : Prop :=
  ∀ u v : Fin n, G u v = true → T.isAncestor u v ∨ T.isAncestor v u

/-- Every vertex in `T` lies at vertex-depth at most `h` (root at depth `1`). -/
def DFSTree.heightLe {n : ℕ} {G : Graph n} (T : DFSTree G) (h : ℕ) : Prop :=
  ∀ v : Fin n, T.depth v ≤ h

/-- Instance of Dual Minimum Height Lineal Topology. -/
structure DualMinHLTInstance where
  n : ℕ
  k : ℕ
  G : Graph n

/-- Valid Dual MinHLT instances require `2 ≤ n`, `1 ≤ k < n`, and a simple graph `G`. -/
def DualMinHLTInstance.isValid (inst : DualMinHLTInstance) : Prop :=
  2 ≤ inst.n ∧ 1 ≤ inst.k ∧ inst.k < inst.n ∧ Simple inst.G

/-- Positive answer iff `inst.G` admits a lineal topology of vertex-height at most `n - k`. -/
def hasDualMinHLT (inst : DualMinHLTInstance) : Prop :=
  ∃ T : DFSTree inst.G, T.isLineal ∧ T.heightLe (inst.n - inst.k)

/-! ### Standalone Unbounded-Tape Deterministic Turing Machine and Prefix-Free Encoding -/

/-- Tape cell alphabet (`none` denotes blank). -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells strictly left of head (nearest first) and from head right. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Read the cell currently under the tape head. -/
def headCell (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Write `write` under the tape head and move one cell left (`false`) or right (`true`). -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then
    ⟨write :: t.left, t.right.tail⟩
  else
    match t.left with
    | [] => ⟨[], none :: write :: t.right.tail⟩
    | c :: cs => ⟨cs, c :: write :: t.right.tail⟩

/-- Deterministic TM instruction with `q + 1` control states. -/
inductive Instruction (q : ℕ) where
  | halt
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Finite-state transition table. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Instruction q

/-- Initial tape holding input `x : List Bool`, head positioned at cell `0`. -/
def initTape (x : List Bool) : Tape :=
  ⟨[], x.map some⟩

/-- Read contiguous output bits rightward from the head until the first blank cell `none`. -/
def readTapeOutput : List Cell → List Bool
  | some b :: rest => b :: readTapeOutput rest
  | _ => []

/-- Execute TM `m` up to `fuel` steps, returning `some out` when `.halt` is reached. -/
def runTM {q : ℕ} (m : Table q) : ℕ → Fin (q + 1) → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, state, tape =>
      match m state (headCell tape) with
      | .halt => some (readTapeOutput tape.right)
      | .step next write dir => runTM m fuel next (move tape write dir)

/-- Prefix-free unary encoding `1^k 0` of a natural number `k`. -/
def encodeNat (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- Encode row `u` of `G` across columns `< j`. -/
def encodeGraphRow {n : ℕ} (G : Graph n) (u : Fin n) : ℕ → List Bool
  | 0 => []
  | j + 1 =>
      let rest := encodeGraphRow G u j
      if h : j < n then G u ⟨j, h⟩ :: rest else rest

/-- Encode rows `< i` of the `n × n` adjacency matrix of `G`. -/
def encodeGraphAux {n : ℕ} (G : Graph n) : ℕ → List Bool
  | 0 => []
  | i + 1 =>
      let rest := encodeGraphAux G i
      if h : i < n then encodeGraphRow G ⟨i, h⟩ n ++ rest else rest

/-- Polynomial-length (`O(n^2)`) injective bitstring encoding of a `DualMinHLTInstance`. -/
def encodeDualMinHLT (inst : DualMinHLTInstance) : List Bool :=
  encodeNat inst.n ++ encodeNat inst.k ++ encodeGraphAux inst.G inst.n

/-- A TM `m` halts on `x` and outputs `y`. -/
def TMComputes {q : ℕ} (m : Table q) (x y : List Bool) : Prop :=
  ∃ steps : ℕ, runTM m steps ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = some y

/-- A function `f : ℕ → ℕ` is Turing-computable if some halting TM maps `encodeNat k` to
`encodeNat (f k)` for every `k : ℕ`. -/
def IsComputableNatFun (f : ℕ → ℕ) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ k : ℕ, TMComputes m (encodeNat k) (encodeNat (f k))

/-! ### Formal Open Problem Statement -/

/-- `DualMinHLTParameterizedComplexity` asserts that Dual MinHLT is in `FPT` parameterized by
`k`: there exist a deterministic halting Turing machine `m`, a Turing-computable parameter
function `f : ℕ → ℕ`, and a constant exponent `c : ℕ` such that for every valid instance
`inst`, `m` halts in at most `f inst.k * (inst.n + 1) ^ c` steps on `encodeDualMinHLT inst`
and outputs `[true]` iff `hasDualMinHLT inst` (and `[false]` otherwise). -/
def DualMinHLTParameterizedComplexity : Prop :=
  ∃ (q : ℕ) (m : Table q) (f : ℕ → ℕ) (c : ℕ),
    IsComputableNatFun f ∧
    ∀ inst : DualMinHLTInstance, inst.isValid →
      ∃ (b : Bool) (steps : ℕ),
        steps ≤ f inst.k * (inst.n + 1) ^ c ∧
        runTM m steps ⟨0, Nat.zero_lt_succ q⟩ (initTape (encodeDualMinHLT inst)) = some [b] ∧
        (b = true ↔ hasDualMinHLT inst)

/-! ### Sanity Checks (`n = 3, k = 1` on `P_3` and `K_3`) -/

private theorem fin3_cases (P : Fin 3 → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) :
    ∀ x : Fin 3, P x := by
  rintro ⟨x, hx⟩
  match x with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => exact absurd hx (by omega)

/-- 3-vertex path graph `0 - 1 - 2`. -/
def path3Graph (u v : Fin 3) : Bool :=
  (decide (u.val = 0) && decide (v.val = 1)) ||
  (decide (u.val = 1) && decide (v.val = 0)) ||
  (decide (u.val = 1) && decide (v.val = 2)) ||
  (decide (u.val = 2) && decide (v.val = 1))

/-- `P_3` with `n = 3, k = 1` (target height `3 - 1 = 2`). -/
def path3Inst : DualMinHLTInstance where
  n := 3
  k := 1
  G := path3Graph

theorem path3Inst_valid : path3Inst.isValid := by
  refine ⟨by dsimp [path3Inst]; omega, by dsimp [path3Inst]; omega,
    by dsimp [path3Inst]; omega, ⟨?_, ?_⟩⟩
  · apply fin3_cases <;> rfl
  · apply fin3_cases <;> apply fin3_cases <;> rfl

/-- Lineal DFS tree of `P_3` rooted at vertex `1`, giving vertex-height `2 = 3 - 1`. -/
def path3DFSTree : DFSTree path3Graph where
  root := ⟨1, by omega⟩
  parent := fun _ => ⟨1, by omega⟩
  depth := fun v => if v.val = 1 then 1 else 2
  rootSelf := rfl
  rootDepth := rfl
  parentEdge := by
    apply fin3_cases
    · intro _; rfl
    · intro h; exact absurd rfl h
    · intro _; rfl
  depthStep := by
    apply fin3_cases
    · intro _; rfl
    · intro h; exact absurd rfl h
    · intro _; rfl

theorem path3Inst_hasDualMinHLT : hasDualMinHLT path3Inst := by
  refine ⟨path3DFSTree, ?_, ?_⟩
  · dsimp [DFSTree.isLineal]
    apply fin3_cases <;> apply fin3_cases <;> intro h
    · exact Bool.noConfusion h
    · right; exact ⟨1, by dsimp [path3Inst]; omega, rfl⟩
    · exact Bool.noConfusion h
    · left; exact ⟨1, by dsimp [path3Inst]; omega, rfl⟩
    · exact Bool.noConfusion h
    · left; exact ⟨1, by dsimp [path3Inst]; omega, rfl⟩
    · exact Bool.noConfusion h
    · right; exact ⟨1, by dsimp [path3Inst]; omega, rfl⟩
    · exact Bool.noConfusion h
  · dsimp [DFSTree.heightLe]
    apply fin3_cases <;> dsimp [path3DFSTree, path3Inst] <;> omega

/-- Complete graph `K_3` on 3 vertices. -/
def k3Graph (u v : Fin 3) : Bool :=
  decide (u.val ≠ v.val)

/-- `K_3` with `n = 3, k = 1` (target height `3 - 1 = 2`). -/
def k3Inst : DualMinHLTInstance where
  n := 3
  k := 1
  G := k3Graph

theorem k3Inst_valid : k3Inst.isValid := by
  refine ⟨by dsimp [k3Inst]; omega, by dsimp [k3Inst]; omega,
    by dsimp [k3Inst]; omega, ⟨?_, ?_⟩⟩
  · apply fin3_cases <;> rfl
  · apply fin3_cases <;> apply fin3_cases <;> rfl

private theorem dfsTree_depth_pos {n : ℕ} {G : Graph n} (T : DFSTree G) (v : Fin n) :
    1 ≤ T.depth v := by
  by_cases hv : v = T.root
  · subst hv; rw [T.rootDepth]; exact Nat.le_refl 1
  · rw [T.depthStep v hv]; omega

private theorem dfsTree_depth_eq_one_iff {n : ℕ} {G : Graph n} (T : DFSTree G) (v : Fin n) :
    T.depth v = 1 ↔ v = T.root := by
  constructor
  · intro h
    by_cases hv : v = T.root
    · exact hv
    · have hp := dfsTree_depth_pos T (T.parent v)
      rw [T.depthStep v hv] at h
      omega
  · rintro rfl
    exact T.rootDepth

private theorem ancestorSteps_succ_eq_root {n : ℕ} {G : Graph n} (T : DFSTree G)
    {v : Fin n} (hp : T.parent v = T.root) :
    ∀ d : ℕ, T.ancestorSteps (d + 1) v = T.root
  | 0 => by simp [DFSTree.ancestorSteps, hp]
  | d + 1 => by
      change T.parent (T.ancestorSteps (d + 1) v) = T.root
      rw [ancestorSteps_succ_eq_root T hp d, T.rootSelf]

private theorem k3_pair_contradiction (T : DFSTree k3Graph) (hLin : T.isLineal)
    (hH : T.heightLe 2) (a b : Fin 3)
    (ha : a ≠ T.root) (hb : b ≠ T.root) (hab : a ≠ b) (he : k3Graph a b = true) : False := by
  have parent_eq_root : ∀ v : Fin 3, v ≠ T.root → T.parent v = T.root := by
    intro v hv
    have hv2 : T.depth v ≤ 2 := hH v
    rw [T.depthStep v hv] at hv2
    have hp1 : 1 ≤ T.depth (T.parent v) := dfsTree_depth_pos T (T.parent v)
    exact (dfsTree_depth_eq_one_iff T (T.parent v)).mp (by omega)
  have hpa : T.parent a = T.root := parent_eq_root a ha
  have hpb : T.parent b = T.root := parent_eq_root b hb
  rcases hLin a b he with ⟨d, _, hanc⟩ | ⟨d, _, hanc⟩
  · cases d with
    | zero => exact hab hanc.symm
    | succ d =>
        rw [ancestorSteps_succ_eq_root T hpb d] at hanc
        exact ha hanc.symm
  · cases d with
    | zero => exact hab hanc
    | succ d =>
        rw [ancestorSteps_succ_eq_root T hpa d] at hanc
        exact hb hanc.symm

theorem k3Inst_not_hasDualMinHLT : ¬ hasDualMinHLT k3Inst := by
  rintro ⟨T, hLin, hH⟩
  have hH2 : T.heightLe 2 := hH
  have hcase : ∀ r : Fin 3, T.root = r → False := by
    apply fin3_cases
    · intro hr
      exact k3_pair_contradiction T hLin hH2 ⟨1, by omega⟩ ⟨2, by omega⟩
        (by rw [hr]; simp) (by rw [hr]; simp) (by simp) rfl
    · intro hr
      exact k3_pair_contradiction T hLin hH2 ⟨0, by omega⟩ ⟨2, by omega⟩
        (by rw [hr]; simp) (by rw [hr]; simp) (by simp) rfl
    · intro hr
      exact k3_pair_contradiction T hLin hH2 ⟨0, by omega⟩ ⟨1, by omega⟩
        (by rw [hr]; simp) (by rw [hr]; simp) (by simp) rfl
  exact hcase T.root rfl

end DriveCurated.Batch213.TC1110
