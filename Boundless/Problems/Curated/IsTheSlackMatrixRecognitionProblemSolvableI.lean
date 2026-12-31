import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TC1167: Polynomial-Time Slack Matrix Recognition for 2-Level Polytopes

Primary source:
  Manuel Aprile, Michele Conforti, Yuri Faenza, Samuel Fiorini, Tony Huynh, and Marco Macchia,
  "Slack matrices, k-products, and 2-level polytopes",
  arXiv:2106.12829v1 [math.CO] (24 Jun 2021) / Discrete Applied Mathematics 354 (2024),
  Abstract and Section 1 (Conjecture 3).
  URL: https://arxiv.org/abs/2106.12829

Verbatim open quote (arXiv:2106.12829v1, Abstract & Conjecture 3):
  "Those two classes are special cases of 2-level polytopes, for which we conjecture that the
  slack matrix recognition problem is polynomial-time solvable."
  "Conjecture 3. Given S in {0, 1}^{m x n}, there is an algorithm that is polynomial in m, n
  which correctly determines if S is the slack matrix of a polytope."

Formalization notes:
  - Fixes a fatal trivial-witness flaw in Batch 227 `Domain6_TheoryCS.lean` where
    `IsTwoLevelSlackMatrix` checked only `b i - ⟨A i, V j⟩ ∈ {0, scale}` without requiring
    `conv(V) = {x ∈ aff(V) | A x ≤ b}` or minimal vertices (making every binary matrix pass via
    `d = cols`, `V = I`, `b = 0`, `A = -M`).
  - Uses Mathlib's `convexHull ℝ` and `affineSpan ℝ` to express Section 1's exact polytope slack
    matrix definition (`v` minimal vertices, `conv(v) = {x ∈ aff(v) | A x ≤ b}`, `b_i - A_i v_j = M_{ij}`).
  - Uses a standalone deterministic one-tape Turing machine (`TM`, `InP`) and prefix-free
    row-major binary matrix encoding `encodeBinaryMatrix` of length `Θ(m n)`.
  - Sanity theorems prove `I₂` is a 2-level slack matrix (of `[0, 1] ⊂ ℝ¹`) while the `2 × 2`
    all-zero matrix is not.
-/

namespace DriveCurated.Batch227.TC1167

/-! ### Standalone Deterministic One-Tape Turing Machine (`InP`) -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Single-tape cell alphabet. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one step after writing the current cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `fuel` steps. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        run M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- Polynomial time bound `c * (n + 1)^d + c`. -/
def polyBound (c d n : ℕ) : ℕ :=
  c * (n + 1) ^ d + c

/-- Polynomial-time decidability (`P`). -/
def InP (L : Language) : Prop :=
  ∃ (c d : ℕ) (M : TM), ∀ x : List Bool,
    (L x → run M (polyBound c d x.length) M.start (initTape x) = some true) ∧
    (¬ L x → run M (polyBound c d x.length) M.start (initTape x) = some false)

/-! ### 0/1 Matrices and Exact 2-Level Polytope Slack Matrices -/

/-- A nonempty `rows × cols` binary (`0/1`) matrix. -/
structure BinaryMatrix where
  rows : ℕ
  cols : ℕ
  rowsPos : 1 ≤ rows
  colsPos : 1 ≤ cols
  entry : Fin rows → Fin cols → Bool

/-- Prefix-free unary encoding of a natural number (`1^n 0`). -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Row-major self-delimiting binary encoding of a `rows × cols` binary matrix.
    Its bit length is `(rows + 1) + (cols + 1) + rows * cols = Θ(rows * cols)`, matching
    polynomial time in `(m, n)`. -/
def encodeBinaryMatrix (M : BinaryMatrix) : List Bool :=
  encodeNat M.rows ++ encodeNat M.cols ++
    (List.finRange M.rows).flatMap (fun i =>
      (List.finRange M.cols).map (fun j => M.entry i j))

/-- `M` is the `0/1` slack matrix of a polytope `P ⊆ ℝ^d` (hence a 2-level polytope):
    there exist `d : ℕ`, minimal distinct vertices `v : Fin M.cols → ℝ^d`, and linear
    inequalities `A x ≤ b` such that `P = conv(v) = {x ∈ aff(v) | A x ≤ b}` and
    `b_i - ⟨A_i, v_j⟩ = M_{i,j} ∈ {0, 1}` for every `(i, j)`. -/
def IsTwoLevelSlackMatrix (M : BinaryMatrix) : Prop :=
  ∃ (d : ℕ) (v : Fin M.cols → (Fin d → ℝ))
    (A : Fin M.rows → (Fin d → ℝ)) (b : Fin M.rows → ℝ),
    Function.Injective v ∧
    (∀ j : Fin M.cols, v j ∉ convexHull ℝ (v '' {k : Fin M.cols | k ≠ j})) ∧
    convexHull ℝ (Set.range v) =
      {x : Fin d → ℝ | x ∈ affineSpan ℝ (Set.range v) ∧
        ∀ i : Fin M.rows, (∑ k : Fin d, A i k * x k) ≤ b i} ∧
    ∀ (i : Fin M.rows) (j : Fin M.cols),
      b i - (∑ k : Fin d, A i k * v j k) = if M.entry i j then (1 : ℝ) else 0

/-- The decision language of `0/1` slack matrices of 2-level polytopes. -/
def TwoLevelSlackMatrixLang : Language :=
  fun bs => ∃ M : BinaryMatrix, encodeBinaryMatrix M = bs ∧ IsTwoLevelSlackMatrix M

/-- TC1167 Open Problem (Aprile, Conforti, Faenza, Fiorini, Huynh & Macchia 2021, Conjecture 3):
    Is the slack matrix recognition problem for `2`-level polytopes solvable in polynomial time? -/
def TwoLevelSlackRecognitionInP : Prop :=
  InP TwoLevelSlackMatrixLang

/-- Sanity check 1: the `2 × 2` identity matrix is the `0/1` slack matrix of the `1`-dimensional
    unit interval `[0, 1] ⊂ ℝ¹`. -/
theorem sanity_identity_2x2_is_two_level_slack :
    let I2 : BinaryMatrix := {
      rows := 2
      cols := 2
      rowsPos := by decide
      colsPos := by decide
      entry := fun i j => i.val == j.val
    }
    IsTwoLevelSlackMatrix I2 := by
  intro I2
  let v : Fin 2 → (Fin 1 → ℝ) := fun j _ => if j.val = 0 then 0 else 1
  let A : Fin 2 → (Fin 1 → ℝ) := fun i _ => if i.val = 0 then 1 else -1
  let b : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
  refine ⟨1, v, A, b, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ h
    have h0 := congrFun h 0
    fin_cases j₁ <;> fin_cases j₂ <;> simp [v] at h0 ⊢
  · intro j hmem
    fin_cases j
    · have himg : v '' {k : Fin 2 | k ≠ (⟨0, by decide⟩ : Fin 2)} = {v 1} := by
        ext x
        constructor
        · rintro ⟨k, hk, rfl⟩
          fin_cases k
          · exact absurd rfl hk
          · rfl
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          exact ⟨1, by decide, hx.symm⟩
      dsimp only at hmem
      rw [himg, convexHull_singleton, Set.mem_singleton_iff] at hmem
      have h0 := congrFun hmem 0
      simp [v] at h0
    · have himg : v '' {k : Fin 2 | k ≠ (⟨1, by decide⟩ : Fin 2)} = {v 0} := by
        ext x
        constructor
        · rintro ⟨k, hk, rfl⟩
          fin_cases k
          · rfl
          · exact absurd rfl hk
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          exact ⟨0, by decide, hx.symm⟩
      dsimp only at hmem
      rw [himg, convexHull_singleton, Set.mem_singleton_iff] at hmem
      have h0 := congrFun hmem 0
      simp [v] at h0
  · have hrange : Set.range v = {v 0, v 1} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    ext x
    rw [hrange, convexHull_pair, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hmem0 : v 0 ∈ affineSpan ℝ ({v 0, v 1} : Set (Fin 1 → ℝ)) :=
          subset_affineSpan ℝ _ (by simp)
        have hmem1 : v 1 ∈ affineSpan ℝ ({v 0, v 1} : Set (Fin 1 → ℝ)) :=
          subset_affineSpan ℝ _ (by simp)
        have hcomb := (affineSpan ℝ ({v 0, v 1} : Set (Fin 1 → ℝ))).smul_vsub_vadd_mem
          t hmem1 hmem0 hmem0
        have heq : t • (v 1 -ᵥ v 0) +ᵥ v 0 = (1 - t) • v 0 + t • v 1 := by
          ext k
          simp [vsub_eq_sub, vadd_eq_add]
          ring
        rwa [heq] at hcomb
      · intro i
        fin_cases i
        · simp [A, b, v]
          linarith
        · simp [A, b, v]
          linarith
    · rintro ⟨_, hineq⟩
      have h0 : x 0 ≤ 1 := by simpa [A, b] using hineq ⟨0, by decide⟩
      have h1 : 0 ≤ x 0 := by
        have h := hineq ⟨1, by decide⟩
        simp [A, b] at h
        linarith
      rw [segment_eq_image]
      refine ⟨x 0, ⟨h1, h0⟩, ?_⟩
      ext k
      fin_cases k
      simp [v]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [I2, A, b, v]

/-- Sanity check 2: the `2 × 2` all-zero matrix is NOT the slack matrix of any polytope
    (demonstrating the fix of Batch 227's trivial-witness flaw). -/
theorem sanity_zero_2x2_not_two_level_slack :
    let Z2 : BinaryMatrix := {
      rows := 2
      cols := 2
      rowsPos := by decide
      colsPos := by decide
      entry := fun _ _ => false
    }
    ¬ IsTwoLevelSlackMatrix Z2 := by
  intro Z2 ⟨d, v, A, b, hinj, _, hconv, hslack⟩
  let w : Fin d → ℝ := fun k => 2 * v 1 k - v 0 k
  have hmem0 : v 0 ∈ affineSpan ℝ (Set.range v) := subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hmem1 : v 1 ∈ affineSpan ℝ (Set.range v) := subset_affineSpan ℝ _ ⟨1, rfl⟩
  have hw_aff : w ∈ affineSpan ℝ (Set.range v) := by
    have hlm := (affineSpan ℝ (Set.range v)).smul_vsub_vadd_mem (2 : ℝ) hmem1 hmem0 hmem0
    have heq : (2 : ℝ) • (v 1 -ᵥ v 0) +ᵥ v 0 = w := by
      ext k
      simp [vsub_eq_sub, vadd_eq_add, w]
      ring
    rwa [heq] at hlm
  have hw_ineq : ∀ i : Fin 2, (∑ k : Fin d, A i k * w k) ≤ b i := by
    intro i
    have h0 : ∑ k : Fin d, A i k * v 0 k = b i := by
      have h := hslack i 0
      simp [Z2] at h
      linarith
    have h1 : ∑ k : Fin d, A i k * v 1 k = b i := by
      have h := hslack i 1
      simp [Z2] at h
      linarith
    have hsum : ∑ k : Fin d, A i k * w k =
        2 * (∑ k : Fin d, A i k * v 1 k) - (∑ k : Fin d, A i k * v 0 k) := by
      simp only [w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    linarith
  have hw_conv : w ∈ convexHull ℝ (Set.range v) := by
    rw [hconv]
    exact ⟨hw_aff, hw_ineq⟩
  have hrange : Set.range v = {v 0, v 1} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange, convexHull_pair, segment_eq_image] at hw_conv
  rcases hw_conv with ⟨t, ⟨_, ht1⟩, htw⟩
  have hne : v 1 ≠ v 0 := fun h => by
    have h10 : (1 : Fin 2) = (0 : Fin 2) := hinj h
    exact absurd h10 (by decide)
  have hex : ∃ k : Fin d, v 1 k ≠ v 0 k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨k, hk⟩
  have hwk := congrFun htw k
  simp [w] at hwk
  have hprod : (t - 2) * (v 1 k - v 0 k) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with ht2 | hdiff
  · linarith
  · exact hk (sub_eq_zero.mp hdiff)

end DriveCurated.Batch227.TC1167
