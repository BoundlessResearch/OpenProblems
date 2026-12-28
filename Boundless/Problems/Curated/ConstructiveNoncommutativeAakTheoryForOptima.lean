import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# TC1100: Constructive Noncommutative AAK Theory for Multi-Letter WFA Minimization

Primary source:
  Clara Lacroce, Prakash Panangaden, and Guillaume Rabusseau,
  "Towards an AAK Theory Approach to Approximate Minimization in the Multi-Letter Case",
  LearnAut 2022; arXiv:2206.00172v1 [cs.FL] (June 1, 2022).
  URL: https://arxiv.org/abs/2206.00172

Verbatim open quote (Abstract & Section 4):
  "Secondly, to obtain the optimal approximation we need a version of noncommutative AAK theory
  that is constructive. In this paper, we successfully tackle the first step, while the second
  challenge remains open."
  "Unfortunately, in the noncommutative setting AAK theorem is not constructive, so the problem
  of finding the best approximation remains open."

Formalization notes:
  - `FockSpace σ` is Mathlib's Hilbert space `lp (fun _ : List (Fin σ) => ℝ) 2`, equipped with
    the genuine `ℓ²(Σ*)` inner product and norm.
  - `ContractiveRatWFA σ n` models a rational `n`-state WFA over `Fin σ` satisfying the Frobenius
    contraction condition `∑ a, ∑ i, ∑ j, (trans a i j)^2 < 1`.
  - `memℓp_vecRight` and `memℓp_vecLeft` prove square-summability of the right and left state
    embeddings over `List (Fin σ)` by geometric decay (`summable_of_sum_le` and Cauchy-Schwarz
    `Finset.sum_mul_sq_le_sq_mul_sq`), constructing the bounded Hankel operator
    `hankelOp : FockSpace σ →L[ℝ] FockSpace σ` and proving `hankelOp_spec`:
    `HasSum (fun v => wfaEval A (u ++ v) * x v) ((hankelOp A x) u)`.
  - `RealBoundedWFA σ r` pairs an arbitrary real `r`-state WFA with its bounded Hankel operator
    witnessed by `HasSum`, and `optRankErr A r` takes the infimum of operator-norm errors
    `‖hankelOp A - B.hankelOp‖`.
  - A standalone Turing-machine `FP` model binds a polynomial-time algorithm on canonical binary
    encodings of `(A, r, ε)` (with unary `1/ε` step padding) to a decoded rational `r`-state
    WFA achieving operator-norm error `≤ optRankErr A r + (ε : ℝ)`.
  - Sanity theorems prove `wfaEval_append`, `hankelOp_zero_states`, `optRankErr_nonneg`, and
    `optRankErr_le_norm`.
-/

namespace DriveCurated.Batch210.TC1100

/-! ### Standalone Turing-Machine Complexity Prefix (`FP`) -/

/-- Languages over `{false, true}*`. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape represented by cells left of the head (nearest first) and from the head
onward. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else
    let c := match t.left with
      | [] => none
      | a :: _ => a
    ⟨t.left.tail, c :: write :: t.right.tail⟩

/-- Read the cell under the tape head (`none` if blank). -/
def readHead (t : Tape) : Cell :=
  match t.right with
  | [] => none
  | c :: _ => c

/-- Halt or write, transition state, and move. -/
inductive Instruction (q : ℕ) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic/nondeterministic transition table with `q + 1` control states. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Execute a TM with fuel and choice stream. -/
def runTM {q : ℕ} (m : Table q) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state (readHead tape) (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => runTM m choose fuel next (move tape write dir)

/-- Initial tape holding input `x`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within time bound `T` (`branching = false` for deterministic). -/
def TimeRecognized (branching : Bool) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ x,
    L x ↔ ∃ choices : ℕ → Bool,
      runTM m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Complexity class `P`. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary, prefix-free natural encoding `1^k 0`. -/
def encodeNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding without trailing zeros. -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Decode little-endian binary bits back to `ℕ`. -/
def ofBinary : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBinary bs

/-- Prefix-free binary natural encoding `encodeNat |binary k| ++ binary k`. -/
def encodeBinNat (k : ℕ) : List Bool :=
  let bs := binary k
  encodeNat bs.length ++ bs

/-- Language `{⟨x, i⟩ : i < |f x|}`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- Language `{⟨x, i⟩ : bit i of f x is true}`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomially bounded output length. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Polynomial-time computable functions (`FP`). -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-! ### Multi-Letter Weighted Finite Automata and Fock Space `ℓ²(Σ*)` -/

/-- The noncommutative Fock space `F²(Σ*) = ℓ²(Σ*, ℝ)` over alphabet `Fin σ`. -/
abbrev FockSpace (σ : ℕ) := lp (fun _ : List (Fin σ) => ℝ) 2

/-- A rational multi-letter Weighted Finite Automaton with `n` states over `Fin σ`. -/
structure RatWFA (σ n : ℕ) where
  alpha : Fin n → ℚ
  trans : Fin σ → Fin n → Fin n → ℚ
  beta : Fin n → ℚ

/-- A real multi-letter Weighted Finite Automaton with `n` states over `Fin σ`. -/
structure RealWFA (σ n : ℕ) where
  alpha : Fin n → ℝ
  trans : Fin σ → Fin n → Fin n → ℝ
  beta : Fin n → ℝ

/-- Embed a rational WFA into a real WFA. -/
def RatWFA.toRealWFA {σ n : ℕ} (A : RatWFA σ n) : RealWFA σ n where
  alpha i := (A.alpha i : ℝ)
  trans a i j := (A.trans a i j : ℝ)
  beta i := (A.beta i : ℝ)

/-- Total squared Frobenius norm `∑_{a,i,j} (A.trans a i j)^2` of transition matrices. -/
def frobeniusSqSum {σ n : ℕ} (A : RatWFA σ n) : ℚ :=
  ∑ a : Fin σ, ∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2

/-- A contractive rational multi-letter WFA satisfying `∑_{a,i,j} M_a(i, j)^2 < 1`. -/
structure ContractiveRatWFA (σ n : ℕ) extends RatWFA σ n where
  contractive : frobeniusSqSum toRatWFA < 1

/-- Left state-vector transition step on symbol `a`. -/
def vecLeftStep {σ n : ℕ} (A : RealWFA σ n) (v : Fin n → ℝ) (a : Fin σ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, v i * A.trans a i j

/-- Row state vector `α^⊤ M_w` after reading word `w`. -/
def vecLeft {σ n : ℕ} (A : RealWFA σ n) (w : List (Fin σ)) : Fin n → ℝ :=
  w.foldl (vecLeftStep A) A.alpha

/-- Column state vector `M_w β` before reading word `w`. -/
def vecRight {σ n : ℕ} (A : RealWFA σ n) (w : List (Fin σ)) : Fin n → ℝ :=
  w.foldr (fun a y i => ∑ j : Fin n, A.trans a i j * y j) A.beta

/-- Exact real value `f_A(w) = α^⊤ M_w β` computed by WFA `A` on word `w`. -/
def wfaEval {σ n : ℕ} (A : RealWFA σ n) (w : List (Fin σ)) : ℝ :=
  ∑ s : Fin n, vecLeft A w s * A.beta s

private theorem foldl_dot_eq {σ n : ℕ} (A : RealWFA σ n) :
    ∀ (v : List (Fin σ)) (x : Fin n → ℝ),
      ∑ s : Fin n, v.foldl (vecLeftStep A) x s * A.beta s =
        ∑ i : Fin n, x i * vecRight A v i
  | [], _ => rfl
  | a :: vs, x => by
      change ∑ s : Fin n, vs.foldl (vecLeftStep A) (vecLeftStep A x a) s * A.beta s = _
      rw [foldl_dot_eq A vs (vecLeftStep A x a)]
      simp only [vecLeftStep, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [vecRight, List.foldr_cons, Finset.mul_sum, mul_assoc]

/-- Hankel factorization identity `f_A(u ++ v) = ∑ s, (α^⊤ M_u)_s * (M_v β)_s`. -/
theorem wfaEval_append {σ n : ℕ} (A : RealWFA σ n) (u v : List (Fin σ)) :
    wfaEval A (u ++ v) = ∑ s : Fin n, vecLeft A u s * vecRight A v s := by
  unfold wfaEval vecLeft
  rw [List.foldl_append]
  exact foldl_dot_eq A v (u.foldl (vecLeftStep A) A.alpha)

/-! ### Square-Summability and Bounded Hankel Operator Construction -/

private def wordsOfLen (σ : ℕ) : ℕ → Finset (List (Fin σ))
  | 0 => {[]}
  | k + 1 =>
      (Finset.univ : Finset (Fin σ)).biUnion fun a => (wordsOfLen σ k).image (fun w => a :: w)

private theorem mem_wordsOfLen {σ : ℕ} :
    ∀ (k : ℕ) (w : List (Fin σ)), w ∈ wordsOfLen σ k ↔ w.length = k
  | 0, w => by cases w <;> simp [wordsOfLen]
  | k + 1, w => by
      simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, w', hw', rfl⟩
        simp [(mem_wordsOfLen k w').mp hw']
      · intro hw
        cases w with
        | nil => simp at hw
        | cons a w' =>
            refine ⟨a, w', (mem_wordsOfLen k w').mpr ?_, rfl⟩
            simpa using hw

private def wordsOfLenRight (σ : ℕ) : ℕ → Finset (List (Fin σ))
  | 0 => {[]}
  | k + 1 =>
      (Finset.univ : Finset (Fin σ)).biUnion fun a =>
        (wordsOfLenRight σ k).image (fun w => w ++ [a])

private theorem mem_wordsOfLenRight {σ : ℕ} :
    ∀ (k : ℕ) (w : List (Fin σ)), w ∈ wordsOfLenRight σ k ↔ w.length = k
  | 0, w => by cases w <;> simp [wordsOfLenRight]
  | k + 1, w => by
      simp only [wordsOfLenRight, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, w', hw', rfl⟩
        simp [(mem_wordsOfLenRight k w').mp hw']
      · intro hw
        cases hrev : w.reverse with
        | nil =>
            have h0 : w.reverse.length = 0 := by rw [hrev]; rfl
            rw [List.length_reverse, hw] at h0
            exact absurd h0 (Nat.succ_ne_zero k)
        | cons a r =>
            have hwr : w = r.reverse ++ [a] := by
              calc
                w = w.reverse.reverse := (List.reverse_reverse w).symm
                _ = (a :: r).reverse := by rw [hrev]
                _ = r.reverse ++ [a] := List.reverse_cons
            refine ⟨a, r.reverse, (mem_wordsOfLenRight k r.reverse).mpr ?_, hwr.symm⟩
            have hlen : (r.reverse ++ [a]).length = k + 1 := hwr ▸ hw
            simpa using hlen

private def frobSqReal {σ n : ℕ} (A : RealWFA σ n) : ℝ :=
  ∑ a : Fin σ, ∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2

private def layerSqRight {σ n : ℕ} (A : RealWFA σ n) (k : ℕ) : ℝ :=
  ∑ w ∈ wordsOfLen σ k, ∑ i : Fin n, (vecRight A w i) ^ 2

private def layerSqLeft {σ n : ℕ} (A : RealWFA σ n) (k : ℕ) : ℝ :=
  ∑ w ∈ wordsOfLenRight σ k, ∑ j : Fin n, (vecLeft A w j) ^ 2

private theorem layerSqRight_succ {σ n : ℕ} (A : RealWFA σ n) (k : ℕ) :
    layerSqRight A (k + 1) ≤ frobSqReal A * layerSqRight A k := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin σ)))
      (fun a => (wordsOfLen σ k).image (fun w => a :: w)) := by
    intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨w₂, _, h⟩
    exact hne (List.cons.inj h).1.symm
  have hinj : ∀ a : Fin σ, Set.InjOn (fun w : List (Fin σ) => a :: w) (wordsOfLen σ k) :=
    fun _ _ _ _ _ h => (List.cons.inj h).2
  conv_lhs => unfold layerSqRight wordsOfLen
  rw [Finset.sum_biUnion hdisj]
  calc
    ∑ a : Fin σ, ∑ w ∈ (wordsOfLen σ k).image (fun w => a :: w),
        ∑ i : Fin n, (vecRight A w i) ^ 2
      = ∑ a : Fin σ, ∑ w ∈ wordsOfLen σ k,
          ∑ i : Fin n, (vecRight A (a :: w) i) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_image (hinj a)
    _ ≤ ∑ a : Fin σ, ∑ w ∈ wordsOfLen σ k,
          (∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2) *
            (∑ j : Fin n, (vecRight A w j) ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ => ?_
        calc
          ∑ i : Fin n, (vecRight A (a :: w) i) ^ 2
            ≤ ∑ i : Fin n, (∑ j : Fin n, (A.trans a i j) ^ 2) *
                (∑ j : Fin n, (vecRight A w j) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A.trans a i) (vecRight A w)
          _ = (∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2) *
                (∑ j : Fin n, (vecRight A w j) ^ 2) := (Finset.sum_mul ..).symm
    _ = frobSqReal A * layerSqRight A k := by
        rw [frobSqReal, Finset.sum_mul, layerSqRight]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum (wordsOfLen σ k) _ _).symm

private theorem layerSqLeft_succ {σ n : ℕ} (A : RealWFA σ n) (k : ℕ) :
    layerSqLeft A (k + 1) ≤ frobSqReal A * layerSqLeft A k := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin σ)))
      (fun a => (wordsOfLenRight σ k).image (fun w => w ++ [a])) := by
    intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨w₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨w₂, _, h⟩
    have hr := congrArg List.reverse h
    simp at hr
    exact hne hr.1.symm
  have hinj : ∀ a : Fin σ,
      Set.InjOn (fun w : List (Fin σ) => w ++ [a]) (wordsOfLenRight σ k) := by
    intro a w₁ _ w₂ _ h
    have hr := congrArg List.reverse h
    simp at hr
    exact hr
  conv_lhs => unfold layerSqLeft wordsOfLenRight
  rw [Finset.sum_biUnion hdisj]
  calc
    ∑ a : Fin σ, ∑ w ∈ (wordsOfLenRight σ k).image (fun w => w ++ [a]),
        ∑ j : Fin n, (vecLeft A w j) ^ 2
      = ∑ a : Fin σ, ∑ w ∈ wordsOfLenRight σ k,
          ∑ j : Fin n, (vecLeft A (w ++ [a]) j) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_image (hinj a)
    _ ≤ ∑ a : Fin σ, ∑ w ∈ wordsOfLenRight σ k,
          (∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2) *
            (∑ i : Fin n, (vecLeft A w i) ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun w _ => ?_
        have hstep : ∀ j : Fin n,
            vecLeft A (w ++ [a]) j = ∑ i : Fin n, vecLeft A w i * A.trans a i j := by
          intro j
          unfold vecLeft
          rw [List.foldl_append]
          rfl
        calc
          ∑ j : Fin n, (vecLeft A (w ++ [a]) j) ^ 2
            = ∑ j : Fin n, (∑ i : Fin n, vecLeft A w i * A.trans a i j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hstep j]
          _ ≤ ∑ j : Fin n, (∑ i : Fin n, (vecLeft A w i) ^ 2) *
                (∑ i : Fin n, (A.trans a i j) ^ 2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (vecLeft A w) (fun i => A.trans a i j)
          _ = (∑ j : Fin n, ∑ i : Fin n, (A.trans a i j) ^ 2) *
                (∑ i : Fin n, (vecLeft A w i) ^ 2) := by
              rw [← Finset.mul_sum, mul_comm]
          _ = (∑ i : Fin n, ∑ j : Fin n, (A.trans a i j) ^ 2) *
                (∑ i : Fin n, (vecLeft A w i) ^ 2) := by
              rw [Finset.sum_comm]
    _ = frobSqReal A * layerSqLeft A k := by
        rw [frobSqReal, Finset.sum_mul, layerSqLeft]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum (wordsOfLenRight σ k) _ _).symm

private theorem frobSqReal_nonneg {σ n : ℕ} (A : RealWFA σ n) : 0 ≤ frobSqReal A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSqReal_lt_one {σ n : ℕ} (A : ContractiveRatWFA σ n) :
    frobSqReal A.toRealWFA < 1 := by
  have hq : (frobeniusSqSum A.toRatWFA : ℝ) < (1 : ℚ) := Rat.cast_lt.mpr A.contractive
  simpa [frobSqReal, frobeniusSqSum, RatWFA.toRealWFA, Rat.cast_sum, Rat.cast_pow] using hq

private theorem summable_vecRight_sq {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) :
    Summable fun w : List (Fin σ) => (vecRight A.toRealWFA w s) ^ 2 := by
  let AR := A.toRealWFA
  have hr_nonneg : 0 ≤ frobSqReal AR := frobSqReal_nonneg AR
  have hr_lt : frobSqReal AR < 1 := frobSqReal_lt_one A
  have hbound : ∀ k : ℕ, layerSqRight AR k ≤ (frobSqReal AR) ^ k * layerSqRight AR 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          layerSqRight AR (k + 1) ≤ frobSqReal AR * layerSqRight AR k :=
            layerSqRight_succ AR k
          _ ≤ frobSqReal AR * ((frobSqReal AR) ^ k * layerSqRight AR 0) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = (frobSqReal AR) ^ (k + 1) * layerSqRight AR 0 := by ring
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (c := (1 - frobSqReal AR)⁻¹ * layerSqRight AR 0) fun S => ?_
  let N := S.sup List.length
  let U := (Finset.range (N + 1)).biUnion (wordsOfLen σ)
  have hSU : S ⊆ U := by
    intro w hw
    rw [Finset.mem_biUnion]
    exact ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw)),
      (mem_wordsOfLen w.length w).mpr rfl⟩
  have hdisjU : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) (wordsOfLen σ) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_wordsOfLen] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hgeom : ∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k ≤ (1 - frobSqReal AR)⁻¹ :=
    sum_le_hasSum (Finset.range (N + 1)) (fun _ _ => pow_nonneg hr_nonneg _)
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt)
  have hL0 : 0 ≤ layerSqRight AR 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ w ∈ S, (vecRight AR w s) ^ 2
      ≤ ∑ w ∈ U, (vecRight AR w s) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSU fun _ _ _ => sq_nonneg _
    _ ≤ ∑ w ∈ U, ∑ i : Fin n, (vecRight AR w i) ^ 2 :=
        Finset.sum_le_sum fun _ _ =>
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    _ = ∑ k ∈ Finset.range (N + 1), layerSqRight AR k :=
        Finset.sum_biUnion hdisjU
    _ ≤ ∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k * layerSqRight AR 0 :=
        Finset.sum_le_sum fun k _ => hbound k
    _ = (∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k) * layerSqRight AR 0 :=
        (Finset.sum_mul ..).symm
    _ ≤ (1 - frobSqReal AR)⁻¹ * layerSqRight AR 0 :=
        mul_le_mul_of_nonneg_right hgeom hL0

private theorem summable_vecLeft_sq {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) :
    Summable fun w : List (Fin σ) => (vecLeft A.toRealWFA w s) ^ 2 := by
  let AR := A.toRealWFA
  have hr_nonneg : 0 ≤ frobSqReal AR := frobSqReal_nonneg AR
  have hr_lt : frobSqReal AR < 1 := frobSqReal_lt_one A
  have hbound : ∀ k : ℕ, layerSqLeft AR k ≤ (frobSqReal AR) ^ k * layerSqLeft AR 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          layerSqLeft AR (k + 1) ≤ frobSqReal AR * layerSqLeft AR k :=
            layerSqLeft_succ AR k
          _ ≤ frobSqReal AR * ((frobSqReal AR) ^ k * layerSqLeft AR 0) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = (frobSqReal AR) ^ (k + 1) * layerSqLeft AR 0 := by ring
  refine summable_of_sum_le (fun _ => sq_nonneg _)
    (c := (1 - frobSqReal AR)⁻¹ * layerSqLeft AR 0) fun S => ?_
  let N := S.sup List.length
  let U := (Finset.range (N + 1)).biUnion (wordsOfLenRight σ)
  have hSU : S ⊆ U := by
    intro w hw
    rw [Finset.mem_biUnion]
    exact ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw)),
      (mem_wordsOfLenRight w.length w).mpr rfl⟩
  have hdisjU : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) (wordsOfLenRight σ) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_wordsOfLenRight] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hgeom : ∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k ≤ (1 - frobSqReal AR)⁻¹ :=
    sum_le_hasSum (Finset.range (N + 1)) (fun _ _ => pow_nonneg hr_nonneg _)
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt)
  have hL0 : 0 ≤ layerSqLeft AR 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ w ∈ S, (vecLeft AR w s) ^ 2
      ≤ ∑ w ∈ U, (vecLeft AR w s) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSU fun _ _ _ => sq_nonneg _
    _ ≤ ∑ w ∈ U, ∑ i : Fin n, (vecLeft AR w i) ^ 2 :=
        Finset.sum_le_sum fun _ _ =>
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    _ = ∑ k ∈ Finset.range (N + 1), layerSqLeft AR k :=
        Finset.sum_biUnion hdisjU
    _ ≤ ∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k * layerSqLeft AR 0 :=
        Finset.sum_le_sum fun k _ => hbound k
    _ = (∑ k ∈ Finset.range (N + 1), (frobSqReal AR) ^ k) * layerSqLeft AR 0 :=
        (Finset.sum_mul ..).symm
    _ ≤ (1 - frobSqReal AR)⁻¹ * layerSqLeft AR 0 :=
        mul_le_mul_of_nonneg_right hgeom hL0

private theorem memℓp_vecRight {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) :
    Memℓp (fun w : List (Fin σ) => vecRight A.toRealWFA w s) 2 := by
  refine memℓp_gen ?_
  have hs := summable_vecRight_sq A s
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hs

private theorem memℓp_vecLeft {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) :
    Memℓp (fun w : List (Fin σ) => vecLeft A.toRealWFA w s) 2 := by
  refine memℓp_gen ?_
  have hs := summable_vecLeft_sq A s
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hs

/-- Left `ℓ²(Σ*)` state embedding for state `s` of a contractive rational WFA. -/
noncomputable def vecLeftLp {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) : FockSpace σ :=
  ⟨fun w => vecLeft A.toRealWFA w s, memℓp_vecLeft A s⟩

/-- Right `ℓ²(Σ*)` state embedding for state `s` of a contractive rational WFA. -/
noncomputable def vecRightLp {σ n : ℕ} (A : ContractiveRatWFA σ n) (s : Fin n) : FockSpace σ :=
  ⟨fun w => vecRight A.toRealWFA w s, memℓp_vecRight A s⟩

/-- The bounded noncommutative Hankel operator `H_A : F²(Σ*) →L[ℝ] F²(Σ*)` associated with a
contractive rational WFA `A`. -/
noncomputable def hankelOp {σ n : ℕ} (A : ContractiveRatWFA σ n) :
    FockSpace σ →L[ℝ] FockSpace σ :=
  ∑ s : Fin n, (innerSL ℝ (vecRightLp A s)).smulRight (vecLeftLp A s)

/-- Verification that `(hankelOp A x) u = ∑_{v ∈ Σ*} f_A(uv) * x(v)` in the unconditional
summability sense `HasSum`. -/
theorem hankelOp_spec {σ n : ℕ} (A : ContractiveRatWFA σ n) (x : FockSpace σ)
    (u : List (Fin σ)) :
    HasSum (fun v : List (Fin σ) => wfaEval A.toRealWFA (u ++ v) * x v) ((hankelOp A x) u) := by
  have heval : (hankelOp A x) u =
      ∑ s : Fin n, vecLeft A.toRealWFA u s * inner ℝ (vecRightLp A s) x := by
    unfold hankelOp
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    change inner ℝ (vecRightLp A s) x * vecLeft A.toRealWFA u s = _
    rw [mul_comm]
  rw [heval]
  have hsum : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      HasSum (fun v : List (Fin σ) =>
        vecLeft A.toRealWFA u s * (vecRight A.toRealWFA v s * x v))
        (vecLeft A.toRealWFA u s * inner ℝ (vecRightLp A s) x) := by
    intro s _
    have hi : HasSum (fun v : List (Fin σ) => vecRight A.toRealWFA v s * x v)
        (inner ℝ (vecRightLp A s) x) := by
      convert lp.hasSum_inner (𝕜 := ℝ) (vecRightLp A s) x using 2
      simp [vecRightLp, mul_comm]
    exact hi.mul_left (vecLeft A.toRealWFA u s)
  have htot := hasSum_sum hsum
  refine htot.congr_fun fun v => ?_
  rw [wfaEval_append, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ### Real Bounded-Hankel Approximations, Canonical Encodings, and Open Conjecture -/

/-- A real `r`-state WFA whose Hankel matrix defines a bounded linear operator `hankelOp` on
`FockSpace σ` (uniquely pinned down by `HasSum` on every coordinate). -/
structure RealBoundedWFA (σ r : ℕ) where
  wfa : RealWFA σ r
  hankelOp : FockSpace σ →L[ℝ] FockSpace σ
  hankelOp_spec : ∀ (x : FockSpace σ) (u : List (Fin σ)),
    HasSum (fun v : List (Fin σ) => wfaEval wfa (u ++ v) * x v) ((hankelOp x) u)

/-- Optimal spectral-norm rank-`r` Hankel approximation error `inf_B ‖H_A - H_B‖` over all real
`r`-state WFAs with bounded Hankel operators. -/
noncomputable def optRankErr {σ n : ℕ} (A : ContractiveRatWFA σ n) (r : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ B : RealBoundedWFA σ r, e = ‖hankelOp A - B.hankelOp‖ }

/-- Prefix-free binary integer encoding. -/
def encodeInt (z : ℤ) : List Bool :=
  if 0 ≤ z then true :: encodeBinNat z.toNat else false :: encodeBinNat z.natAbs

/-- Prefix-free binary rational encoding. -/
def encodeRat (q : ℚ) : List Bool :=
  encodeInt q.num ++ encodeBinNat (q.den - 1)

/-- Canonical bitstring encoding of a rational `n`-state WFA over `Fin σ`. -/
def encodeRatWFA {σ n : ℕ} (A : RatWFA σ n) : List Bool :=
  (List.finRange n).flatMap (fun i => encodeRat (A.alpha i)) ++
  (List.finRange σ).flatMap (fun a => (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j => encodeRat (A.trans a i j)) ++
  (List.finRange n).flatMap (fun i => encodeRat (A.beta i))

/-- Canonical encoding of `(A, r, ε)` with unary `1/ε` step-budget padding so `FP` captures
time `poly(|A|, 1/ε)`. -/
def encodeAAKInstance {σ n : ℕ} (A : ContractiveRatWFA σ n) (r : ℕ) (ε : ℚ) : List Bool :=
  encodeBinNat σ ++ encodeBinNat n ++ encodeRatWFA A.toRatWFA ++
  encodeBinNat r ++ encodeRat ε ++ encodeNat (ε.den / ε.num.toNat)

/-- Tail-recursive unary prefix splitter. -/
def splitUnaryNatAux (acc : ℕ) : List Bool → ℕ × List Bool
  | [] => (acc, [])
  | true :: rest => splitUnaryNatAux (acc + 1) rest
  | false :: rest => (acc, rest)

/-- Split leading unary-encoded natural `1^k 0`. -/
def splitUnaryNat (bits : List Bool) : ℕ × List Bool :=
  splitUnaryNatAux 0 bits

/-- Split prefix-free binary natural number. -/
def splitBinNat (bits : List Bool) : ℕ × List Bool :=
  let p := splitUnaryNat bits
  (ofBinary (p.2.take p.1), p.2.drop p.1)

/-- Split prefix-free signed binary integer. -/
def splitInt : List Bool → ℤ × List Bool
  | [] => (0, [])
  | b :: rest =>
      let p := splitBinNat rest
      (if b then (p.1 : ℤ) else -(p.1 : ℤ), p.2)

/-- Total decoder for a prefix-free binary rational number (`den ≥ 1`). -/
def splitRat (bits : List Bool) : ℚ × List Bool :=
  let p1 := splitInt bits
  let p2 := splitBinNat p1.2
  ((p1.1 : ℚ) / ((p2.1 + 1 : ℕ) : ℚ), p2.2)

/-- Parse `k` rationals from a bitstring. -/
def decodeRatList : ℕ → List Bool → List ℚ × List Bool
  | 0, bits => ([], bits)
  | k + 1, bits =>
      let p := splitRat bits
      let rest := decodeRatList k p.2
      (p.1 :: rest.1, rest.2)

/-- Total computable decoder extracting a rational `r`-state WFA over `Fin σ` from `FP` output. -/
def decodeRatWFA (σ r : ℕ) (bits : List Bool) : RatWFA σ r :=
  let pAlpha := decodeRatList r bits
  let pTrans := decodeRatList (σ * r * r) pAlpha.2
  let pBeta := decodeRatList r pTrans.2
  { alpha := fun i => pAlpha.1.getD i.val 0
    trans := fun a i j => pTrans.1.getD (a.val * (r * r) + i.val * r + j.val) 0
    beta := fun i => pBeta.1.getD i.val 0 }

/--
**Lacroce–Panangaden–Rabusseau Constructive Noncommutative AAK Problem**
(`arXiv:2206.00172`, Abstract & Section 4):
Does there exist a polynomial-time algorithm (`FP`, running in `poly(|A|, 1/ε)`) that, given
any alphabet size `σ ≥ 2`, contractive rational `n`-state WFA `A`, target rank `1 ≤ r < n`, and
rational tolerance `ε > 0`, computes a rational `r`-state WFA `B_out` inducing a bounded Hankel
operator on `FockSpace σ` within `ε` of the optimal spectral-norm Hankel approximation error
`optRankErr A r`?
-/
def ConstructiveNoncommutativeAAK : Prop :=
  ∃ alg : List Bool → List Bool, FP alg ∧
    ∀ (σ n r : ℕ) (A : ContractiveRatWFA σ n) (ε : ℚ),
      2 ≤ σ → 1 ≤ r → r < n → 0 < ε →
      let B_out := decodeRatWFA σ r (alg (encodeAAKInstance A r ε))
      ∃ B : RealBoundedWFA σ r,
        B.wfa = B_out.toRealWFA ∧
        ‖hankelOp A - B.hankelOp‖ ≤ optRankErr A r + (ε : ℝ)

/-! ### Sanity Theorems -/

/-- Explicit zero real `r`-state WFA. -/
def zeroRealWFA (σ r : ℕ) : RealWFA σ r where
  alpha _ := 0
  trans _ _ _ := 0
  beta _ := 0

/-- Sanity check 1: the zero `r`-state WFA induces the zero bounded Hankel operator. -/
noncomputable def zeroRealBoundedWFA (σ r : ℕ) : RealBoundedWFA σ r where
  wfa := zeroRealWFA σ r
  hankelOp := 0
  hankelOp_spec x u := by
    have hz : ∀ v : List (Fin σ), wfaEval (zeroRealWFA σ r) (u ++ v) * x v = 0 := by
      intro v
      simp [wfaEval, zeroRealWFA]
    simp [hz]

/-- Sanity check 2: a 0-state contractive WFA induces the zero Hankel operator (`hankelOp = 0`). -/
theorem hankelOp_zero_states (σ : ℕ) (A : ContractiveRatWFA σ 0) :
    hankelOp A = 0 := by
  unfold hankelOp
  exact Fin.sum_univ_zero _

/-- Sanity check 3: the optimal rank-`r` Hankel error is always nonnegative. -/
theorem optRankErr_nonneg {σ n : ℕ} (A : ContractiveRatWFA σ n) (r : ℕ) :
    0 ≤ optRankErr A r := by
  unfold optRankErr
  exact Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ norm_nonneg _

/-- Sanity check 4: the optimal rank-`r` Hankel error is bounded above by `‖hankelOp A‖`
(witnessed by `zeroRealBoundedWFA σ r`). -/
theorem optRankErr_le_norm {σ n : ℕ} (A : ContractiveRatWFA σ n) (r : ℕ) :
    optRankErr A r ≤ ‖hankelOp A‖ := by
  unfold optRankErr
  refine csInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ norm_nonneg _⟩ ?_
  refine ⟨zeroRealBoundedWFA σ r, ?_⟩
  simp [zeroRealBoundedWFA]

end DriveCurated.Batch210.TC1100
