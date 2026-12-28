import Mathlib.Data.Nat.Notation

/-!
# TC1104: Exact Complexity of Two-Action Iterated Weak Dominance / Matrix Elimination

Primary source:
  Felix Brandt, Felix Fischer, and Markus Holzer,
  "On Iterated Dominance, Matrix Elimination, and Matched Paths",
  27th International Symposium on Theoretical Aspects of Computer Science (STACS 2010),
  LIPIcs Vol. 5, pp. 107-118; arXiv:1001.0529v2 [cs.GT] (February 3, 2010).
  URL: https://arxiv.org/abs/1001.0529

Verbatim open quote (Abstract):
  "The two-action case can be reformulated as a natural elimination problem on a matrix, the
  complexity of which turns out to be surprisingly difficult to characterize and ultimately
  remains open."

Formalization notes:
  - Exact Definition 4.1 (`arXiv:1001.0529`): `MatrixElimInstance` with `m n : ℕ` (`2 ≤ m`, `1 ≤ n`)
    and `entry : Fin m → Fin n → ℕ`.
  - `IsColIncreasing` (resp. `IsColDecreasing`) on `[lo, hi]` (`lo ≤ hi < m`) requires
    non-decreasing (resp. non-increasing) entries on `[lo, hi]` AND strict endpoint inequality
    `entry lo k < entry hi k` (resp. `entry lo k > entry hi k`).
  - `IsElimSequence` requires length `L = min (m - 1) n`, an injective column schedule
    `c : Fin L → Fin n`, and top/bottom flags `r : Fin L → Bool` where step `t` operates on the
    surviving interval `[countFalseBefore r t, (m - 1) - countTrueBefore r t]`.
  - `encodeMatrix` gives a canonical prefix-free binary encoding of `(m, n, entry)`, and
    `MatrixEliminationInP` states `P MatrixElimLang` over a standalone deterministic Turing
    machine model (vs. `¬ MatrixEliminationInP`, matching the open `P` vs. `NP`-complete question).
  - Sanity theorems `fig1Matrix_elim_witness` and `fig1Matrix_solvable` verify that the `5 × 4`
    matrix of Figure 1 in `arXiv:1001.0529` admits the witness elimination sequence `b, a, c, d`.
-/

namespace DriveCurated.Batch211.TC1104

/-! ### Standalone One-Tape Deterministic Turing Machine Prefix -/

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state, and move. -/
inductive Instruction (q : ℕ) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Transition table: state, scanned cell, choice bit. -/
abbrev Table (q : ℕ) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel; the choice bit at a step is `choose` of the remaining fuel. -/
def run {q : ℕ} (m : Table q) (choose : ℕ → Bool) :
    ℕ → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input, head on its first bit. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Recognition within time bound `T` (deterministic when `branching = false`). -/
def TimeRecognized (branching : Bool) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (q : ℕ) (m : Table q), ∀ x,
    L x ↔ ∃ choices : ℕ → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : ℕ) : ℕ := c * (n + 1) ^ k

/-- Deterministic polynomial time (`P`). -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-! ### Matrix Elimination (Brandt–Fischer–Holzer, Definition 4.1) -/

/-- Natural-number matrix elimination instance with `m` rows and `n` columns. -/
structure MatrixElimInstance where
  m : ℕ
  n : ℕ
  entry : Fin m → Fin n → ℕ

/-- Column `k` is strictly increasing on row interval `[lo, hi]` (`lo ≤ hi < m`) iff its
entries are monotonically non-decreasing on `[lo, hi]` and `entry lo k < entry hi k`. -/
def IsColIncreasing (M : MatrixElimInstance) (k : Fin M.n) (lo hi : ℕ) : Prop :=
  ∃ (hlo : lo < M.m) (hhi : hi < M.m),
    lo ≤ hi ∧
    (∀ a b : Fin M.m, lo ≤ a.val → a.val ≤ b.val → b.val ≤ hi →
      M.entry a k ≤ M.entry b k) ∧
    M.entry ⟨lo, hlo⟩ k < M.entry ⟨hi, hhi⟩ k

/-- Column `k` is strictly decreasing on row interval `[lo, hi]` (`lo ≤ hi < m`) iff its
entries are monotonically non-increasing on `[lo, hi]` and `entry lo k > entry hi k`. -/
def IsColDecreasing (M : MatrixElimInstance) (k : Fin M.n) (lo hi : ℕ) : Prop :=
  ∃ (hlo : lo < M.m) (hhi : hi < M.m),
    lo ≤ hi ∧
    (∀ a b : Fin M.m, lo ≤ a.val → a.val ≤ b.val → b.val ≤ hi →
      M.entry a k ≥ M.entry b k) ∧
    M.entry ⟨lo, hlo⟩ k > M.entry ⟨hi, hhi⟩ k

/-- Number of `false` (top-row elimination) choices before step `t`. -/
def countFalseBefore {L : ℕ} (r : Fin L → Bool) (t : Fin L) : ℕ :=
  ((List.finRange L).filter (fun s => s.val < t.val && !r s)).length

/-- Number of `true` (bottom-row elimination) choices before step `t`. -/
def countTrueBefore {L : ℕ} (r : Fin L → Bool) (t : Fin L) : ℕ :=
  ((List.finRange L).filter (fun s => s.val < t.val && r s)).length

/-- Valid elimination sequence `(c, r)` of length `L = min (M.m - 1) M.n`: `c` selects pairwise
distinct columns (`Function.Injective c`), and at each step `t` with surviving interval
`[lo_t, hi_t]`, column `c t` is increasing on `[lo_t, hi_t]` if `r t = false` and decreasing
on `[lo_t, hi_t]` if `r t = true`. -/
def IsElimSequence (M : MatrixElimInstance)
    (c : Fin (min (M.m - 1) M.n) → Fin M.n)
    (r : Fin (min (M.m - 1) M.n) → Bool) : Prop :=
  Function.Injective c ∧
  ∀ t : Fin (min (M.m - 1) M.n),
    let lo := countFalseBefore r t
    let hi := (M.m - 1) - countTrueBefore r t
    if r t = false then IsColIncreasing M (c t) lo hi
    else IsColDecreasing M (c t) lo hi

/-- Matrix `M` admits a full elimination sequence of length `min (M.m - 1) M.n`. -/
def HasFullElimSequence (M : MatrixElimInstance) : Prop :=
  ∃ (c : Fin (min (M.m - 1) M.n) → Fin M.n)
    (r : Fin (min (M.m - 1) M.n) → Bool),
    IsElimSequence M c r

/-! ### Canonical Binary Encoding and Complexity Statement -/

/-- Little-endian binary encoding of a natural number without trailing zero (`binary 0 = []`). -/
def binary : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Prefix-free binary encoding `1^|bin k| 0 (bin k)` of a natural number. -/
def encodeBinNat (k : ℕ) : List Bool :=
  let b := binary k
  List.replicate b.length true ++ [false] ++ b

/-- Canonical prefix-free binary encoding of matrix elimination instance `M`:
encodes `M.m`, `M.n`, and every entry `M.entry i j` in row-major order. -/
def encodeMatrix (M : MatrixElimInstance) : List Bool :=
  encodeBinNat M.m ++ encodeBinNat M.n ++
    (List.finRange M.m).flatMap (fun i =>
      (List.finRange M.n).flatMap (fun j => encodeBinNat (M.entry i j)))

/-- Decision language `ME` of valid `m × n` (`m ≥ 2, n ≥ 1`) matrices admitting a full
elimination sequence of length `min (m - 1) n`. -/
def MatrixElimLang : Language :=
  fun x => ∃ M : MatrixElimInstance,
    2 ≤ M.m ∧ 1 ≤ M.n ∧ encodeMatrix M = x ∧ HasFullElimSequence M

/--
**Open Problem (Brandt, Fischer, and Holzer, STACS 2010, arXiv:1001.0529)**:
Is the Matrix Elimination decision problem (`ME`) decidable in deterministic polynomial time `P`
(as opposed to being NP-complete)?
-/
def MatrixEliminationInP : Prop :=
  P MatrixElimLang

/-! ### Sanity Theorems -/

/-- The `5 × 4` matrix from Figure 1 of `arXiv:1001.0529` (columns `a, b, c, d` indexed `0..3`). -/
def fig1Matrix : MatrixElimInstance where
  m := 5
  n := 4
  entry r c :=
    match r.val, c.val with
    | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 1
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 2 | 1, 3 => 1
    | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 0
    | _, 0 => 3 | _, 1 => 2 | _, 2 => 3 | _, _ => 0

/-- Witness column schedule `b, a, c, d` (`1, 0, 2, 3`) for Figure 1 of `arXiv:1001.0529`. -/
def fig1C : Fin (min (fig1Matrix.m - 1) fig1Matrix.n) → Fin fig1Matrix.n := fun t =>
  if t.val = 0 then ⟨1, by decide⟩
  else if t.val = 1 then ⟨0, by decide⟩
  else if t.val = 2 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- Witness top/bottom flags `[true, true, false, true]` (bottom, bottom, top, bottom) for
Figure 1 of `arXiv:1001.0529`. -/
def fig1R : Fin (min (fig1Matrix.m - 1) fig1Matrix.n) → Bool := fun t =>
  if t.val = 2 then false else true

/-- Sanity check 1: the `5 × 4` matrix from Figure 1 of `arXiv:1001.0529` is eliminated by the
witness sequence `(b, a, c, d)` eliminating bottom, bottom, top, bottom rows. -/
theorem fig1Matrix_elim_witness : IsElimSequence fig1Matrix fig1C fig1R := by
  constructor
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hi4 : i < 4 := hi
    have hj4 : j < 4 := hj
    apply Fin.ext
    have hval := congrArg Fin.val hij
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
      first | omega | simp [fig1C] at hval
  · intro ⟨t, ht⟩
    have ht4 : t < 4 := ht
    rcases t with _ | _ | _ | _ | t
    · change IsColDecreasing fig1Matrix ⟨1, by decide⟩ 0 4
      refine ⟨by decide, by decide, by decide, ?_, by decide⟩
      dsimp only [fig1Matrix]
      decide
    · change IsColDecreasing fig1Matrix ⟨0, by decide⟩ 0 3
      refine ⟨by decide, by decide, by decide, ?_, by decide⟩
      dsimp only [fig1Matrix]
      decide
    · change IsColIncreasing fig1Matrix ⟨2, by decide⟩ 0 2
      refine ⟨by decide, by decide, by decide, ?_, by decide⟩
      dsimp only [fig1Matrix]
      decide
    · change IsColDecreasing fig1Matrix ⟨3, by decide⟩ 1 2
      refine ⟨by decide, by decide, by decide, ?_, by decide⟩
      dsimp only [fig1Matrix]
      decide
    · omega

/-- Sanity check 2: the `5 × 4` matrix from Figure 1 of `arXiv:1001.0529` admits a full
elimination sequence (`HasFullElimSequence fig1Matrix`). -/
theorem fig1Matrix_solvable : HasFullElimSequence fig1Matrix :=
  ⟨fig1C, fig1R, fig1Matrix_elim_witness⟩

/-- Sanity check 3: every prefix-free binary natural encoding is nonempty. -/
theorem encodeBinNat_length_pos (k : ℕ) : 0 < (encodeBinNat k).length := by
  unfold encodeBinNat
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end DriveCurated.Batch211.TC1104
