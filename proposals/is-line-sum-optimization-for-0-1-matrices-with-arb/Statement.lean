import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# TC1172: Polynomial-Time Solvability of Line Sum Optimization

Source: Shmuel Onn,
"On Line Sum Optimization", arXiv:2012.02617v1 [math.OC] (Linear Algebra and its
Applications 610, 2021), Abstract and Section 1.

Given positive integers `m, n`, a prescribed number of nonzero entries `e ≤ m * n`,
and arbitrary (not necessarily identical, convex, or monotone) integer-valued
functions `g_i : {0, ..., n} → ℤ` (`i ∈ Fin m`) and `f_j : {0, ..., m} → ℤ`
(`j ∈ Fin n`), the *line sum optimization problem* asks for a `(0, 1)`-matrix
`A ∈ {0, 1}^{m × n}` with `∑_{i, j} A_{i, j} = e` minimizing
  `∑_i g_i(r_i(A)) + ∑_j f_j(c_j(A))`,
where `r_i(A)` and `c_j(A)` are the row and column sums of `A`.

Decision version (`LineSumOptLang`): given `(m, n, e, g, f, bound)` with `g, f, bound`
encoded in **binary** (standard logarithmic bit-length, avoiding unary blowup), does
there exist `A ∈ {0, 1}^{m × n}` with `e` ones and total cost `≤ bound`?

Formalization notes:
  - Uses a self-contained deterministic one-tape Turing machine (`TM`, `InP`).
  - Fixes two flaws in Batch 228 `Domain6_TheoryCS.lean`: (1) uses binary integer
    encoding (`encodeIntBin`) instead of unary `encodeNat`, so `InP` expresses true
    polynomial time rather than pseudo-polynomial time; and (2) restores the
    prescribed nonzero entry count `e ≤ m * n` from Onn's problem statement.
-/

namespace DriveCurated.Batch228.TC1172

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
structure Instruction (k : Nat) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : Nat) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : Nat
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `fuel` steps. -/
def run (M : TM) : Nat → Fin M.numStates → Tape → Option Bool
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
def polyBound (c d n : Nat) : Nat :=
  c * (n + 1) ^ d + c

/-- Polynomial-time decidability (`P`). -/
def InP (L : Language) : Prop :=
  ∃ (c d : Nat) (M : TM), ∀ x : List Bool,
    (L x → run M (polyBound c d x.length) M.start (initTape x) = some true) ∧
    (¬ L x → run M (polyBound c d x.length) M.start (initTape x) = some false)

/-! ### Prefix-Free Binary Encoding -/

/-- Prefix-free pairing of two bitstrings: length of `x` in unary, delimiter `false`,
    then `x`, then `y`. Total length is `2 * x.length + 1 + y.length`. -/
def pairBits (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

/-- Little-endian binary encoding of a natural number (`O(log(n + 2))` bits). -/
def encodeNatBin : Nat → List Bool
  | 0 => []
  | n + 1 =>
      let m := n + 1
      (m % 2 == 1) :: encodeNatBin (m / 2)
termination_by n => n

/-- Signed binary encoding of an integer (`O(log(|z| + 2))` bits). -/
def encodeIntBin (z : Int) : List Bool :=
  decide (z < 0) :: encodeNatBin z.natAbs

/-- Prefix-free encoding of a list of integers using binary encodings (linear in total
    bit-length of the list elements). -/
def encodeIntListBin : List Int → List Bool
  | [] => [false]
  | z :: zs => true :: pairBits (encodeIntBin z) (encodeIntListBin zs)

/-! ### Line Sum Optimization Problem -/

/-- An instance of the decision version of Line Sum Optimization (Onn 2020):
    dimensions `m, n ≥ 1`, prescribed number of ones `e ≤ m * n`, explicit tables of
    arbitrary row-sum costs `rowCost i : Fin (n + 1) → Int` and column-sum costs
    `colCost j : Fin (m + 1) → Int`, and integer threshold `bound`. -/
structure LineSumInst where
  m : Nat
  n : Nat
  hm : 0 < m
  hn : 0 < n
  e : Nat
  he : e ≤ m * n
  rowCost : Fin m → Fin (n + 1) → Int
  colCost : Fin n → Fin (m + 1) → Int
  bound : Int

/-- Row sum of a `(0, 1)`-matrix `A : Fin m → Fin n → Bool` in row `i`. -/
def rowSum {m n : Nat} (A : Fin m → Fin n → Bool) (i : Fin m) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => A i j = true)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ (fun j : Fin n => A i j = true)).trans_eq
      (by simp))⟩

/-- Column sum of a `(0, 1)`-matrix `A : Fin m → Fin n → Bool` in column `j`. -/
def colSum {m n : Nat} (A : Fin m → Fin n → Bool) (j : Fin n) : Fin (m + 1) :=
  ⟨(Finset.univ.filter (fun i : Fin m => A i j = true)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le Finset.univ (fun i : Fin m => A i j = true)).trans_eq
      (by simp))⟩

/-- Total number of `1` entries in `A`. -/
def totalOnes {m n : Nat} (A : Fin m → Fin n → Bool) : Nat :=
  ∑ i : Fin m, (rowSum A i).val

/-- Line-sum objective `∑_i g_i(r_i(A)) + ∑_j f_j(c_j(A))`. -/
def lineSumObj (I : LineSumInst) (A : Fin I.m → Fin I.n → Bool) : Int :=
  (∑ i : Fin I.m, I.rowCost i (rowSum A i)) +
  (∑ j : Fin I.n, I.colCost j (colSum A j))

/-- Feasibility predicate: there exists a `(0, 1)`-matrix with `e` ones and total cost
    at most `bound`. -/
def HasFeasibleLineSumMatrix (I : LineSumInst) : Prop :=
  ∃ A : Fin I.m → Fin I.n → Bool, totalOnes A = I.e ∧ lineSumObj I A ≤ I.bound

/-- Canonical binary encoding of a `LineSumInst`, with bit-length
    `O(m * n + ∑_{i, s} log(|g_i(s)| + 2) + ∑_{j, t} log(|f_j(t)| + 2) + log(|bound| + 2))`. -/
def encodeLineSumInst (I : LineSumInst) : List Bool :=
  let rowsFlat : List Int :=
    (List.finRange I.m).flatMap (fun i =>
      (List.finRange (I.n + 1)).map (fun s => I.rowCost i s))
  let colsFlat : List Int :=
    (List.finRange I.n).flatMap (fun j =>
      (List.finRange (I.m + 1)).map (fun s => I.colCost j s))
  pairBits (encodeNatBin I.m)
    (pairBits (encodeNatBin I.n)
      (pairBits (encodeNatBin I.e)
        (pairBits (encodeIntBin I.bound)
          (pairBits (encodeIntListBin rowsFlat) (encodeIntListBin colsFlat)))))

/-- Decision language of feasible Line Sum Optimization instances. -/
def LineSumOptLang : Language :=
  fun x => ∃ I : LineSumInst, x = encodeLineSumInst I ∧ HasFeasibleLineSumMatrix I

/-- **Open Problem TC1172** (Shmuel Onn `arXiv:2012.02617v1`, Abstract & Section 1):
    Line Sum Optimization over `(0, 1)`-matrices with arbitrary row-sum and column-sum
    cost functions is solvable in deterministic polynomial time. -/
def LineSumOptimizationInP : Prop :=
  InP LineSumOptLang

/-- Sanity check: On a `1 × 1` instance requiring `e = 1` with `g_0(1) = 3, f_0(1) = 4`,
    `bound = 7` is feasible while `bound = 6` is infeasible. -/
theorem sanity_1x1_threshold :
    let mkInst (b : Int) : LineSumInst := {
      m := 1, n := 1, hm := by decide, hn := by decide,
      e := 1, he := by decide,
      rowCost := fun _ s => if s.val = 1 then 3 else 0,
      colCost := fun _ s => if s.val = 1 then 4 else 0,
      bound := b
    }
    HasFeasibleLineSumMatrix (mkInst 7) ∧ ¬ HasFeasibleLineSumMatrix (mkInst 6) := by
  dsimp only
  constructor
  · refine ⟨fun _ _ => true, ?_, ?_⟩ <;> decide
  · rintro ⟨A, h1, h2⟩
    cases hA : A 0 0
    · have hAeq : A = fun _ _ => false := by
        funext ⟨i, hi⟩ ⟨j, hj⟩
        have hi0 : i = 0 := by change i < 1 at hi; omega
        have hj0 : j = 0 := by change j < 1 at hj; omega
        subst hi0; subst hj0; exact hA
      subst hAeq
      exact absurd h1 (by decide)
    · have hAeq : A = fun _ _ => true := by
        funext ⟨i, hi⟩ ⟨j, hj⟩
        have hi0 : i = 0 := by change i < 1 at hi; omega
        have hj0 : j = 0 := by change j < 1 at hj; omega
        subst hi0; subst hj0; exact hA
      subst hAeq
      exact absurd h2 (by decide)

end DriveCurated.Batch228.TC1172
