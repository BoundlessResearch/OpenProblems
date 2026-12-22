/-
Boundless Curated CS-E-DB-0124 (Drive B137db-DB703): is there a
Boolean relational algebra query that no composition of finite cursor machines and sorting
operations computes?

Source: M. Grohe, Y. Gurevich, D. Leinders, N. Schweikardt, J. Tyszkiewicz, J. Van den Bussche,
"Database Query Processing Using Finite Cursor Machines" (ICDT 2007; Theory of Computing Systems
44, 2009), Open Problem 6.2: "Is there a boolean relational algebra query that cannot be computed
by any composition of O(1)-FCMs (or even o(n)-FCMs) and sorting operations?" They show that every
semijoin-algebra query is computable by `O(1)`-FCMs on sorted inputs, that some queries outside
the semijoin algebra are too (Proposition 6.1), and that no `o(n)`-FCM decides `R ∩ S ≠ ∅` on
unsorted inputs (Theorems 4.3, 5.11, "valid for arbitrary background structures"); the
`O(1)` version is answered affirmatively only under a parameterized-complexity assumption and
for decidable background structures.

The source's model. A universe `E` of data elements is fixed together with a background
structure: arbitrary predicates on elements and arbitrary functions whose output is a bitstring
(they may mix elements and bitstrings); for sorting, `E` is totally ordered by `<`. An FCM has
finitely many modes, finitely many one-way cursors per input list, and bitstring registers; an
`f(n)`-FCM keeps at most `f(n)` bits in its registers on databases with `n` rows, and "arbitrary
computations on the registers" are allowed. Relational algebra selections and joins use
quantifier-free conditions over the element predicates (at least `=`).

What `Goal` states (`O(1)` form; `GoalSublinear` is the `o(n)` form): for every infinite
linearly ordered universe `E`, there are a schema `σ` and a Boolean relational algebra query `φ`
over `=` and `<` such that no finite composition of FCMs with `O(1)` (resp. `o(n)`) register bits
and sorting operations returns `φ(D)` on every database `D` over `E`.

Modelling choices (the caveat: background structures).
* Arbitrary background structure. An FCM step here is an arbitrary function of the mode, the
  register contents and the tuples (elements of `E`) currently under the cursors. This is exactly
  what a finite FCM program can compute over some background structure (put the needed
  bitstring-valued functions and predicates into the background), so quantifying over all
  machines quantifies over all background structures. An earlier version of this statement let
  machines compare cursor values only by `<` and `=` over `(ℕ, <)`; that is a special case in
  which separation is easier, so proving it would not settle the source's question.
* Relation to the source. The source fixes `E` and the background; `Goal` asks for a query that
  works against every background at once (the form of the source's own lower bounds), using only
  `=` and `<` in the query. Hence `Goal` implies a positive answer for every background structure,
  and a negative answer for any single background whose query predicates include `=` and `<`
  refutes `Goal`. The only case not covered is a positive answer in which the separating query
  must depend on the background.
* Queries: Boolean relational algebra queries are written as active-domain first-order sentences
  over the relations, `=` and `<` (equivalent by Codd's theorem).
* Databases: each relation is a finite, nonempty set of tuples (as in the source), given as a
  duplicate-free list in an arbitrary order; machines must be correct for every such list.
* Registers: a single bitstring register, truncated to `bitBudget n` bits after every step,
  `n` = number of input rows (the total size of several registers). `O(1)`: `bitBudget` bounded;
  `o(n)`: `c · bitBudget n ≤ n` eventually, for every `c`.
* Sorting: a sorting stage appends a copy of one table sorted lexicographically along a
  permutation of all its columns, each column ascending or descending (the source's
  `sort_{(i₁,…,iₚ),(dir₁,…,dirₚ)}`). An FCM stage appends its output table (the distinct tuples
  it emitted, each built from values under cursors) once it halts; the last stage halts with the
  Boolean answer. Every machine runs on all tables produced so far.
-/
import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

namespace Boundless.Problems.Curated.FiniteCursorMachinesSortingRelationalAlgebra

/-- A schema: the arities of the relations. -/
abbrev RelSchema := List ℕ

/-- A tuple of arity `r` over `E`. -/
abbrev RelTuple (E : Type) (r : ℕ) := Fin r → E

/-- A table: a list of tuples. -/
abbrev RelTable (E : Type) (r : ℕ) := List (RelTuple E r)

/-- A list instance over schema `σ`. -/
abbrev DBInstance (E : Type) (σ : RelSchema) := (i : Fin σ.length) → RelTable E (σ.get i)

section

variable {E : Type} [LinearOrder E]

/-- Total number of rows. -/
def dbTupleCount {σ : RelSchema} (D : DBInstance E σ) : ℕ :=
  (List.finRange σ.length).foldl (fun acc i => acc + (D i).length) 0

/-- All values occurring in `D`. -/
def activeDomain {σ : RelSchema} (D : DBInstance E σ) : List E :=
  (List.finRange σ.length).flatMap fun i =>
    (D i).flatMap fun t => (List.finRange (σ.get i)).map fun j => t j

/-- Equality of tuples as a Boolean. -/
def tupleEq {r : ℕ} (t₁ t₂ : RelTuple E r) : Bool :=
  (List.finRange r).all fun j => decide (t₁ j = t₂ j)

/-- Membership of a tuple in a table. -/
def tupleMem {r : ℕ} (t : RelTuple E r) (tab : RelTable E r) : Bool :=
  tab.any fun s => tupleEq t s

/-- First-order formulas over the relations of `σ`, `=` and `<` (variables are numbers). -/
inductive FOFormula (σ : RelSchema) where
  | rel (idx : Fin σ.length) (vars : Fin (σ.get idx) → ℕ)
  | eq (v₁ v₂ : ℕ)
  | lt (v₁ v₂ : ℕ)
  | not (φ : FOFormula σ)
  | and (φ ψ : FOFormula σ)
  | ex (v : ℕ) (φ : FOFormula σ)

/-- Free variables. -/
def foFreeVars {σ : RelSchema} : FOFormula σ → List ℕ
  | .rel idx vars => (List.finRange (σ.get idx)).map vars
  | .eq v₁ v₂ => [v₁, v₂]
  | .lt v₁ v₂ => [v₁, v₂]
  | .not φ => foFreeVars φ
  | .and φ ψ => foFreeVars φ ++ foFreeVars ψ
  | .ex v φ => (foFreeVars φ).filter (· != v)

/-- Active-domain evaluation. -/
def foEval {σ : RelSchema} (D : DBInstance E σ) (env : ℕ → E) : FOFormula σ → Bool
  | .rel idx vars => tupleMem (fun j => env (vars j)) (D idx)
  | .eq v₁ v₂ => decide (env v₁ = env v₂)
  | .lt v₁ v₂ => decide (env v₁ < env v₂)
  | .not φ => !(foEval D env φ)
  | .and φ ψ => foEval D env φ && foEval D env ψ
  | .ex v φ => (activeDomain D).any fun a => foEval D (fun w => if w = v then a else env w) φ

/-- Value of a sentence (the environment is irrelevant for sentences). -/
def evalBoolean [Inhabited E] {σ : RelSchema} (φ : FOFormula σ) (D : DBInstance E σ) : Bool :=
  foEval D (fun _ => default) φ

/-- Lexicographic comparison along `(column, ascending)` keys. -/
def tupleLexLe {r : ℕ} (keys : List (Fin r × Bool)) (t₁ t₂ : RelTuple E r) : Bool :=
  match keys with
  | [] => true
  | (col, asc) :: rest =>
      if t₁ col = t₂ col then tupleLexLe rest t₁ t₂
      else if asc then decide (t₁ col < t₂ col) else decide (t₂ col < t₁ col)

/-- Insert into a sorted table (duplicates dropped). -/
def insertSorted {r : ℕ} (keys : List (Fin r × Bool)) (t : RelTuple E r) :
    RelTable E r → RelTable E r
  | [] => [t]
  | h :: ts =>
      if tupleEq t h then h :: ts
      else if tupleLexLe keys t h then t :: h :: ts
      else h :: insertSorted keys t ts

/-- Sort a table lexicographically along `keys`. -/
def sortTable {r : ℕ} (keys : List (Fin r × Bool)) (tab : RelTable E r) : RelTable E r :=
  tab.foldl (fun acc t => insertSorted keys t acc) []

end

/-- What an FCM sees: mode, register, and for every cursor the tuple under it (`none` at the
end of the list). -/
structure FCMObs (E : Type) (σ : RelSchema) (numModes : ℕ) (numCursors : Fin σ.length → ℕ) where
  mode : Fin (numModes + 1)
  reg : List Bool
  cur : (i : Fin σ.length) → Fin (numCursors i) → Option (RelTuple E (σ.get i))

/-- One step: halt with an answer or not, new mode and register, which cursors advance, and
optionally an output tuple whose entries are cells under cursors. -/
structure FCMAction (σ : RelSchema) (numModes : ℕ) (numCursors : Fin σ.length → ℕ)
    (outArity : ℕ) where
  halt : Option Bool
  nextMode : Fin (numModes + 1)
  nextReg : List Bool
  advance : (i : Fin σ.length) → Fin (numCursors i) → Bool
  emit : Option (Fin outArity → (i : Fin σ.length) × Fin (numCursors i) × Fin (σ.get i))

/-- A finite cursor machine; `transition` is arbitrary (any background structure). -/
structure FCM (E : Type) (σ : RelSchema) (outArity : ℕ) where
  numModes : ℕ
  numCursors : Fin σ.length → ℕ
  bitBudget : ℕ → ℕ
  transition : FCMObs E σ numModes numCursors → FCMAction σ numModes numCursors outArity

/-- `o(n)` register bits. -/
def IsSublinearBudget (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * f n ≤ n

/-- `O(1)` register bits. -/
def IsConstantBudget (f : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, f n ≤ B

/-- Configuration of an FCM. -/
structure FCMState (E : Type) {σ : RelSchema} {outArity : ℕ} (M : FCM E σ outArity) where
  mode : Fin (M.numModes + 1)
  reg : List Bool
  pos : (i : Fin σ.length) → Fin (M.numCursors i) → ℕ
  outRows : RelTable E outArity
  halted : Option Bool

section

variable {E : Type} [LinearOrder E]

/-- Observation in a configuration. -/
def makeObs {σ : RelSchema} {outArity : ℕ} (M : FCM E σ outArity) (D : DBInstance E σ)
    (st : FCMState E M) : FCMObs E σ M.numModes M.numCursors :=
  { mode := st.mode, reg := st.reg, cur := fun i c => (D i)[st.pos i c]? }

/-- The tuple selected by `sel`, if all referenced cursors are on a row. -/
def emittedTuple [Inhabited E] {σ : RelSchema} {outArity : ℕ} {numCursors : Fin σ.length → ℕ}
    (D : DBInstance E σ) (pos : (i : Fin σ.length) → Fin (numCursors i) → ℕ)
    (sel : Fin outArity → (i : Fin σ.length) × Fin (numCursors i) × Fin (σ.get i)) :
    Option (RelTuple E outArity) :=
  if (List.finRange outArity).all fun k => decide (pos (sel k).1 (sel k).2.1 < (D (sel k).1).length)
  then some fun k => ((D (sel k).1)[pos (sel k).1 (sel k).2.1]?).elim default fun t => t (sel k).2.2
  else none

end

section

variable {E : Type} [LinearOrder E] [Inhabited E]

/-- One step: cursors only move forward; the register is truncated to `bitBudget n` bits. -/
def stepFCM {σ : RelSchema} {outArity : ℕ} (M : FCM E σ outArity) (D : DBInstance E σ)
    (st : FCMState E M) : FCMState E M :=
  match st.halted with
  | some _ => st
  | none =>
      let act := M.transition (makeObs M D st)
      { mode := act.nextMode
        reg := act.nextReg.take (M.bitBudget (dbTupleCount D))
        pos := fun i c =>
          if act.advance i c then min (st.pos i c + 1) (D i).length else st.pos i c
        outRows := match act.emit with
          | none => st.outRows
          | some sel =>
              match emittedTuple D st.pos sel with
              | some t => if tupleMem t st.outRows then st.outRows else st.outRows ++ [t]
              | none => st.outRows
        halted := act.halt }

/-- Initial configuration: mode 0, empty register, cursors on the first rows. -/
def initState {σ : RelSchema} {outArity : ℕ} (M : FCM E σ outArity) : FCMState E M :=
  { mode := 0, reg := [], pos := fun _ _ => 0, outRows := [], halted := none }

/-- Run for `fuel` steps. -/
def runFCM {σ : RelSchema} {outArity : ℕ} (M : FCM E σ outArity) (D : DBInstance E σ) :
    ℕ → FCMState E M → FCMState E M
  | 0, st => st
  | fuel + 1, st => runFCM M D fuel (stepFCM M D st)

end

/-- Append a table of arity `r` to an instance. -/
def appendTable {E : Type} {σ : RelSchema} {r : ℕ} (D : DBInstance E σ) (tab : RelTable E r) :
    DBInstance E (σ ++ [r]) :=
  fun i =>
    if h : i.val < σ.length then
      have hget : (σ ++ [r]).get i = σ.get ⟨i.val, h⟩ := by
        simp [List.getElem_append_left h]
      hget ▸ D ⟨i.val, h⟩
    else
      have heq : i.val = σ.length := by
        have hlt := i.isLt
        simp at hlt
        omega
      have hget : r = (σ ++ [r]).get i := by
        simp [heq]
      hget ▸ tab

/-- A composition of FCMs and sorting operations ending in a Boolean FCM. -/
inductive Pipeline (E : Type) : RelSchema → Type where
  | decide {σ : RelSchema} (M : FCM E σ 0) : Pipeline E σ
  | sortStage {σ : RelSchema} (idx : Fin σ.length) (keys : List (Fin (σ.get idx) × Bool))
      (rest : Pipeline E (σ ++ [σ.get idx])) : Pipeline E σ
  | fcmStage {σ : RelSchema} (outArity : ℕ) (M : FCM E σ outArity)
      (rest : Pipeline E (σ ++ [outArity])) : Pipeline E σ

/-- Every FCM obeys the register budget and every sort uses a permutation of all columns. -/
def Pipeline.WellFormed {E : Type} (Budget : (ℕ → ℕ) → Prop) :
    {σ : RelSchema} → Pipeline E σ → Prop
  | _, .decide M => Budget M.bitBudget
  | σ, .sortStage idx keys rest =>
      (keys.map Prod.fst).Nodup ∧ keys.length = σ.get idx ∧ rest.WellFormed Budget
  | _, .fcmStage _ M rest => Budget M.bitBudget ∧ rest.WellFormed Budget

/-- The pipeline halts on `D` with answer `ans` (every FCM stage halts). -/
def Pipeline.EvaluatesTo {E : Type} [LinearOrder E] [Inhabited E] :
    {σ : RelSchema} → Pipeline E σ → DBInstance E σ → Bool → Prop
  | _, .decide M, D, ans => ∃ fuel, (runFCM M D fuel (initState M)).halted = some ans
  | _, .sortStage idx keys rest, D, ans =>
      rest.EvaluatesTo (appendTable D (sortTable keys (D idx))) ans
  | _, .fcmStage _ M rest, D, ans =>
      ∃ (fuel : ℕ) (b : Bool), (runFCM M D fuel (initState M)).halted = some b ∧
        rest.EvaluatesTo (appendTable D (runFCM M D fuel (initState M)).outRows) ans

/-- A database: every relation is a nonempty duplicate-free list. -/
def IsDatabase {E : Type} [LinearOrder E] {σ : RelSchema} (D : DBInstance E σ) : Prop :=
  ∀ i : Fin σ.length, D i ≠ [] ∧ (D i).Pairwise (fun t₁ t₂ => tupleEq t₁ t₂ = false)

/-- Some Boolean relational algebra query is not computed by any well-formed pipeline. -/
def Separation (Budget : (ℕ → ℕ) → Prop) : Prop :=
  ∀ (E : Type) [LinearOrder E] [Infinite E] [Inhabited E],
    ∃ (σ : RelSchema) (φ : FOFormula σ), σ ≠ [] ∧ foFreeVars φ = [] ∧
      ∀ pipe : Pipeline E σ, pipe.WellFormed Budget →
        ¬ ∀ D : DBInstance E σ, IsDatabase D → pipe.EvaluatesTo D (evalBoolean φ D)

/-- Open Problem 6.2, `O(1)`-FCMs. -/
def Goal : Prop := Separation IsConstantBudget

/-- Open Problem 6.2, `o(n)`-FCMs (implies `Goal`). -/
def GoalSublinear : Prop := Separation IsSublinearBudget

end Boundless.Problems.Curated.FiniteCursorMachinesSortingRelationalAlgebra
