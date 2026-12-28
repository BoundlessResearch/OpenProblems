import Std

/-!
CS-E-DB-0052. Polynomial-time decidability of set resilience for abc or bcd.

The specification quantifies over deletions. The machine receives only the
encoded database and budget. Each transition sees a control state and the
two stack tops, and can perform at most one elementary edit per stack.
-/

namespace Boundless.Curated.CS_E_DB_0052

inductive Label where
  | a | b | c | d
  deriving DecidableEq, Repr

structure Fact (n : Nat) where
  src : Fin n
  label : Label
  dst : Fin n
  deriving DecidableEq, Repr

abbrev Database (n : Nat) := List (Fact n)

/-- Membership is by triple. Removing a triple removes every copy. -/
def survives {n : Nat} (db removed : Database n) (e : Fact n) : Prop :=
  e ∈ db ∧ e ∉ removed

/-- The endpoints are free and none of the four vertices must be distinct. -/
def hasWalk {n : Nat} (db removed : Database n) (i j k : Label) : Prop :=
  ∃ u v w x : Fin n,
    survives db removed ⟨u, i, v⟩ ∧
    survives db removed ⟨v, j, w⟩ ∧
    survives db removed ⟨w, k, x⟩

/-- One shared deletion set, with cost one per distinct fact. -/
def withinBudget {n : Nat} (db : Database n) (k : Nat) : Prop :=
  ∃ removed : Database n,
    removed.Nodup ∧ (∀ e ∈ removed, e ∈ db) ∧ removed.length ≤ k ∧
    ¬ (hasWalk db removed .a .b .c ∨ hasWalk db removed .b .c .d)

inductive Symbol where
  | bit (b : Bool)
  | sep
  | tag (l : Label)
  deriving DecidableEq, Repr

abbrev Stack := List Symbol

/-- Most significant digit first, including one digit for zero. -/
def field (x : Nat) : Stack :=
  (Nat.toDigits 2 x).map (fun c => Symbol.bit (c == '1')) ++ [.sep]

def encodeFact {n : Nat} (e : Fact n) : Stack :=
  field e.src.val ++ [.tag e.label] ++ field e.dst.val

/-- Binary vertex bound, binary budget, then zero or more records. -/
def encode {n : Nat} (db : Database n) (k : Nat) : Stack :=
  field n ++ field k ++ db.flatMap encodeFact

inductive Edit where
  | stay
  | pop
  | push (s : Symbol)

def editStack (s : Stack) : Edit → Stack
  | .stay => s
  | .pop => s.tail
  | .push x => x :: s

inductive Action (q : Nat) where
  | halt (answer : Bool)
  | move (state : Fin q) (left right : Edit)

/-- Both the domain and the range of the transition table are finite. -/
structure Machine (q : Nat) where
  start : Fin q
  step : Fin q → Option Symbol → Option Symbol → Action q

/-- Each transition, including the halting transition, costs one step.
A timeout produces no answer. The list head is the top of a stack. -/
def run {q : Nat} (m : Machine q) : Nat → Fin q → Stack → Stack → Option Bool
  | 0, _, _, _ => none
  | t + 1, state, left, right =>
    match m.step state left.head? right.head? with
    | .halt b => some b
    | .move next l r => run m t next (editStack left l) (editStack right r)

/-- Does one uniform deterministic machine decide the fixed query's
budget problem in polynomial time in the encoded input length? -/
def OpenProblem : Prop :=
  ∃ (q : Nat) (m : Machine q) (c d : Nat),
    ∀ (n : Nat) (db : Database n) (k : Nat),
      let input := encode db k
      ∃ answer : Bool,
        run m (c * (input.length + 1) ^ d) m.start [] input = some answer ∧
        (answer = true ↔ withinBudget db k)

end Boundless.Curated.CS_E_DB_0052
