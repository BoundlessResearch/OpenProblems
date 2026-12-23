/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B145db-SE727): Colcombet's
Conjecture 4 — is every data language that is accepted by a register automaton, and whose complement
is too, accepted by a strongly unambiguous register automaton?

Source: Thomas Colcombet, "Forms of Determinism for Automata" (invited talk, STACS 2012, LIPIcs 14,
pp. 1–23), Section 3.3, p. 9: "Conjecture 4. The class of data languages that are accepted by
register automata and whose complements are accepted by register automata coincide with the class
of data languages accepted by strongly unambiguous automata." A strongly unambiguous automaton
(Definition 4) is a pair of unambiguous automata, one for the language and one for its complement.
"One direction is straightforward" (strongly unambiguous ⇒ both sides register-recognisable), so the
open content is the forward implication, which is what `Goal` states.

What `Goal` states: for every finite alphabet `Fin α` and every data language `L` of words over
`Fin α × ℕ`, if `L` and its complement are each accepted by some register automaton, then `L` and its
complement are each accepted by some UNAMBIGUOUS register automaton.

Modelling choices and caveats:
* Register automata as in Colcombet, Section 3.3: finitely many states and registers; a transition
  `(p, a, u₁, …, u_k, q)` carries for each register a finite sequence of actions `=` (register equals
  the current data value), `≠` (register differs from it) and `guess` (register gets an arbitrary
  data value). Several initial and final states are allowed.
* Initial register contents: every register starts with a fixed blank value `none`, distinct from
  all data values (so `=` fails and `≠` succeeds on it), as in Colcombet's convention for
  deterministic register automata ("the register share a common data value at the beginning of the
  run, say ⊥ ∉ D"). Colcombet's informal general model lets the initial contents be arbitrary; taken
  literally with runs as configuration sequences, that would make every automaton with a register
  ambiguous on every accepted word (the unused initial values are free), so the conjecture would be
  trivially false. The blank start removes this degenerate case; arbitrary initial values are still
  available through a first `guess`.
* A run on a word of length `n` is its sequence of `n + 1` configurations (control state and
  register contents after each letter); intermediate values inside an action sequence are not part
  of the run. Unambiguous: every word has at most one accepting run.
-/
namespace Boundless.Problems.Curated.StronglyUnambiguousRegisterAutomata

/-- Data words over the finite alphabet `Fin α` with data values in `ℕ`. -/
abbrev DataWord (α : Nat) := List (Fin α × Nat)

/-- Register actions: test equal, test different, guess a new value. -/
inductive RegAction where
  | eq
  | neq
  | guess

/-- Effect of an action sequence on one register when the current data value is `d`; `none` is
the initial blank, distinct from every data value. -/
inductive ActionsStep (d : Nat) : List RegAction → Option Nat → Option Nat → Prop where
  | nil (v : Option Nat) : ActionsStep d [] v v
  | eq {rest : List RegAction} {v v' : Option Nat} :
      v = some d → ActionsStep d rest v v' → ActionsStep d (.eq :: rest) v v'
  | neq {rest : List RegAction} {v v' : Option Nat} :
      v ≠ some d → ActionsStep d rest v v' → ActionsStep d (.neq :: rest) v v'
  | guess {rest : List RegAction} {v v' : Option Nat} (e : Nat) :
      ActionsStep d rest (some e) v' → ActionsStep d (.guess :: rest) v v'

/-- A transition `(p, a, u₁, …, u_k, q)`. -/
structure Transition (α q k : Nat) where
  src : Fin q
  letter : Fin α
  actions : Fin k → List RegAction
  dst : Fin q

/-- A register automaton with `q` states and `k` registers. -/
structure RegisterAutomaton (α q k : Nat) where
  init : Fin q → Bool
  accept : Fin q → Bool
  transitions : List (Transition α q k)

/-- Configurations: control state and register contents. -/
abbrev Config (q k : Nat) := Fin q × (Fin k → Option Nat)

/-- One step reading `(a, d)` from `c₁` to `c₂`, by some transition. -/
def Step {α q k : Nat} (A : RegisterAutomaton α q k) (c₁ : Config q k) (x : Fin α × Nat)
    (c₂ : Config q k) : Prop :=
  ∃ t ∈ A.transitions, t.src = c₁.1 ∧ t.letter = x.1 ∧ t.dst = c₂.1 ∧
    ∀ r : Fin k, ActionsStep x.2 (t.actions r) (c₁.2 r) (c₂.2 r)

/-- Accepting runs on `w`: `w.length + 1` configurations, starting in an initial state with blank
registers and ending in an accepting state. -/
def IsAcceptingRun {α q k : Nat} (A : RegisterAutomaton α q k) (w : DataWord α)
    (run : Fin (w.length + 1) → Config q k) : Prop :=
  A.init (run ⟨0, Nat.zero_lt_succ _⟩).1 = true ∧
  (∀ r : Fin k, (run ⟨0, Nat.zero_lt_succ _⟩).2 r = none) ∧
  A.accept (run ⟨w.length, Nat.lt_succ_self _⟩).1 = true ∧
  ∀ (i : Nat) (hi : i < w.length),
    Step A (run ⟨i, Nat.lt_succ_of_lt hi⟩) (w[i]'hi) (run ⟨i + 1, Nat.succ_lt_succ hi⟩)

/-- The language of `A`. -/
def Lang {α q k : Nat} (A : RegisterAutomaton α q k) (w : DataWord α) : Prop :=
  ∃ run, IsAcceptingRun A w run

/-- At most one accepting run per word. -/
def IsUnambiguous {α q k : Nat} (A : RegisterAutomaton α q k) : Prop :=
  ∀ (w : DataWord α) (run₁ run₂ : Fin (w.length + 1) → Config q k),
    IsAcceptingRun A w run₁ → IsAcceptingRun A w run₂ → run₁ = run₂

/-- `L` is accepted by a register automaton (unambiguous if `unamb = true`). -/
def Recognised {α : Nat} (unamb : Bool) (L : DataWord α → Prop) : Prop :=
  ∃ (q k : Nat) (A : RegisterAutomaton α q k),
    (unamb = true → IsUnambiguous A) ∧ ∀ w, Lang A w ↔ L w

/-- Colcombet's Conjecture 4 (open direction): if a data language and its complement are accepted
by register automata, then both are accepted by unambiguous register automata. -/
def Goal : Prop :=
  ∀ (α : Nat) (L : DataWord α → Prop),
    Recognised false L → Recognised false (fun w => ¬ L w) →
      Recognised true L ∧ Recognised true (fun w => ¬ L w)

end Boundless.Problems.Curated.StronglyUnambiguousRegisterAutomata
