/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B123db-SE663): are
history-deterministic Büchi timed automata determinizable?

Source (Sougata Bose, Thomas A. Henzinger, Karoliina Lehtinen, Sven Schewe and Patrick Totzke,
"History-deterministic Timed Automata", LMCS 20(4), 2024, arXiv:2304.03183, conclusion): "We leave
open the comparative expressiveness of history-deterministic Büchi timed automata: are they
determinizable?" The paper shows that history-deterministic safety and reachability timed automata
are determinizable, while history-deterministic coBüchi timed automata are not (Theorem 4.15); the
authors conjecture a positive answer for Büchi.

What `Goal` states (the conjectured positive answer): for every complete history-deterministic
Büchi timed automaton `A` there is a complete deterministic Büchi timed automaton `D` over the same
alphabet (with any number of clocks) that accepts the same timed ω-language.

Modelling choices:
* Guards are Boolean combinations of `x ≤ n`, `x < n`, `x - y ≤ n`, `x - y < n` with natural `n`
  (diagonal constraints allowed; negation gives the other comparisons).
* Acceptance is state-based Büchi (accepting states visited infinitely often). For both
  history-deterministic and deterministic timed automata this has the same expressive power as
  transition-based acceptance.
* Timed words are infinite sequences of letters with nonnegative real delays; zero delays and Zeno
  words are allowed (the paper notes its results do not depend on these conventions).
* A resolver chooses the next transition from the timed prefix read so far (including the current
  letter and delay) and the transitions taken so far; `A` is history-deterministic when some
  resolver produces an accepting run on every word of its language.
* Completeness: from every state, valuation and letter some transition is enabled. Determinism: at
  most one transition is enabled.
-/
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.HistoryDeterministicBuchiTimedDeterminizable

/-- Clock valuations. -/
abbrev ClockValuation (k : Nat) := Fin k → ℝ

/-- All clocks nonnegative. -/
def ClockValuation.IsNonneg {k : Nat} (ν : ClockValuation k) : Prop :=
  ∀ c : Fin k, (0 : ℝ) ≤ ν c

/-- Let time `d` elapse. -/
def ClockValuation.delay {k : Nat} (ν : ClockValuation k) (d : ℝ) : ClockValuation k :=
  fun c => ν c + d

/-- Reset the flagged clocks. -/
def ClockValuation.reset {k : Nat} (ν : ClockValuation k) (resets : Fin k → Bool) :
    ClockValuation k :=
  fun c => if resets c then (0 : ℝ) else ν c

/-- Clock guards: Boolean combinations of (diagonal) clock constraints. -/
inductive ClockGuard (k : Nat) where
  | tt
  | leConst (x : Fin k) (n : Nat)
  | ltConst (x : Fin k) (n : Nat)
  | diffLe (x y : Fin k) (n : Nat)
  | diffLt (x y : Fin k) (n : Nat)
  | neg (g : ClockGuard k)
  | conj (g₁ g₂ : ClockGuard k)

/-- Satisfaction of a guard. -/
def ClockGuard.eval {k : Nat} (ν : ClockValuation k) : ClockGuard k → Prop
  | .tt => True
  | .leConst x n => ν x ≤ (n : ℝ)
  | .ltConst x n => ν x < (n : ℝ)
  | .diffLe x y n => ν x - ν y ≤ (n : ℝ)
  | .diffLt x y n => ν x - ν y < (n : ℝ)
  | .neg g => ¬ g.eval ν
  | .conj g₁ g₂ => g₁.eval ν ∧ g₂.eval ν

/-- A transition `(src, guard, letter, resets, dst)`. -/
structure TATransition (numStates numClocks alphabetSize : Nat) where
  src : Fin numStates
  guard : ClockGuard numClocks
  letter : Fin alphabetSize
  resets : Fin numClocks → Bool
  dst : Fin numStates

/-- A Büchi timed automaton with an initial state and a nonempty alphabet. -/
structure BuchiTA where
  numStates : Nat
  numClocks : Nat
  alphabetSize : Nat
  initState : Fin numStates
  alphabetNonempty : 0 < alphabetSize
  transitions : List (TATransition numStates numClocks alphabetSize)
  accepting : Fin numStates → Bool

/-- Completeness: some transition is enabled from every state, valuation and letter. -/
def BuchiTA.IsComplete (A : BuchiTA) : Prop :=
  ∀ (s : Fin A.numStates) (ν : ClockValuation A.numClocks), ν.IsNonneg →
    ∀ a : Fin A.alphabetSize, ∃ i : Fin A.transitions.length,
      A.transitions[i].src = s ∧ A.transitions[i].letter = a ∧ A.transitions[i].guard.eval ν

/-- Determinism: at most one transition is enabled from every state, valuation and letter. -/
def BuchiTA.IsDeterministic (A : BuchiTA) : Prop :=
  ∀ (s : Fin A.numStates) (ν : ClockValuation A.numClocks), ν.IsNonneg →
    ∀ (a : Fin A.alphabetSize) (i j : Fin A.transitions.length),
      A.transitions[i].src = s → A.transitions[j].src = s →
      A.transitions[i].letter = a → A.transitions[j].letter = a →
      A.transitions[i].guard.eval ν → A.transitions[j].guard.eval ν → i = j

/-- Infinite timed words: letters with nonnegative delays. -/
structure TimedWord (alphabetSize : Nat) where
  letter : Nat → Fin alphabetSize
  delay : Nat → ℝ
  delay_nonneg : ∀ i : Nat, (0 : ℝ) ≤ delay i

/-- Transport a timed word along an equality of alphabet sizes. -/
def TimedWord.cast {m n : Nat} (h : m = n) (w : TimedWord m) : TimedWord n where
  letter := fun i => Fin.cast h (w.letter i)
  delay := w.delay
  delay_nonneg := w.delay_nonneg

/-- `(tr, st, val)` is a run of `A` on `w`. -/
def IsValidRun (A : BuchiTA) (w : TimedWord A.alphabetSize)
    (tr : Nat → Fin A.transitions.length) (st : Nat → Fin A.numStates)
    (val : Nat → ClockValuation A.numClocks) : Prop :=
  st 0 = A.initState ∧ val 0 = (fun _ => (0 : ℝ)) ∧
  ∀ i : Nat,
    A.transitions[tr i].src = st i ∧
    A.transitions[tr i].letter = w.letter i ∧
    A.transitions[tr i].guard.eval ((val i).delay (w.delay i)) ∧
    st (i + 1) = A.transitions[tr i].dst ∧
    val (i + 1) = ((val i).delay (w.delay i)).reset A.transitions[tr i].resets

/-- Büchi acceptance: accepting states infinitely often. -/
def IsBuchiAccepting (A : BuchiTA) (st : Nat → Fin A.numStates) : Prop :=
  ∀ N : Nat, ∃ i : Nat, N ≤ i ∧ A.accepting (st i) = true

/-- The timed ω-language of `A`. -/
def TimedLanguage (A : BuchiTA) (w : TimedWord A.alphabetSize) : Prop :=
  ∃ (tr : Nat → Fin A.transitions.length) (st : Nat → Fin A.numStates)
    (val : Nat → ClockValuation A.numClocks),
    IsValidRun A w tr st val ∧ IsBuchiAccepting A st

/-- A resolver picks the `n`-th transition from the `n` transitions taken so far and the timed
letters `(d₀, a₀), …, (dₙ, aₙ)` read so far. -/
abbrev Resolver (A : BuchiTA) :=
  (n : Nat) → (Fin n → Fin A.transitions.length) →
    (Fin (n + 1) → ℝ × Fin A.alphabetSize) → Fin A.transitions.length

/-- The first `n` transitions chosen by a resolver on `w`. -/
def resolverPrefix (A : BuchiTA) (res : Resolver A) (w : TimedWord A.alphabetSize) :
    (n : Nat) → (Fin n → Fin A.transitions.length)
  | 0 => fun i => Fin.elim0 i
  | n + 1 =>
    let prev := resolverPrefix A res w n
    let nextTr := res n prev (fun j => (w.delay j.val, w.letter j.val))
    fun i => if h : i.val < n then prev ⟨i.val, h⟩ else nextTr

/-- The transition sequence chosen by a resolver on `w`. -/
def resolverRun (A : BuchiTA) (res : Resolver A) (w : TimedWord A.alphabetSize) (i : Nat) :
    Fin A.transitions.length :=
  resolverPrefix A res w (i + 1) ⟨i, Nat.lt_succ_self i⟩

/-- States visited along a transition sequence. -/
def inducedStates (A : BuchiTA) (tr : Nat → Fin A.transitions.length) : Nat → Fin A.numStates
  | 0 => A.initState
  | i + 1 => A.transitions[tr i].dst

/-- Clock valuations along a transition sequence on `w`. -/
def inducedVals (A : BuchiTA) (w : TimedWord A.alphabetSize)
    (tr : Nat → Fin A.transitions.length) : Nat → ClockValuation A.numClocks
  | 0 => fun _ => (0 : ℝ)
  | i + 1 => ((inducedVals A w tr i).delay (w.delay i)).reset A.transitions[tr i].resets

/-- History-determinism: some resolver builds an accepting run on every accepted word. -/
def BuchiTA.IsHistoryDeterministic (A : BuchiTA) : Prop :=
  ∃ res : Resolver A, ∀ w : TimedWord A.alphabetSize, TimedLanguage A w →
    IsValidRun A w (resolverRun A res w) (inducedStates A (resolverRun A res w))
        (inducedVals A w (resolverRun A res w)) ∧
      IsBuchiAccepting A (inducedStates A (resolverRun A res w))

/-- Conjectured positive answer: every complete history-deterministic Büchi timed automaton is
equivalent to a complete deterministic Büchi timed automaton. -/
def Goal : Prop :=
  ∀ A : BuchiTA, A.IsComplete → A.IsHistoryDeterministic →
    ∃ (D : BuchiTA) (hEq : D.alphabetSize = A.alphabetSize),
      D.IsComplete ∧ D.IsDeterministic ∧
      ∀ w : TimedWord A.alphabetSize, TimedLanguage A w ↔ TimedLanguage D (w.cast hEq.symm)

end Boundless.Problems.Curated.HistoryDeterministicBuchiTimedDeterminizable
