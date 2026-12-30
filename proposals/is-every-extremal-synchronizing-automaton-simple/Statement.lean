/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B168db-SE797): is every
extremal synchronizing automaton simple? (Rodaro–Venturi Conjecture 7.21.)

Source: E. Rodaro, A. Venturi, "Extremal synchronizing automata" (arXiv:2509.17992v2). The paper
states, verbatim, "Conjecture 7.21. Any extremal automaton is simple." Here an `n`-state complete
deterministic automaton is *extremal* when it is synchronizing and its shortest reset word has
length exactly `(n − 1)²` (it attains the Černý lower bound), and it is *simple* when its only
congruences are the trivial ones (equality and the universal relation). The paper does not prove
the conjecture; it is motivated by the fact that all known extremal automata are simple.

What `Goal` states: for every complete deterministic finite automaton `A` on `Fin n` states
(`n ≥ 2`) over a `Fin k` alphabet (`k ≥ 1`), if `A` is extremal — it has a reset word of length
`(n − 1)²` and no shorter reset word — then `A` is simple: every congruence on `A` is either
equality or the universal relation.

Modelling choices and caveats:
* `CompleteDFA.run` reads the letters of a word left to right from a state; a reset (synchronizing)
  word maps every state to one common state. This is the standard synchronization notion.
* Extremal = synchronizing with shortest reset word of length `(n − 1)²`: the definition packages
  both that a reset word of that length exists and that no reset word is shorter, so the shortest
  reset word has length exactly `(n − 1)²` (the Černý bound `(n − 1)²`). Nat subtraction `n − 1` is
  the intended `n − 1` since `n ≥ 2`.
* A congruence is an equivalence relation on states preserved by every transition letter. "Simple"
  is the triviality of the congruence lattice `{Δ, ∇}` (only equality `Δ` and the full relation
  `∇`); `IsSimple` says every congruence is one of these two.
* `n ≥ 2` excludes the degenerate one-state automaton, for which "simple" is vacuous.
* This is an auxiliary conjecture tied to the Černý conjecture, not the Černý conjecture itself.
  It is distinct from the Černý conjecture on reset-word length (CS-D-LANG-0002, "how short can a
  reset word be?") and from the lifting/hereditariness conjecture of the same paper. Related
  reset-threshold entries: CS-D-LANG-0075 (Szykuła–Vorel, Eulerian automata), CS-D-LANG-0179
  (one-cluster automata, `(n−1)²`).
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.ExtremalSynchronizingAutomataSimple

/-- A complete deterministic finite automaton (DFA) on `numStates ≥ 1` states and
`alphabetSize ≥ 1` letters, given by its transition function `delta`. -/
structure CompleteDFA where
  numStates : Nat
  numStatesPos : numStates ≥ 1
  alphabetSize : Nat
  alphabetPos : alphabetSize ≥ 1
  delta : Fin numStates → Fin alphabetSize → Fin numStates

/-- Action of a word `w` on a state `q`: read the letters of `w` left to right. -/
def CompleteDFA.run (A : CompleteDFA) (q : Fin A.numStates) :
    List (Fin A.alphabetSize) → Fin A.numStates
  | [] => q
  | c :: cs => A.run (A.delta q c) cs

/-- A word `w` is a reset (synchronizing) word for `A` if it maps all states to a single state. -/
def CompleteDFA.IsResetWord (A : CompleteDFA) (w : List (Fin A.alphabetSize)) : Prop :=
  ∃ target : Fin A.numStates, ∀ q : Fin A.numStates, A.run q w = target

/-- `A` is extremal (Černý-extremal) if it is synchronizing and its shortest reset word has
length `(n − 1)²`, attaining the Černý lower bound. -/
def CompleteDFA.IsExtremal (A : CompleteDFA) : Prop :=
  (∃ w, A.IsResetWord w ∧ w.length = (A.numStates - 1) ^ 2) ∧
  (∀ w, A.IsResetWord w → w.length ≥ (A.numStates - 1) ^ 2)

/-- A congruence on `A`: an equivalence relation on states preserved by all transition letters. -/
structure DFACongruence (A : CompleteDFA) where
  rel : Fin A.numStates → Fin A.numStates → Prop
  refl : ∀ q, rel q q
  symm : ∀ q₁ q₂, rel q₁ q₂ → rel q₂ q₁
  trans : ∀ q₁ q₂ q₃, rel q₁ q₂ → rel q₂ q₃ → rel q₁ q₃
  compat : ∀ q₁ q₂ c, rel q₁ q₂ → rel (A.delta q₁ c) (A.delta q₂ c)

/-- `A` is simple if it has no proper non-trivial congruence: every congruence is either equality
(`Δ`) or the universal relation (`∇`). -/
def CompleteDFA.IsSimple (A : CompleteDFA) : Prop :=
  ∀ ρ : DFACongruence A,
    (∀ q₁ q₂, ρ.rel q₁ q₂ ↔ q₁ = q₂) ∨ (∀ q₁ q₂, ρ.rel q₁ q₂)

/-- **Rodaro–Venturi Conjecture 7.21 (arXiv:2509.17992v2).** Every extremal synchronizing
automaton (with shortest reset word of length `(n − 1)²`) on at least two states is simple. -/
def Goal : Prop :=
  ∀ A : CompleteDFA, A.numStates ≥ 2 → A.IsExtremal → A.IsSimple

end Boundless.Problems.Curated.ExtremalSynchronizingAutomataSimple
