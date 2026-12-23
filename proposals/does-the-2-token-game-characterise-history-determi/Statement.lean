/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148db-SE738): does the
2-token game `G₂` characterise history-determinism of limit-average automata?

Source: Udi Boker and Karoliina Lehtinen, "Token games and history-deterministic quantitative
automata", LMCS 19(4):8 (2023), Section 6: "Similarly, we leave open whether the G2 game also
characterises history-determinism for limit-average automata and other quantitative automata."
and "The case of limit average automata is particularly interesting as it is a well-studied
value-function." They prove that `G₂` characterises history-determinism for `LimInf`, `LimSup`
and `Sup` automata. The Boolean parity case ("2-token theorem") was settled by Lehtinen and
Prakash (arXiv:2503.24244), which does not treat limit-average automata.

What `Goal` states: `LimInfAvgCase ∧ LimSupAvgCase`, where each case says: for every total
automaton with rational weights, Eve wins `G₂` iff the automaton is history-deterministic, for
the value function `LimInfAvg` (resp. `LimSupAvg`). The source says "limit-average" without
fixing the variant; both standard variants are stated, as separate definitions. A mixed answer
(one case true, the other false) makes `Goal` false. The direction "history-deterministic ⇒ Eve
wins `G₂`" is easy; the content is the converse.

Modelling choices:
* Automata: alphabet `Fin (alpha + 1)`, states `Fin (numStates + 1)`, initial state `0`, a list
  of weighted transitions with exact rational weights; total (every state has a transition on
  every letter), as the source requires.
* Values are compared exactly through cuts: `LimInfAvgGe u v` says `liminf avg u ≥ liminf avg v`
  (weights take finitely many values, so the limits are finite), similarly for `limsup`.
* Letter game: Eve's resolver maps the letters read so far (including the current one) to a
  transition; she wins if her run is valid and its value is at least that of every run on the
  word (i.e. at least the automaton's value).
* `G₂`: in round `i` Adam plays a letter, Eve picks a transition knowing the past rounds and the
  current letter, then Adam moves two tokens. Adam's word and token runs are universally
  quantified; since Eve's strategy is deterministic this equals quantifying over adaptive Adam
  strategies. Eve wins if her run is valid and its value is at least both token values.
-/
import Mathlib.Algebra.Order.Field.Rat

namespace Boundless.Problems.Curated.TwoTokenLimitAverageHistoryDeterminism

/-- A weighted transition `src --sym : weight--> dst`. -/
structure Trans (Q S : Nat) where
  src : Fin Q
  sym : Fin S
  weight : ℚ
  dst : Fin Q

/-- A nondeterministic quantitative automaton with initial state `0`. -/
structure Automaton where
  alpha : Nat
  numStates : Nat
  trans : List (Trans (numStates + 1) (alpha + 1))

abbrev Automaton.T (A : Automaton) := Trans (A.numStates + 1) (A.alpha + 1)

/-- Every state has a transition on every letter. -/
def Automaton.Total (A : Automaton) : Prop :=
  ∀ q a, ∃ t ∈ A.trans, t.src = q ∧ t.sym = a

/-- `v 0 + … + v n`. -/
def prefixSum (v : Nat → ℚ) : Nat → ℚ
  | 0 => v 0
  | n + 1 => prefixSum v n + v (n + 1)

/-- Average of the first `n + 1` weights. -/
def prefixAvg (v : Nat → ℚ) (n : Nat) : ℚ := prefixSum v n / (n + 1)

/-- `liminf avg u ≥ liminf avg v` (for bounded sequences). -/
def LimInfAvgGe (u v : Nat → ℚ) : Prop :=
  ∀ q : ℚ, (∃ N, ∀ n, N ≤ n → q ≤ prefixAvg v n) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n, N ≤ n → q - ε ≤ prefixAvg u n

/-- `limsup avg u ≥ limsup avg v` (for bounded sequences). -/
def LimSupAvgGe (u v : Nat → ℚ) : Prop :=
  ∀ q : ℚ, (∀ N, ∃ n, N ≤ n ∧ q ≤ prefixAvg v n) →
    ∀ ε : ℚ, 0 < ε → ∀ N, ∃ n, N ≤ n ∧ q - ε ≤ prefixAvg u n

/-- `ρ` is a run of `A` on `w` from the initial state. -/
def IsRun (A : Automaton) (w : Nat → Fin (A.alpha + 1)) (ρ : Nat → A.T) : Prop :=
  (ρ 0).src = 0 ∧ ∀ i, ρ i ∈ A.trans ∧ (ρ i).sym = w i ∧ (ρ (i + 1)).src = (ρ i).dst

/-- The first `n` entries of a sequence. -/
def takePrefix {α : Type} (s : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => takePrefix s n ++ [s n]

/-- History-determinism: Eve wins the letter game. -/
def IsHD (ge : (Nat → ℚ) → (Nat → ℚ) → Prop) (A : Automaton) : Prop :=
  ∃ σ : List (Fin (A.alpha + 1)) → A.T, ∀ w : Nat → Fin (A.alpha + 1),
    IsRun A w (fun i => σ (takePrefix w (i + 1))) ∧
    ∀ ρ, IsRun A w ρ → ge (fun i => (σ (takePrefix w (i + 1))).weight) (fun i => (ρ i).weight)

/-- One round of `G₂`: letter, Eve's transition, Adam's two token transitions. -/
structure Round (Q S : Nat) where
  sym : Fin S
  eve : Trans Q S
  adam₁ : Trans Q S
  adam₂ : Trans Q S

/-- History of the first `i` rounds. -/
def history {Q S : Nat} (σ : List (Round Q S) → Fin S → Trans Q S) (w : Nat → Fin S)
    (ρ₁ ρ₂ : Nat → Trans Q S) : Nat → List (Round Q S)
  | 0 => []
  | i + 1 =>
    history σ w ρ₁ ρ₂ i ++ [⟨w i, σ (history σ w ρ₁ ρ₂ i) (w i), ρ₁ i, ρ₂ i⟩]

/-- Eve wins the 2-token game `G₂(A)`. -/
def EveWinsG2 (ge : (Nat → ℚ) → (Nat → ℚ) → Prop) (A : Automaton) : Prop :=
  ∃ σ : List (Round (A.numStates + 1) (A.alpha + 1)) → Fin (A.alpha + 1) → A.T,
    ∀ (w : Nat → Fin (A.alpha + 1)) (ρ₁ ρ₂ : Nat → A.T), IsRun A w ρ₁ → IsRun A w ρ₂ →
      let e : Nat → A.T := fun i => σ (history σ w ρ₁ ρ₂ i) (w i)
      IsRun A w e ∧ ge (fun i => (e i).weight) (fun i => (ρ₁ i).weight) ∧
        ge (fun i => (e i).weight) (fun i => (ρ₂ i).weight)

/-- `G₂` characterises history-determinism of total `LimInfAvg` automata. -/
def LimInfAvgCase : Prop :=
  ∀ A : Automaton, A.Total → (EveWinsG2 LimInfAvgGe A ↔ IsHD LimInfAvgGe A)

/-- `G₂` characterises history-determinism of total `LimSupAvg` automata. -/
def LimSupAvgCase : Prop :=
  ∀ A : Automaton, A.Total → (EveWinsG2 LimSupAvgGe A ↔ IsHD LimSupAvgGe A)

def Goal : Prop := LimInfAvgCase ∧ LimSupAvgCase

end Boundless.Problems.Curated.TwoTokenLimitAverageHistoryDeterminism
