/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B203ai-AS1567): if the Černý
conjecture fails, must a simple counterexample with the minimum number of states be irreducible?
(Rodaro–Venturi Open Problem 8.1.)

Source: E. Rodaro, R. Venturi, "On the structure of possible minimal counterexamples to the Černý
conjecture" (arXiv:2612.02285v1, December 2026), Open Problem 8.1, verbatim: "Assume that the Černý
conjecture is false, and let 𝒜 be a counterexample with the minimum number of states. If 𝒜 is
simple, must it be irreducible?" Here words act on the right on `ℂ^Q` (basis `δ_q`, with
`δ_q · a = δ_{δ(q,a)}`); this action preserves the augmentation hyperplane
`V = Aug_ℂ(Q) = {∑ c_q δ_q : ∑ c_q = 0}` of dimension `n − 1`, and `𝒜` is *irreducible*
(Definition 2.3) when `V` is a simple module over the synchronized algebra `R(𝒜)` spanned by the
word actions. `𝒜` is *simple* when its congruence lattice is `{Δ_Q, ∇_Q}`.

What `Goal` states: for every complete DFA `A` on `Fin n` states over a `Fin m` alphabet, if `A` is
a counterexample to the Černý conjecture (synchronizing, every reset word longer than `(n − 1)²`)
with the minimum number of states (no automaton on `k` states, `2 ≤ k < n`, over any finite
alphabet, is a counterexample) and `A` is simple, then `A` is irreducible: the only subspaces of
`V` invariant under every letter are `0` and `V`.

Modelling choices and caveats:
* Invariance under every letter is the same as being an `R(𝒜)`-submodule, since `R(𝒜)` is spanned
  by the actions of words (products of letters, including the empty word).
* The pushforward action is written in coordinates: `(f · a)(p) = ∑_{q : δ(q,a) = p} f(q)`.
* The question is conditional on the Černý conjecture being false. `Goal` is therefore vacuously
  true if the Černý conjecture holds (a proof of the Černý conjecture proves `Goal`), and `Goal`
  can be refuted only by exhibiting a Černý counterexample. A structural proof — the paper's
  intended route — would reduce the Černý conjecture to irreducible simple automata.
* One-state automata are never counterexamples (the empty word resets), so `2 ≤ n` is harmless.
Related entries: CS-D-LANG-0002 (the Černý conjecture), CS-D-LANG-0182 (are extremal automata
simple?).
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Boundless.Problems.Curated.CernyMinimalCounterexampleIrreducible

open scoped BigOperators

/-- A complete deterministic finite automaton on `n` states over an `m`-letter alphabet. -/
structure DFA (n m : ℕ) where
  delta : Fin n → Fin m → Fin n

/-- Right action of a word on a state: read the letters left to right. -/
def DFA.act {n m : ℕ} (A : DFA n m) (w : List (Fin m)) (q : Fin n) : Fin n :=
  w.foldl A.delta q

/-- A reset word maps every state to one common state. -/
def DFA.IsResetWord {n m : ℕ} (A : DFA n m) (w : List (Fin m)) : Prop :=
  ∃ q₀ : Fin n, ∀ q : Fin n, A.act w q = q₀

/-- `A` is synchronizing if it has a reset word. -/
def DFA.IsSynchronizing {n m : ℕ} (A : DFA n m) : Prop :=
  ∃ w : List (Fin m), A.IsResetWord w

/-- `A` is a counterexample to the Černý conjecture: it is synchronizing and every reset word has
length greater than `(n − 1)²`. -/
def DFA.IsCernyCounterexample {n m : ℕ} (A : DFA n m) : Prop :=
  A.IsSynchronizing ∧ ∀ w : List (Fin m), A.IsResetWord w → (n - 1) ^ 2 < w.length

/-- `A` is a counterexample with the minimum number of states: no automaton on `k` states,
`2 ≤ k < n`, over any finite alphabet, is a counterexample. -/
def DFA.IsMinStateCernyCounterexample {n m : ℕ} (A : DFA n m) : Prop :=
  2 ≤ n ∧ A.IsCernyCounterexample ∧
    ∀ (k l : ℕ), 2 ≤ k → k < n → ∀ B : DFA k l, ¬ B.IsCernyCounterexample

/-- A congruence: an equivalence relation on states preserved by every letter. -/
def DFA.IsCongruence {n m : ℕ} (A : DFA n m) (r : Fin n → Fin n → Prop) : Prop :=
  Equivalence r ∧ ∀ p q : Fin n, ∀ a : Fin m, r p q → r (A.delta p a) (A.delta q a)

/-- `A` is simple: its only congruences are equality and the universal relation. -/
def DFA.IsSimple {n m : ℕ} (A : DFA n m) : Prop :=
  ∀ r : Fin n → Fin n → Prop, A.IsCongruence r →
    (∀ p q : Fin n, r p q ↔ p = q) ∨ (∀ p q : Fin n, r p q)

/-- The augmentation subspace `Aug_ℂ(Fin n) = {f : Fin n → ℂ | ∑_q f q = 0}`. -/
def augSubspace (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {f | ∑ q : Fin n, f q = 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [← Finset.mul_sum, hf, mul_zero]

/-- Linear pushforward action of a letter on `ℂ^n`: `(f · a)(p) = ∑_{q : δ(q,a) = p} f q`,
the linear extension of `δ_q · a = δ_{δ(q,a)}`. -/
def letterAction {n m : ℕ} (A : DFA n m) (a : Fin m) (f : Fin n → ℂ) : Fin n → ℂ :=
  fun p => ∑ q ∈ Finset.univ.filter (fun q => A.delta q a = p), f q

/-- `A` is irreducible: the augmentation space has no letter-invariant subspace other than `0`
and itself (equivalently, it is a simple module over the synchronized algebra `R(A)`). -/
def DFA.IsIrreducible {n m : ℕ} (A : DFA n m) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ), W ≤ augSubspace n →
    (∀ a : Fin m, ∀ f ∈ W, letterAction A a f ∈ W) →
    W = ⊥ ∨ W = augSubspace n

/-- **Rodaro–Venturi Open Problem 8.1 (arXiv:2612.02285).** Every simple minimum-state
counterexample to the Černý conjecture is irreducible over `ℂ`. -/
def Goal : Prop :=
  ∀ (n m : ℕ) (A : DFA n m), A.IsMinStateCernyCounterexample → A.IsSimple → A.IsIrreducible

end Boundless.Problems.Curated.CernyMinimalCounterexampleIrreducible
