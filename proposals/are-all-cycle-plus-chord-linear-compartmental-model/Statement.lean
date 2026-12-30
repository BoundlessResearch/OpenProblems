/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1465): generic local
identifiability of cycle-plus-chord linear compartmental models, Conjecture 3.18.

Source: Gerberding, Obatake and Shiu, "Identifiability of Linear Compartmental Models: The Effect of
Moving Inputs, Outputs, and Leaks" (arXiv:1910.13549, October 2019; v2), Conjecture 3.18. (The upstream Lean docstring
misattributed this conjecture to "Gross, Harrington, Meshkat & Shiu"; the correct authors are
Gerberding, Obatake and Shiu.)

Linear compartmental models are the standard framework for pharmacokinetics and tracer kinetics.
Gross et al. and Gerberding-Obatake-Shiu prove generic local identifiability when all incoming or
all outgoing chords are added (Theorem 3.14) and for 1 incoming chord or 1 or 2 outgoing chords (Theorem 3.19; not 2 incoming chords); Conjecture
3.18 asserts generic local identifiability for the model obtained from the directed `n`-cycle
(`n ≥ 3`) by adding an arbitrary nonempty set of incoming chords to compartment 0, or an arbitrary
nonempty set of outgoing chords from compartment 0, with `In = Out = {0}` and no leaks. The adjacent
2024-2025 work of Ahmed et al. (arXiv:2412.05283) characterises pure directed-cycle models only, so
Conjecture 3.18 remains open.

What `Goal` states: for every `n ≥ 3` and every nonempty chord set `S` (avoiding compartment 0),
both the cycle-plus-incoming-chords model and the cycle-plus-outgoing-chords model are generically
locally identifiable.

Modelling choices and caveats:
* "Generic" is encoded (nonstandard but faithful) as: around every positive rate assignment there
  is an arbitrarily close positive assignment whose set of input-output-indistinguishable positive
  assignments is finite (`Set.Finite`).
* Input-output transfer invariants for `In = Out = {0}` are the pair of characteristic polynomials
  of the compartmental matrix `A(a)` and of its `(0,0)`-minor; compartments are 0-indexed.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace Boundless.Problems.Curated.CyclePlusChordIdentifiability

/-- A directed graph on `Fin n` without self-loops. -/
structure CompartmentalDigraph (n : ℕ) where
  adj : Fin n → Fin n → Prop
  loopless : ∀ i : Fin n, ¬ adj i i

/-- Graph obtained from the `n`-cycle by adding a nonempty set `S` of incoming chords `v → 0`. -/
def cyclePlusIncoming (n : ℕ) (hn : 3 ≤ n) (S : Finset (Fin n))
    (hS_no0 : (⟨0, by omega⟩ : Fin n) ∉ S) : CompartmentalDigraph n where
  adj i j := j.val = (i.val + 1) % n ∨ (i ∈ S ∧ j.val = 0)
  loopless i := by
    rintro (h | ⟨hiS, hi0⟩)
    · have hi := i.isLt
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self] at h; omega
      · have hlt : i.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
      exact hS_no0 (heq ▸ hiS)

/-- Graph obtained from the `n`-cycle by adding a nonempty set `S` of outgoing chords `0 → v`. -/
def cyclePlusOutgoing (n : ℕ) (hn : 3 ≤ n) (S : Finset (Fin n))
    (hS_no0 : (⟨0, by omega⟩ : Fin n) ∉ S) : CompartmentalDigraph n where
  adj i j := j.val = (i.val + 1) % n ∨ (i.val = 0 ∧ j ∈ S)
  loopless i := by
    rintro (h | ⟨hi0, hiS⟩)
    · have hi := i.isLt
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self] at h; omega
      · have hlt : i.val + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
      exact hS_no0 (heq ▸ hiS)

/-- Compartmental matrix `A(a)` for a leak-free model with rate assignment `a` supported on `G.adj`.
Off-diagonal `(j,i)` is `a i j`; diagonal `(i,i)` is `-∑_{k} a i k` over out-edges. -/
noncomputable def compartmentalMatrix {n : ℕ} (G : CompartmentalDigraph n)
    (a : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  letI := Classical.decRel G.adj
  fun j i =>
    if j = i then
      - ∑ k : Fin n, if G.adj i k then a i k else 0
    else if G.adj i j then a i j else 0

/-- Principal submatrix deleting row 0 and column 0 (the input/output compartment). -/
noncomputable def deleteComp0 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M i.succ j.succ

/-- Positive edge-rate assignment: strictly positive on edges of `G`, zero elsewhere. -/
def IsPositiveRate {n : ℕ} (G : CompartmentalDigraph n) (a : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, (G.adj i j → 0 < a i j) ∧ (¬ G.adj i j → a i j = 0)

/-- Input-output transfer invariants for `In = Out = {0}`, leak-free: the characteristic polynomial
of `A(a)` together with that of its `(0,0)`-minor. -/
def SameTransferInvariants {n : ℕ} (G : CompartmentalDigraph (n + 1))
    (a b : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  (compartmentalMatrix G a).charpoly = (compartmentalMatrix G b).charpoly ∧
  (deleteComp0 (compartmentalMatrix G a)).charpoly =
    (deleteComp0 (compartmentalMatrix G b)).charpoly

/-- Generic local identifiability: around every positive rate assignment there is an arbitrarily
close positive assignment whose indistinguishable positive fibre is finite. -/
def IsGenericallyLocallyIdentifiable {n : ℕ} (G : CompartmentalDigraph (n + 1)) : Prop :=
  ∀ a : Fin (n + 1) → Fin (n + 1) → ℝ, IsPositiveRate G a →
    ∀ eps > 0, ∃ a0 : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsPositiveRate G a0 ∧
      (∀ i j, |a0 i j - a i j| < eps) ∧
      Set.Finite {b | IsPositiveRate G b ∧ SameTransferInvariants G a0 b}

/-- Gerberding-Obatake-Shiu Conjecture 3.18. -/
def Goal : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (S : Finset (Fin (n + 1)))
    (hS_no0 : (⟨0, by omega⟩ : Fin (n + 1)) ∉ S),
    S.Nonempty →
      IsGenericallyLocallyIdentifiable (cyclePlusIncoming (n + 1) (by omega) S hS_no0) ∧
      IsGenericallyLocallyIdentifiable (cyclePlusOutgoing (n + 1) (by omega) S hS_no0)

end Boundless.Problems.Curated.CyclePlusChordIdentifiability
