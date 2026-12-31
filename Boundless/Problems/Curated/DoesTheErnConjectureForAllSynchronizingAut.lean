/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B181ccf-TC983): is Černý's
conjecture on reset words equivalent to its restriction to planar automata?

Question (Montoya and Nolasco, "On the synchronization of planar automata", LATA 2018,
arXiv:1612.04462): "We conjecture that Černy's conjecture holds true, if and only if, it holds true
for planar automata."

What `Goal` states: `CernyHolds all ↔ CernyHolds planar`, where `CernyHolds C` says that every
synchronizing complete DFA in the class `C` with `n` states has a reset word of length at most
`(n - 1)^2`. The forward direction is trivial; the backward direction (the Černý bound for planar
automata implies it for all automata) is the open content.

Modelling choices: a DFA has `n ≥ 1` states, `k ≥ 1` letters and a total transition function. Its
underlying simple undirected graph joins distinct states `u, v` when some letter sends one to the
other. A DFA is planar when this graph has a combinatorial planar embedding: a rotation system
(a permutation `rot` of the darts, i.e. ordered pairs `(u, v)` with `u ~ v`, that fixes the tail
and is cyclic on the darts at each vertex), with faces the orbits of `rot ∘ twin`, satisfying the
Euler relation `V - E + F = 2`. The relation `V - E + F = 2` characterises genus 0 only for
connected graphs; this is harmless here because the underlying graph of a synchronizing DFA is
connected (every state reaches the synchronised state). The one-state DFA has no embedding in this
encoding (`V - E + F = 1`), which is immaterial since it trivially satisfies the bound.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.CernyPlanarAutomataEquivalence

/-- A complete deterministic finite automaton with `n ≥ 1` states and `k ≥ 1` letters. -/
structure DFA where
  n : ℕ
  k : ℕ
  nPos : 1 ≤ n
  kPos : 1 ≤ k
  delta : Fin n → Fin k → Fin n

/-- The state reached from `q` after reading the word `w`. -/
def applyWord (A : DFA) : Fin A.n → List (Fin A.k) → Fin A.n
  | q, [] => q
  | q, a :: rest => applyWord A (A.delta q a) rest

/-- `w` sends every state to one common state. -/
def IsSynchronizingWord (A : DFA) (w : List (Fin A.k)) : Prop :=
  ∃ target : Fin A.n, ∀ q : Fin A.n, applyWord A q w = target

/-- `A` has a synchronizing (reset) word. -/
def IsSynchronizing (A : DFA) : Prop :=
  ∃ w : List (Fin A.k), IsSynchronizingWord A w

/-- Adjacency of the underlying simple undirected graph: distinct states joined by a transition in
either direction. -/
def adj (A : DFA) (u v : Fin A.n) : Bool :=
  (u != v) && (List.finRange A.k).any fun a => A.delta u a == v || A.delta v a == u

/-- Number of undirected edges. -/
def numEdges (A : DFA) : ℕ :=
  ((List.finRange A.n).flatMap fun u =>
    (List.finRange A.n).filter fun v => u.val < v.val && adj A u v).length

/-- Darts (oriented edges) of the underlying graph. -/
abbrev Dart (A : DFA) := { p : Fin A.n × Fin A.n // adj A p.1 p.2 = true }

/-- The adjacency relation is symmetric, so reversing a dart gives a dart. -/
theorem adj_symm (A : DFA) (u v : Fin A.n) : adj A u v = adj A v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [adj, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h, a, ha, h2⟩
    exact ⟨fun e => h e.symm, a, ha, h2.symm⟩
  · rintro ⟨h, a, ha, h2⟩
    exact ⟨fun e => h e.symm, a, ha, h2.symm⟩

/-- The reverse dart. -/
def twin {A : DFA} (d : Dart A) : Dart A :=
  ⟨(d.val.2, d.val.1), by rw [adj_symm]; exact d.property⟩

/-- A combinatorial planar embedding of the underlying graph of `A`: a rotation system `rot`
(bijective on darts, fixing the tail, cyclic at each vertex), whose faces are the orbits of
`rot ∘ twin`, with Euler characteristic `V - E + F = 2`. -/
structure PlanarEmbedding (A : DFA) where
  rot : Dart A → Dart A
  rotInj : ∀ d e, rot d = rot e → d = e
  rotSurj : ∀ e, ∃ d, rot d = e
  rotSameTail : ∀ d : Dart A, (rot d).val.1 = d.val.1
  rotCyclic : ∀ d e : Dart A, d.val.1 = e.val.1 → ∃ m : ℕ, rot^[m] d = e
  numFaces : ℕ
  faceId : Dart A → Fin numFaces
  faceId_iff : ∀ d e : Dart A,
    faceId d = faceId e ↔ ∃ m : ℕ, (fun x => rot (twin x))^[m] d = e
  faceSurj : ∀ f : Fin numFaces, ∃ d : Dart A, faceId d = f
  euler : A.n + numFaces = numEdges A + 2

/-- `A` is planar when its underlying graph has a planar embedding. -/
def IsPlanar (A : DFA) : Prop := Nonempty (PlanarEmbedding A)

/-- Černý's bound `(n - 1)^2` holds for every synchronizing automaton in the class `C`. -/
def CernyHolds (C : DFA → Prop) : Prop :=
  ∀ A : DFA, C A → IsSynchronizing A →
    ∃ w : List (Fin A.k), IsSynchronizingWord A w ∧ w.length ≤ (A.n - 1) ^ 2

/-- The Černý conjecture holds for all automata iff it holds for planar automata. -/
def Goal : Prop :=
  CernyHolds (fun _ => True) ↔ CernyHolds IsPlanar

end Boundless.Problems.Curated.CernyPlanarAutomataEquivalence
