/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148db-DB737): is there a
one-pass streaming algorithm with approximation factor exactly 3 for monotone submodular
matching?

Source: MohammadTaghi Hajiaghayi, Morteza Monemizadeh and Xinchen Yang, "The complexity of
submodular matching in one-pass streams", arXiv:2611.35129v1 (November 2026). Theorem 1.2: no
randomized one-pass algorithm using `O(n log^a n)` words of `O(log n)` bits achieves
`E[f(M)] ≥ OPT/R` on every simple bipartite graph, for any fixed `R < 3`. Theorem 1.1: a
randomized one-pass `4.525`-approximation with `O((ν+1) log² n)` words. §1.1: "Whether an
algorithm can achieve a factor of exactly 3 remains open." §6: "The lower bound permits a factor
of exactly 3 and already applies on bipartite graphs. It remains open whether such a factor is
attainable."

What `Goal` states: there are constants `C, d` such that for every `n ≥ 2` some randomized
one-pass algorithm on `n`-vertex simple graphs, for every edge stream and every nonnegative
monotone submodular `f`, always keeps at most `C n (log₂ n + 1)^d` bits of memory, always outputs
a matching, and satisfies `3 · E[f(output)] ≥ f(M)` for every matching `M` of the streamed graph.

Model (following §1.1 of the source; this replaces a defective supplied statement in which
oracle queries could range over all arrived edges at no memory cost, which allowed an exact
offline optimum):
* Memory state = a bit string plus a list of stored edges. Space = number of bits plus
  `2(⌊log₂ n⌋ + 1)` bits per stored edge (edge names count toward space, as do query sets,
  since a query is a subset of the stored edges and the current arrival).
* When edge `e` arrives, the step function sees its state, its stored edges, `e`, and the value
  oracle restricted to subsets of (stored edges ∪ {e}) ("During the stream, queries use the
  current arrival and stored edges; afterward they use only stored edges", §3.1). It returns a
  new bit string and a new edge list; edges not among (stored ∪ {e}) are discarded, so stored
  edges have arrived. Computation and the number of queries within a step are unrestricted,
  as in the lower bound ("unrestricted computation and an arbitrary number of legal
  value-oracle queries"). Only the state between arrivals is charged.
* At the end, `extract` sees the state, the stored edges and the oracle on subsets of stored
  edges, and outputs a set of edges, kept only if stored. The source requires only that output
  edges have arrived; an arrived edge that the algorithm can name must be in its memory, and
  keeping it in the stored list costs the same `O(log n)` bits, so this is no restriction up to
  constants.
* Memory regime: semi-streaming `O(n polylog n)` bits, the regime of the lower bound (Theorem
  1.2), which is what "the lower bound permits a factor of exactly 3" refers to. (The upper
  bound's `O((ν+1) log² n)` words is stricter; §6 does not fix a regime.)
* Randomness: the algorithm is a uniform mixture of `numSeeds ≥ 1` deterministic algorithms
  (the oblivious adversary fixes graph, `f` and order first; by Yao's principle the lower bound
  covers such mixtures). The algorithm may depend on `n`; it does not know `f`, the graph or ν.
* Graphs are simple: a stream lists distinct non-loop edges of `K_n` in adversarial order;
  `f : Finset (edges) → ℝ` is nonnegative, monotone and submodular (`f(∅) = 0` not required).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.SubmodularMatchingOnePassFactorThree

open Finset

/-- An edge of `K_n` (an unordered pair; loops are excluded where it matters). -/
abbrev Edge (n : Nat) := Sym2 (Fin n)

/-- A matching: non-loop edges, pairwise vertex-disjoint. -/
def IsMatching {n : Nat} (M : Finset (Edge n)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : Fin n, v ∈ e → v ∉ e'

/-- Nonnegative monotone submodular set function on edge sets. -/
def MonotoneSubmodular {n : Nat} (f : Finset (Edge n) → ℝ) : Prop :=
  (∀ A, 0 ≤ f A) ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧ ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- The value oracle restricted to subsets of `avail`. -/
def restrict {n : Nat} (f : Finset (Edge n) → ℝ) (avail : List (Edge n)) :
    Finset (Edge n) → ℝ :=
  fun A => f (A.filter (fun e => e ∈ avail))

/-- A randomized one-pass algorithm for `n`-vertex streams. -/
structure Alg (n : Nat) where
  numSeeds : Nat
  /-- Initial bit string. -/
  init : Fin numSeeds → List Bool
  /-- `step r bits stored e oracle`: new bits and new stored edges. -/
  step : Fin numSeeds → List Bool → List (Edge n) → Edge n → (Finset (Edge n) → ℝ) →
    List Bool × List (Edge n)
  /-- `extract r bits stored oracle`: the output edges. -/
  extract : Fin numSeeds → List Bool → List (Edge n) → (Finset (Edge n) → ℝ) → Finset (Edge n)

/-- Memory state between arrivals. -/
structure State (n : Nat) where
  bits : List Bool
  stored : List (Edge n)

/-- Space in bits: the bit string plus `2(⌊log₂ n⌋ + 1)` bits per stored edge. -/
def space {n : Nat} (s : State n) : Nat := s.bits.length + 2 * (Nat.log2 n + 1) * s.stored.length

/-- Process one arriving edge: only stored edges and `e` may be queried or kept. -/
def next {n : Nat} (A : Alg n) (r : Fin A.numSeeds) (f : Finset (Edge n) → ℝ) (s : State n)
    (e : Edge n) : State n :=
  let out := A.step r s.bits s.stored e (restrict f (e :: s.stored))
  ⟨out.1, out.2.filter (fun e' => e' ∈ e :: s.stored)⟩

/-- State after the whole stream. -/
def final {n : Nat} (A : Alg n) (r : Fin A.numSeeds) (f : Finset (Edge n) → ℝ) :
    State n → List (Edge n) → State n
  | s, [] => s
  | s, e :: rest => final A r f (next A r f s e) rest

/-- Every state along the run uses at most `B` bits. -/
def SpaceWithin {n : Nat} (A : Alg n) (r : Fin A.numSeeds) (f : Finset (Edge n) → ℝ) (B : Nat) :
    State n → List (Edge n) → Prop
  | s, [] => space s ≤ B
  | s, e :: rest => space s ≤ B ∧ SpaceWithin A r f B (next A r f s e) rest

/-- Output of seed `r`: extracted edges that are stored. -/
def output {n : Nat} (A : Alg n) (r : Fin A.numSeeds) (f : Finset (Edge n) → ℝ)
    (stream : List (Edge n)) : Finset (Edge n) :=
  let s := final A r f ⟨A.init r, []⟩ stream
  (A.extract r s.bits s.stored (restrict f s.stored)).filter (fun e => e ∈ s.stored)

/-- A one-pass semi-streaming algorithm with expected approximation factor exactly 3. -/
def Goal : Prop :=
  ∃ C d : Nat, ∀ n : Nat, 2 ≤ n → ∃ A : Alg n, 0 < A.numSeeds ∧
    ∀ (stream : List (Edge n)) (f : Finset (Edge n) → ℝ),
      stream.Nodup → (∀ e ∈ stream, ¬ e.IsDiag) → MonotoneSubmodular f →
      (∀ r, SpaceWithin A r f (C * n * (Nat.log2 n + 1) ^ d) ⟨A.init r, []⟩ stream ∧
        IsMatching (output A r f stream)) ∧
      ∀ M : Finset (Edge n), IsMatching M → (∀ e ∈ M, e ∈ stream) →
        (A.numSeeds : ℝ) * f M ≤ 3 * ∑ r : Fin A.numSeeds, f (output A r f stream)

end Boundless.Problems.Curated.SubmodularMatchingOnePassFactorThree
