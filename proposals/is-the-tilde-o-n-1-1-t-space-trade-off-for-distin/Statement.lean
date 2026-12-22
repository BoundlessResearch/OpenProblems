/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B132db-DB690): is the
`Õ(n^{1+1/t})` space trade-off for distinguishing `q`-colorable from non-`q^t`-colorable graphs in
single-pass random-order streams optimal?

Question: Assadi, Sundaresan and Yazdanyar, "Coloring Graphs with Few Colors in the Streaming Model"
(SODA 2026, doi:10.1137/1.9781611978971.217; arXiv:2510.18177), give (Section 1.2) a single-pass
random-order algorithm using `Õ(n^{1+1/t})` space that distinguishes `χ(G) ≤ q` from `χ(G) > q^t`
(for `q, t ≥ 2`). Their Open Problem 3 asks whether this trade-off is optimal.

What `Goal` states: for every fixed `q ≥ 3`, `t ≥ 2` (quantified outside `n`) and `ε > 0`, no
family of single-pass randomized streaming algorithms that distinguishes `q`-colorable from
non-`q^t`-colorable graphs on random-order streams (for all `n ≥ q^t + 1`) uses `O(n^{1+1/t-ε})`
bits of space.

Formalisation / modelling choices:
* Space is `spaceBits`; the transition function is arbitrary (unbounded update time, non-uniform),
  so a lower bound here is STRONGER than one against time-bounded algorithms, matching the paper's
  "space only" model.
* Random order = uniform average over edge permutations and coin strings; success probability `≥ 2/3`
  on yes-instances and `≤ 1/3` on no-instances, written via integer cross-multiplication (no division).
* Modelling caveat: `StreamAlg` supplies the random coin string `r` to `init` (which can store up to
  `spaceBits` bits in the initial state) rather than as a read-only tape to `step`/`output`; by
  Newman's theorem for non-uniform algorithms, stream-time randomness adds at most `O(log n)` bits
  (absorbed by `n^{-ε}`) up to an `o(1)` error slack.
* `q = 2` caveat: 2-colorability (bipartiteness) is decidable in `O(n log n)` bits even in
  adversarial insertion streams via a spanning forest, so the `Ω(n^{1+1/t-ε})` lower bound fails at
  `q = 2`; `Goal` therefore quantifies over fixed `q ≥ 3, t ≥ 2` simultaneously.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Permutation

namespace Boundless.Problems.Curated.RandomOrderColoringSpaceOptimal

/-- A simple undirected graph on `Fin n`. -/
structure SimpleGraphOn (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Canonical edge list `{u, v}` as ordered pairs with `u.val < v.val`. -/
def edgesOf {n : Nat} (G : SimpleGraphOn n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v)).map (fun v => (u, v)))

/-- Proper `k`-colorability. -/
def IsColorable {n : Nat} (G : SimpleGraphOn n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- A single-pass randomized streaming algorithm with `spaceBits` memory and `randBits` randomness. -/
structure StreamAlg (n : Nat) where
  spaceBits : Nat
  randBits : Nat
  init : Fin (2 ^ randBits) → Fin (2 ^ spaceBits)
  step : Fin (2 ^ spaceBits) → (Fin n × Fin n) → Fin (2 ^ spaceBits)
  output : Fin (2 ^ spaceBits) → Bool

/-- Run the algorithm on coin string `r` and edge stream `es`. -/
def runStream {n : Nat} (A : StreamAlg n) (r : Fin (2 ^ A.randBits))
    (es : List (Fin n × Fin n)) : Bool :=
  A.output (es.foldl A.step (A.init r))

/-- Number of `(edge permutation, coin string)` pairs on which `A` accepts `G`. -/
def acceptCountRandomOrder {n : Nat} (A : StreamAlg n) (G : SimpleGraphOn n) : Nat :=
  let perms := (edgesOf G).permutations
  perms.foldl (fun acc perm =>
    acc + ((List.finRange (2 ^ A.randBits)).filter (fun r => runStream A r perm == true)).length) 0

/-- Total number of `(edge permutation, coin string)` pairs. -/
def totalTrialsRandomOrder {n : Nat} (A : StreamAlg n) (G : SimpleGraphOn n) : Nat :=
  (edgesOf G).permutations.length * (2 ^ A.randBits)

/-- `A` distinguishes `q`-colorable from non-`Q`-colorable graphs with success `≥ 2/3` (no division). -/
def DistinguishesRandomOrder {n : Nat} (A : StreamAlg n) (q Q : Nat) : Prop :=
  ∀ G : SimpleGraphOn n,
    (IsColorable G q → 3 * acceptCountRandomOrder A G ≥ 2 * totalTrialsRandomOrder A G) ∧
    (¬ IsColorable G Q → 3 * acceptCountRandomOrder A G ≤ totalTrialsRandomOrder A G)

/-- **Assadi–Sundaresan–Yazdanyar (SODA 2026, Open Problem 3)**: the `n^{1+1/t}` random-order space
    trade-off is optimal — no `O(n^{1+1/t-ε})`-space family distinguishes `q`- from `q^t`-colorable. -/
def Goal : Prop :=
  ∀ (q t : Nat), q ≥ 3 → t ≥ 2 →
  ∀ (ε : ℝ), 0 < ε →
  ¬ ∃ (A : (n : Nat) → StreamAlg n) (C : ℝ),
      0 < C ∧
      (∀ n : Nat, n ≥ q ^ t + 1 → DistinguishesRandomOrder (A n) q (q ^ t)) ∧
      (∀ n : Nat, n ≥ q ^ t + 1 → ((A n).spaceBits : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (t : ℝ) - ε))

end Boundless.Problems.Curated.RandomOrderColoringSpaceOptimal
