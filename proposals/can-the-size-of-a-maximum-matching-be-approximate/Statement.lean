/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B149db-DB739): can the size
of a maximum matching be approximated within a constant factor in one pass over a turnstile
(insert/delete) graph stream using `o(n²)` space?

Source: Sublinear.info Problem 64 (Andrew McGregor, Bertinoro 2014), "Matchings in the Turnstile
Model": "Is it possible to approximate the size of the maximum cardinality matching up to
constant factor given a single pass and o(n^2) space?" The page's update records that outputting
an `α`-approximate matching needs `Θ̃(n²/α³)` space (Assadi–Khanna–Li–Yaroslavtsev 2016,
Chitnis et al. 2016), while estimating its size lies between `Ω(n/α²)` and `Õ(n²/α⁴)`
(Assadi–Khanna–Li, SODA 2017), so the `o(n²)` question for constant `α` is open.

What `Goal` states: there are a constant `α ≥ 1`, a space function `S` with `S(n) = o(n²)`, and a
randomized one-pass algorithm whose memory on `n`-vertex streams is one of `2^{S n}` states such
that, for every `n ≥ 2` and every strict turnstile stream, the output `est` satisfies
`μ/α ≤ est ≤ α μ` (`μ` = maximum matching size of the final graph) with probability `≥ 2/3`.

Modelling choices and caveats:
* Strict turnstile streams: each update inserts or deletes an edge `{u, v}` with `u ≠ v`, and at
  every prefix every edge has net multiplicity 0 or 1. The final graph has the edges of
  multiplicity 1.
* Space `S n` counts state bits only. The random tape (`2^{r n}` equally likely values, `r`
  arbitrary) is free and not counted in the space: the standard public-coin model. A positive
  answer in this model is therefore slightly weaker than one that also charges for randomness.
* The algorithm is non-uniform: `init`, `step` and `estimate` are arbitrary functions for each
  `n`, with no computability requirement, as in streaming space lower bounds.
* The stream length is unbounded. This is harmless here, because the known sketches of
  `{0,1}`-vectors have size independent of the stream length, and the space bound is required for
  every stream.
* The success probability `2/3` is the usual constant; amplification by medians changes space by
  a constant factor.
Checks: not trivially true (storing the graph exactly costs `Θ(n²)` bits; `S = o(n²)` is
required for all large `n`); not a known theorem (best upper bound `Õ(n²/α⁴)`, i.e. `Θ̃(n²)` for
constant `α`); degenerate cases (empty graph, `μ = 0`) force the estimate `0`, which is allowed.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace Boundless.Problems.Curated.TurnstileMatchingSizeSubquadratic

/-- An edge insertion (`isInsert = true`) or deletion on `n` vertices. -/
structure EdgeUpdate (n : Nat) where
  u : Fin n
  v : Fin n
  isInsert : Bool

/-- The update concerns the unordered pair `{a, b}`. -/
def sameEdge {n : Nat} (a b u v : Fin n) : Bool :=
  (a == u && b == v) || (a == v && b == u)

/-- Net multiplicity of `{u, v}` after the updates `σ`. -/
def netCount {n : Nat} (u v : Fin n) (σ : List (EdgeUpdate n)) : Int :=
  σ.foldl (fun acc e => if sameEdge e.u e.v u v then (if e.isInsert then acc + 1 else acc - 1)
    else acc) 0

/-- Strict turnstile stream: non-loop updates, and every prefix has multiplicities in `{0, 1}`. -/
def IsStrictTurnstile {n : Nat} (σ : List (EdgeUpdate n)) : Prop :=
  (∀ e ∈ σ, e.u ≠ e.v) ∧
  ∀ (k : Nat) (u v : Fin n), k ≤ σ.length → u ≠ v →
    netCount u v (σ.take k) = 0 ∨ netCount u v (σ.take k) = 1

/-- `{u, v}` is an edge of the final graph. -/
def Adj {n : Nat} (σ : List (EdgeUpdate n)) (u v : Fin n) : Prop := u ≠ v ∧ netCount u v σ = 1

/-- A matching of the final graph, as a set of pairs `(u, v)` with `u < v`. -/
def IsMatching {n : Nat} (σ : List (EdgeUpdate n)) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, e.1 < e.2 ∧ Adj σ e.1 e.2) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- `μ` is the maximum matching size of the final graph. -/
def IsMaxMatchingSize {n : Nat} (σ : List (EdgeUpdate n)) (μ : Nat) : Prop :=
  (∃ M, IsMatching σ M ∧ M.card = μ) ∧ ∀ M, IsMatching σ M → M.card ≤ μ

/-- A non-uniform randomized one-pass algorithm with `S n` state bits and `r n` free coins. -/
structure StreamAlg (S r : Nat → Nat) where
  init : ∀ n, Fin (2 ^ r n) → Fin (2 ^ S n)
  step : ∀ n, Fin (2 ^ r n) → Fin (2 ^ S n) → EdgeUpdate n → Fin (2 ^ S n)
  estimate : ∀ n, Fin (2 ^ r n) → Fin (2 ^ S n) → Nat

/-- Output on stream `σ` with coins `coin`. -/
def StreamAlg.run {S r : Nat → Nat} (A : StreamAlg S r) (n : Nat) (coin : Fin (2 ^ r n))
    (σ : List (EdgeUpdate n)) : Nat :=
  A.estimate n coin (σ.foldl (A.step n coin) (A.init n coin))

/-- One-pass constant-factor estimation of maximum matching size in `o(n²)` space. -/
def Goal : Prop :=
  ∃ (α : Nat) (S r : Nat → Nat) (A : StreamAlg S r), 1 ≤ α ∧
    (∀ c : Nat, 0 < c → ∃ N₀ : Nat, ∀ n ≥ N₀, c * S n ≤ n * n) ∧
    ∀ (n : Nat) (σ : List (EdgeUpdate n)) (μ : Nat), 2 ≤ n → IsStrictTurnstile σ →
      IsMaxMatchingSize σ μ →
      2 * 2 ^ r n ≤ 3 * (Finset.univ.filter fun coin : Fin (2 ^ r n) =>
        μ ≤ α * A.run n coin σ ∧ A.run n coin σ ≤ α * μ).card

end Boundless.Problems.Curated.TurnstileMatchingSizeSubquadratic
