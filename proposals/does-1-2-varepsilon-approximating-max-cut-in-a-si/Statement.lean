/-
Boundless Curated DriveCurated B161db-DB774 — Single-pass adversarial-order streaming space
lower bound for (1/2 + eps)-approximating Max-Cut.

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs", arXiv:2510.10714 (2025), Conjecture 2.

Verbatim (Conjecture 2): "For every eps > 0, every single-pass adversarial-ordering streaming
algorithm which (1/2 + eps)-approximates Max-Cut uses Omega(n log n) space."

`Goal` states exactly this space lower bound: for every eps > 0 there are a positive constant c
and a threshold N0 such that every single-pass streaming algorithm that (1/2 + eps)-approximates
Max-Cut on every n-vertex simple graph (for all n >= N0) uses at least c * n * log n bits of
space. This is the companion conjecture to Conjecture 1 (CS-E-STRM-0013, random-order, Omega(n)):
Conjecture 2 is the adversarial-order regime and adds the logarithmic factor to the known
Omega(n) bound (Thm 4.1 / Kapralov-Krachun 2019).

Modelling choices and caveats:
* A graph stream is the edge list of a SIMPLE graph: `edges` is loopless, oriented (`e.1 < e.2`)
  and duplicate-free, so each undirected edge is listed at most once and the stream length is at
  most n(n-1)/2. This matches the companion Conjecture-5 entry (MaxCutMultiPassStreaming) for the
  same paper: without it, repeated edges make the true max cut unbounded at fixed space, no
  fixed-space algorithm could satisfy the hypothesis, and the lower bound would be vacuously true.
  On simple graphs the max cut is bounded by the number of edges, so a trivial algorithm that
  stores the whole adjacency matrix (O(n^2) >= Omega(n log n) bits) approximates it: the
  hypothesis is satisfiable and the conjecture is a genuine lower bound.
* ADVERSARIAL ORDER is captured by requiring correctness for every `GraphStream`, i.e. every edge
  ordering of every simple graph (not just a random order, which is the weaker Conjecture 1).
* The algorithm is an INFORMATION-THEORETIC single-pass machine: memory `Fin (2^spaceBits)`,
  `randCount >= 1` seeds, with ARBITRARY (non-uniform, not necessarily computable) initial state,
  transition `update` and `estimate`. This is a stronger adversary than a uniform-algorithm
  model, so the space lower bound proved here is stronger than necessary and remains faithful.
* `A alpha`-approximates `G`: with probability at least 2/3 over the seeds the estimate lies in
  `[alpha * OPT, OPT]`, where `OPT` is the max cut (`optCut` is realised by some bipartition and
  bounds every bipartition). Probabilities are written without division (`3 * count >= 2 * seeds`).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.MaxCutSinglePassSpaceLowerBound

/-- A graph stream on `Fin n`: the edge list of a simple graph. `loopless`, `oriented`
(`e.1 < e.2`) and `nodup` make it loopless with each undirected edge listed at most once, so the
stream length is at most n(n-1)/2. -/
structure GraphStream (n : Nat) where
  edges : List (Fin n × Fin n)
  nonempty : 1 ≤ edges.length
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  oriented : ∀ e ∈ edges, e.1.val < e.2.val
  nodup : edges.Nodup

/-- Number of edges crossing a bipartition `side : Fin n → Bool`. -/
def cutSize {n : Nat} (G : GraphStream n) (side : Fin n → Bool) : Nat :=
  (G.edges.filter (fun e => side e.1 != side e.2)).length

/-- A single-pass randomized streaming algorithm using `2^spaceBits` memory states and
`randCount >= 1` random seeds. The initial state, one-step transition and final estimate are
arbitrary (non-uniform) functions. -/
structure SinglePassMaxCutStreamer (n : Nat) where
  spaceBits : Nat
  randCount : Nat
  hRand : 1 ≤ randCount
  initState : Fin randCount → Fin (2 ^ spaceBits)
  update : Fin randCount → Fin (2 ^ spaceBits) → (Fin n × Fin n) → Fin (2 ^ spaceBits)
  estimate : Fin randCount → Fin (2 ^ spaceBits) → Real

/-- Execute the single pass of `A` over the edge stream of `G` under seed `r`. -/
def SinglePassMaxCutStreamer.run {n : Nat} (A : SinglePassMaxCutStreamer n)
    (r : Fin A.randCount) (G : GraphStream n) : Fin (2 ^ A.spaceBits) :=
  G.edges.foldl (A.update r) (A.initState r)

/-- `A` achieves an `alpha`-approximation to Max-Cut on `G` with probability at least 2/3:
the estimate lies in `[alpha * OPT, OPT]` for at least 2/3 of the seeds, where `optCut` is the
max cut (realised by some bipartition and an upper bound on every bipartition). -/
def SinglePassMaxCutStreamer.approximatesOn {n : Nat} (A : SinglePassMaxCutStreamer n)
    (alpha : Real) (G : GraphStream n) : Prop :=
  ∀ optCut : Nat,
    (∃ side : Fin n → Bool, cutSize G side = optCut) →
    (∀ side : Fin n → Bool, cutSize G side ≤ optCut) →
    open Classical in
    3 * (Finset.univ.filter (fun r : Fin A.randCount =>
      let est := A.estimate r (A.run r G)
      alpha * (optCut : Real) ≤ est ∧ est ≤ (optCut : Real))).card ≥ 2 * A.randCount

/--
**DB774 (Singer 2025, arXiv:2510.10714, Conjecture 2)**: for every `eps > 0`, every single-pass
adversarial-ordering streaming algorithm that `(1/2 + eps)`-approximates Max-Cut on `n`-vertex
simple graphs uses `Omega(n log n)` bits of space.
-/
def Goal : Prop :=
  ∀ eps : Real, 0 < eps →
    ∃ (c : Real) (N0 : Nat), 0 < c ∧
      ∀ n : Nat, N0 ≤ n →
        ∀ A : SinglePassMaxCutStreamer n,
          (∀ G : GraphStream n, A.approximatesOn (1 / 2 + eps) G) →
          (A.spaceBits : Real) ≥ c * (n : Real) * Real.log (n : Real)

end Boundless.Problems.Curated.MaxCutSinglePassSpaceLowerBound
