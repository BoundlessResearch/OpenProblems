/-
Boundless Curated DriveCurated B157db-DB763 — Multi-pass streaming pass/space tradeoff for
(1 - eps)-approximating Max-Cut.

Source: Noah G. Singer, "Nine lower bound conjectures on streaming approximation algorithms for
CSPs", arXiv:2510.10714 (2025), Section 5, Conjecture 5.

Verbatim (Conjecture 5): "For every C > 0, there exists some eps > 0 such that every streaming
algorithm which (1 - eps)-approximates Max-Cut uses Omega(n^C) passes or Omega(n) space."

`Goal` states exactly this pass/space tradeoff: for every positive integer C there is an
approximation slack eps in (0,1) and a positive constant alpha such that, whenever a family of
p(n)-pass, s(n)-bit randomized streaming algorithms (1 - eps)-approximates Max-Cut on every
sufficiently large n-vertex graph, eventually p(n) >= alpha * n^C or s(n) >= alpha * n.

Modelling choices (and the fix to the originally supplied statement):
* A graph stream is the edge list of a SIMPLE graph: edges are a loopless, oriented
  (`e.1 < e.2`) and duplicate-free list, so no edge is repeated and the stream length is at most
  n(n-1)/2. The originally supplied `GraphStream` allowed repeated edges and unbounded stream
  length at fixed space s(n); on the stream `(0,1)^m` the true max cut is m while any s(n)-bit
  algorithm takes at most r*2^s distinct values, so "for all n, exists alg" was always false and
  the conjecture was vacuously true. Restricting to simple graphs bounds the max cut by the number
  of edges, so a trivial algorithm that stores the whole graph (using O(n^2) >= Omega(n) bits)
  approximates it, the hypothesis is satisfiable, and the conjecture is a genuine lower bound.
* A p-pass, s-bit, r-seed algorithm is a finite-state machine over `Fin (2^s)` that folds the edge
  list p times; `estimate` reports a real number. Approximation: the estimate `est` lies in
  `[(1 - eps) * OPT, OPT]` (encoded as `MaxCutAtLeast G est` and `MaxCutAtMost G (est/(1-eps))`)
  with probability at least 2/3 over the seeds.
* `C` ranges over positive naturals and `n^C` is ordinary power; this is equivalent to the
  real-exponent reading of `Omega(n^C)` (every real C is below an integer and n^C is monotone in C
  for n >= 1) and avoids real exponentiation. A single uniform slack `alpha` for the Omega-bounds
  is standard (equivalent by diagonalisation to per-instance constants).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.MaxCutMultiPassStreaming

/-- A graph stream on `Fin n`: the edge list of a simple graph.
    `loopless`, `oriented` (`e.1 < e.2`) and `nodup` make it loopless, with each undirected edge
    listed at most once, so the stream length is at most `n(n-1)/2`. -/
structure GraphStream (n : Nat) where
  edges : List (Fin n × Fin n)
  nonempty : edges.length ≥ 1
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  oriented : ∀ e ∈ edges, e.1.val < e.2.val
  nodup : edges.Nodup

/-- Cut value of a bipartition `cut : Fin n -> Bool`: the number of edges crossing the cut. -/
def cutVal {n : Nat} (G : GraphStream n) (cut : Fin n → Bool) : Nat :=
  (G.edges.filter (fun e => cut e.1 ≠ cut e.2)).length

/-- The maximum cut of `G` is at least `v` (avoids `sSup`). -/
def MaxCutAtLeast {n : Nat} (G : GraphStream n) (v : Real) : Prop :=
  ∃ cut : Fin n → Bool, (cutVal G cut : Real) ≥ v

/-- Every cut of `G` has value at most `v`. -/
def MaxCutAtMost {n : Nat} (G : GraphStream n) (v : Real) : Prop :=
  ∀ cut : Fin n → Bool, (cutVal G cut : Real) ≤ v

/-- A `p`-pass randomized streaming algorithm with `s` bits of state and `r` random seeds,
    estimating Max-Cut on `n`-vertex edge streams. -/
structure MultiPassMaxCutAlg (n p s r : Nat) where
  init : Fin r → Fin (2 ^ s)
  step : Fin r → Fin p → Fin (2 ^ s) → (Fin n × Fin n) → Fin (2 ^ s)
  estimate : Fin r → Fin (2 ^ s) → Real

/-- Execute `p` passes over `G.edges` under seed `seed` and report the estimate. -/
def runMultiPass {n p s r : Nat} (alg : MultiPassMaxCutAlg n p s r) (seed : Fin r)
    (G : GraphStream n) : Real :=
  let finalSt := (List.finRange p).foldl
    (fun st passIdx => G.edges.foldl (alg.step seed passIdx) st)
    (alg.init seed)
  alg.estimate seed finalSt

/-- The algorithm `(1 - eps)`-approximates Max-Cut on every simple `n`-vertex graph with
    probability at least `2/3` over the seeds: the estimate lies in `[(1-eps)*OPT, OPT]`. -/
noncomputable def ApproximatesMaxCut {n p s r : Nat}
    (alg : MultiPassMaxCutAlg n p s r) (eps : Real) : Prop :=
  r ≥ 1 ∧
  ∀ G : GraphStream n,
    open Classical in
    let good := (Finset.univ.filter (fun seed : Fin r =>
      let est := runMultiPass alg seed G
      MaxCutAtLeast G est ∧ MaxCutAtMost G (est / (1 - eps)))).card
    3 * good ≥ 2 * r

/--
**DB763 (Singer 2025, arXiv:2510.10714, Conjecture 5):**
For every `C > 0` there is `eps > 0` such that every randomized multi-pass streaming algorithm
`(1 - eps)`-approximating Max-Cut on simple `n`-vertex graphs uses `Omega(n^C)` passes or
`Omega(n)` bits of space.
-/
def Goal : Prop :=
  ∀ C : Nat, 0 < C →
    ∃ (eps : Real), 0 < eps ∧ eps < 1 ∧
      ∃ (alpha : Real), alpha > 0 ∧
        ∀ (p s : Nat → Nat),
          (∀ n : Nat, n ≥ 4 →
            ∃ (r : Nat) (alg : MultiPassMaxCutAlg n (p n) (s n) r),
              ApproximatesMaxCut alg eps) →
          ∃ N : Nat, ∀ n ≥ N,
            (p n : Real) ≥ alpha * ((n : Real) ^ C) ∨ (s n : Real) ≥ alpha * (n : Real)

end Boundless.Problems.Curated.MaxCutMultiPassStreaming
