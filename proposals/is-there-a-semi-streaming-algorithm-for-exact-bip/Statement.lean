/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B136db-DB701): is there a
semi-streaming algorithm for exact bipartite maximum matching with `polylog(n)` passes?

Question: Blikstad, van den Brand, Efron, Mukhopadhyay and Nanongkai (Nearly Optimal Communication
and Query Complexity of Bipartite Matching, arXiv:2208.02526, FOCS 2022, Sec. 1.2, open problem 2)
write: "It will be even more exciting if this can be extended to a polylog(n)-passes streaming
algorithm (breaking [LSZ20, AJJ+22] and matching [GO16])." The best known randomized exact semi-streaming
algorithms now use `n^{2/3 + o(1)}` passes (Hoppenworth et al., arXiv:2611.05061, improving
`n^{3/4 + o(1)}` from [AJJ+22]; see also Liu-Liu-Yang, arXiv:2612.16823 for max-weight); Guruswami
and Onak [GO16] give an `Ω(log n / log log n)`-pass lower bound.

What `Goal` states: there is a randomised multi-pass streaming algorithm with `O(n polylog n)` bits
of memory and `O(polylog n)` passes that, for every `n ≥ 1`, every bipartite graph with `n + n`
vertices and every ordering of its edges, outputs a maximum matching with probability at least
`2/3` over its random seed.

Formalisation choices:
* Caveat (source phrasing): the source states the question as an aspiration ("it will be even more
  exciting if ..."), not as a formal conjecture; `Goal` is the existence side.
* Caveat (randomness): the random seed `r` (of `randBits n` bits) is a public random string that
  the transition functions read for free; it is not charged to the memory bound. This is the
  standard public-coin convention; charging the seed would make the model stricter.
* Memory between edges is a bit string of length at most `spaceBits n`; transition and output
  functions are otherwise computationally unbounded, as usual for streaming space bounds.
* The stream lists every edge exactly once, in an adversarial order fixed before the seed.
-/
import Mathlib.Data.List.Basic

namespace Boundless.Problems.Curated.PolylogPassStreamingExactBipartiteMatching

/-- Bipartite graph with `n` left vertices and `n` right vertices. -/
abbrev BipartiteGraph (n : Nat) := Fin n → Fin n → Bool

/-- A list of edges `M` is a valid matching in `G` if every edge is present in `G` and
    no left or right vertex is incident to two edges in `M`. -/
def ValidMatching {n : Nat} (G : BipartiteGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G e.1 e.2 = true) ∧
  (M.map Prod.fst).Nodup ∧
  (M.map Prod.snd).Nodup

/-- `M` is a maximum-cardinality matching of `G`. -/
def IsMaxMatching {n : Nat} (G : BipartiteGraph n) (M : List (Fin n × Fin n)) : Prop :=
  ValidMatching G M ∧ ∀ M' : List (Fin n × Fin n), ValidMatching G M' → M'.length ≤ M.length

/-- An edge stream represents `G` if it lists every edge of `G` exactly once (in arbitrary
    adversarial order). -/
def StreamRepresents {n : Nat} (G : BipartiteGraph n) (stream : List (Fin n × Fin n)) : Prop :=
  stream.Nodup ∧ ∀ u v : Fin n, (u, v) ∈ stream ↔ G u v = true

/-- Exact rational lower bound `|{r < numSeeds | P r}| ≥ (2/3) * numSeeds`, written without
    division or real numbers via a duplicate-free witness list of good seeds. -/
def AtLeastTwoThirds (numSeeds : Nat) (P : Nat → Prop) : Prop :=
  ∃ good : List Nat,
    good.Nodup ∧
    (∀ r ∈ good, r < numSeeds ∧ P r) ∧
    3 * good.length ≥ 2 * numSeeds

/-- A randomized multi-pass streaming algorithm for Bipartite Maximum Matching, with explicit
    pass bound `passes n`, memory bound `spaceBits n` bits, and random seed length `randBits n`.
    The transition functions depend only on `n`, the pass index, the random seed, the current
    `spaceBits n`-bounded memory state, and the currently scanned stream edge `(u, v)`. -/
structure MultiPassBMMAlgorithm where
  passes : Nat → Nat
  spaceBits : Nat → Nat
  randBits : Nat → Nat
  initMem : Nat → Nat → List Bool
  stepMem : Nat → Nat → Nat → List Bool → Nat → Nat → List Bool
  outputMatching : (n : Nat) → Nat → List Bool → List (Fin n × Fin n)
  initMem_bounded : ∀ n r, (initMem n r).length ≤ spaceBits n
  stepMem_bounded : ∀ n p r mem u v,
    mem.length ≤ spaceBits n → (stepMem n p r mem u v).length ≤ spaceBits n

/-- Execute a single pass `p` over `stream` starting from memory state `mem`. -/
def runSinglePass (alg : MultiPassBMMAlgorithm) {n : Nat} (p r : Nat)
    (mem : List Bool) (stream : List (Fin n × Fin n)) : List Bool :=
  stream.foldl (fun m e => alg.stepMem n p r m e.1.val e.2.val) mem

/-- Execute `numPasses` sequential passes over `stream` starting from `mem`. -/
def runPassesAux (alg : MultiPassBMMAlgorithm) {n : Nat} (r : Nat)
    (stream : List (Fin n × Fin n)) : Nat → Nat → List Bool → List Bool
  | 0, _, mem => mem
  | rem + 1, p, mem =>
      runPassesAux alg r stream rem (p + 1) (runSinglePass alg p r mem stream)

/-- Run a multi-pass streaming algorithm on `stream` with random seed `r` and extract its
    output matching. -/
def runBMMAlgorithm (alg : MultiPassBMMAlgorithm) {n : Nat} (r : Nat)
    (stream : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  let finalMem := runPassesAux alg r stream (alg.passes n) 0 (alg.initMem n r)
  alg.outputMatching n r finalMem


/-- Exact bipartite maximum matching has a `polylog(n)`-pass semi-streaming algorithm. -/
def Goal : Prop :=
  ∃ (alg : MultiPassBMMAlgorithm) (c_s k_s c_p k_p : Nat),
    (∀ n : Nat, 1 ≤ n → alg.spaceBits n ≤ c_s * n * (Nat.log2 (n + 1) + 1) ^ k_s) ∧
    (∀ n : Nat, 1 ≤ n → alg.passes n ≤ c_p * (Nat.log2 (n + 1) + 1) ^ k_p) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∀ (G : BipartiteGraph n) (stream : List (Fin n × Fin n)),
        StreamRepresents G stream →
        AtLeastTwoThirds (2 ^ alg.randBits n)
          (fun r => IsMaxMatching G (runBMMAlgorithm alg r stream)))

end Boundless.Problems.Curated.PolylogPassStreamingExactBipartiteMatching
