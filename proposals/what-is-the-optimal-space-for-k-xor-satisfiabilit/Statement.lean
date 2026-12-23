/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B142db-DB719): can
satisfiability of k-XOR with literals be decided on binary streams in near-linear space?

Source: A. Bandekar, A. Sharma, S. Velusamy, "A New Characterization of Streaming Decidability of
Boolean CSPs Under Deletions" (arXiv:2611.07309v2), Section 2.2: on binary streams (every
constraint frequency in {0,1} after each update) there is an O_k(n² polylog n)-space algorithm for
every fixed k (Kuchlous 2025, Thm 5.1.3, pointed out by Putterman), while insertion-only streams
need Θ̃_k(n) and strict-turnstile streams Θ̃_k(n^⌈k/2⌉) bits. "Determining the optimal space bound
for k-XOR satisfiability with literals on binary streams and obtaining a corresponding
classification for general Boolean relations remain interesting open problems."

What `Goal` states (one side of the question): for every fixed k ≥ 3 there are constants c, d such
that for every n ≥ k some one-pass randomized streaming algorithm with at most
c · n · (log₂(n+2)+1)^d bits of memory decides, with probability at least 2/3 on every binary stream
of k-XOR constraints with literals over n variables, whether the final instance is satisfiable.
Proving `Goal` shows that binary streams are as easy as insertion-only streams (matching the
Ω̃_k(n) lower bound inherited from insertion-only streams); refuting it (a lower bound
n^{1+δ} beyond polylogarithmic factors for some fixed k ≥ 3) shows deletions cost more even when
frequencies stay in {0,1}. The source's question "determine the optimal space" is broader; this
`Goal` decides only whether the answer is near-linear for every k.

Modelling choices:
* A constraint is ℓ₁ ⊕ … ⊕ ℓ_k = 1 with literals ℓ_j = x_{v_j} or ¬x_{v_j}: a scope
  `vars : Fin k → Fin n` (repeated variables allowed) and negation pattern `neg : Fin k → Bool`.
  Constraints with different negation patterns are different constraints, as in the source.
* A stream is a list of (constraint, insert/delete) updates; it is binary when after every prefix
  every constraint has net frequency 0 or 1. The final instance is the set of constraints with
  frequency 1. Streams have arbitrary length.
* An algorithm (for fixed k, n) is a deterministic automaton on 2^S memory states, parameterised by
  a random seed among 2^R equiprobable seeds; S counts memory bits. The seed is public and not
  charged to the space bound (R is unbounded; random-oracle / public-coin model), which is slightly
  more generous to the algorithm than storing private random bits. The algorithm may depend on n
  (non-uniform, the usual convention for streaming space bounds).
* Success: for each binary stream, at least 2/3 of the seeds give the correct answer.
-/
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.BinaryStreamKXorNearLinearSpace

/-- The k-XOR constraint `⊕_j (x_{vars j} ⊕ neg j) = 1` on `n` variables. -/
structure KXorConstraint (k n : Nat) where
  vars : Fin k → Fin n
  neg : Fin k → Bool

/-- Equality test on constraints. -/
def KXorConstraint.beq {k n : Nat} (c₁ c₂ : KXorConstraint k n) : Bool :=
  (List.finRange k).all (fun j => c₁.vars j == c₂.vars j && c₁.neg j == c₂.neg j)

/-- The constraint is satisfied by the assignment `a`. -/
def KXorConstraint.sat {k n : Nat} (a : Fin n → Bool) (c : KXorConstraint k n) : Bool :=
  (List.finRange k).foldl (fun acc j => xor acc (xor (a (c.vars j)) (c.neg j))) false

/-- An update: a constraint and `true` for insertion, `false` for deletion. -/
abbrev Update (k n : Nat) := KXorConstraint k n × Bool

/-- Net frequency of `c` after the updates. -/
def frequency {k n : Nat} (updates : List (Update k n)) (c : KXorConstraint k n) : Int :=
  updates.foldl
    (fun acc u => if KXorConstraint.beq u.1 c then (if u.2 then acc + 1 else acc - 1) else acc) 0

/-- Binary stream: after every prefix every constraint has frequency 0 or 1. -/
def IsBinaryStream {k n : Nat} (stream : List (Update k n)) : Prop :=
  ∀ pre : List (Update k n), pre <+: stream →
    ∀ c : KXorConstraint k n, frequency pre c = 0 ∨ frequency pre c = 1

/-- The final instance (constraints of frequency 1) is satisfiable. -/
def FinalSatisfiable {k n : Nat} (stream : List (Update k n)) : Prop :=
  ∃ a : Fin n → Bool, ∀ c : KXorConstraint k n, frequency stream c = 1 → c.sat a = true

/-- A one-pass streaming algorithm with `S` memory bits and a public seed among `2 ^ R`. -/
structure StreamAlg (k n S R : Nat) where
  init : Fin (2 ^ R) → Fin (2 ^ S)
  step : Fin (2 ^ R) → Fin (2 ^ S) → Update k n → Fin (2 ^ S)
  accept : Fin (2 ^ R) → Fin (2 ^ S) → Bool

/-- Output of the algorithm on `stream` with seed `r`. -/
def StreamAlg.run {k n S R : Nat} (alg : StreamAlg k n S R) (r : Fin (2 ^ R))
    (stream : List (Update k n)) : Bool :=
  alg.accept r (stream.foldl (alg.step r) (alg.init r))

/-- At least 2/3 of the seeds answer correctly on `stream`. -/
def StreamAlg.CorrectOn {k n S R : Nat} (alg : StreamAlg k n S R)
    (stream : List (Update k n)) : Prop :=
  ∃ good : Finset (Fin (2 ^ R)), 2 * 2 ^ R ≤ 3 * good.card ∧
    ∀ r ∈ good, (alg.run r stream = true ↔ FinalSatisfiable stream)

/-- DB719 (one side): for every fixed k ≥ 3, k-XOR satisfiability with literals on binary streams
is decidable with probability 2/3 in Õ_k(n) bits of memory. -/
def Goal : Prop :=
  ∀ k : Nat, 3 ≤ k →
    ∃ c d : Nat, ∀ n : Nat, k ≤ n →
      ∃ (S R : Nat) (alg : StreamAlg k n S R),
        S ≤ c * n * (Nat.log2 (n + 2) + 1) ^ d ∧
        ∀ stream : List (Update k n), IsBinaryStream stream → alg.CorrectOn stream

end Boundless.Problems.Curated.BinaryStreamKXorNearLinearSpace
