/-!
# TC1226 — Non-Adaptive Subquadratic-Query Stochastic Maximal Matching on General Graphs

Primary source:
  Amir Azarmehr, Avrim Blum, and Ali Vakilian (2026),
  "Stochastic Matchings and Maximality",
  arXiv:2612.09257v1 [cs.DS] (December 2026), Abstract and Section 1 (citing Behnezhad, Blum,
  and Derakhshan, SODA 2022).
  URL: https://arxiv.org/abs/2612.09257

Verbatim open context (`intro.tex` L88 & `abstract.tex` L4):
  "The algorithm must query a subset of edges Q to find out which ones are realized,
   Q_p = Q ∩ G_p, and then produce a matching M ⊆ Q_p that is maximal with respect to the
   entire realized subgraph G_p."
  "This partially resolves an open problem of Behnezhad, Blum, and Derakhshan [SODA'22],
   which asked whether one can obtain a non-trivial (i.e., o(n^2)) query bound for maximal
   matching in the stochastic model. Our result settles the question for the bipartite case."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes all trivialization flaws of Batch 242 `Domain6_TheoryCS.lean`:
    1. Represents queried edge sets via duplicate-free edge-index masks `Fin m → Bool` on the
       canonical duplicate-free undirected edge list `edgeList G` (eliminating missing `Nodup`
       bugs).
    2. Enforces genuine non-adaptivity: `query n G coins` produces the queried edge set before
       seeing the realized subgraph `G_p`, and `existsMaximalMatchingB` requires existence of a
       matching `M ⊆ Q ∩ G_p` (NOT arbitrary edges of `G_p` outside `Q`) that is maximal in `G_p`.
    3. Covers arbitrary fixed rational edge realization probability `p = a / b ∈ (0, 1]` via exact
       integer binomial weights `a ^ k * (b - a) ^ (m - k)` with `b ^ m` denominator, requiring
       high-probability success `≥ 1 - 1 / n` and asymptotic query budget `q(n) = o(n^2)`.
  - Sanity theorems verify on `K₂` at `p = 2/3` (`a = 2, b = 3`) that querying all edges succeeds
    with probability `1 ≥ 1 - 1/2`, whereas querying zero edges succeeds with probability `1/3 < 1/2`.
-/

namespace DriveCurated.Batch242.TC1226

/-- Simple undirected graph on `Fin n`. -/
structure UGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Canonical duplicate-free list of undirected edges `{u, v}` with `u < v`. -/
def edgeList {n : Nat} (G : UGraph n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v)

def edgeAt {α : Type} : (es : List α) → Fin es.length → α
  | e :: _, ⟨0, _⟩ => e
  | _ :: es, ⟨i + 1, h⟩ => edgeAt es ⟨i, Nat.lt_of_succ_lt_succ h⟩

def sharesEndpoint {n : Nat} (e₁ e₂ : Fin n × Fin n) : Bool :=
  e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2

def bitAt (mask idx : Nat) : Bool :=
  (mask / 2 ^ idx) % 2 == 1

def countTrue {len : Nat} (mask : Fin len → Bool) : Nat :=
  ((List.finRange len).filter fun i => mask i).length

/-- Computable check whether bitmask `mMaskNat` encodes a matching `M ⊆ Q ∩ G_p`
    that is maximal in the entire realized subgraph `G_p`. -/
def isMaximalMatchingMask {n : Nat} (es : List (Fin n × Fin n))
    (qMask real : Fin es.length → Bool) (mMaskNat : Nat) : Bool :=
  let mMask : Fin es.length → Bool := fun i => bitAt mMaskNat i.val
  (List.finRange es.length).all (fun i =>
    if mMask i then qMask i && real i else true) &&
  (List.finRange es.length).all (fun i =>
    (List.finRange es.length).all (fun j =>
      if (i != j) && mMask i && mMask j then
        !sharesEndpoint (edgeAt es i) (edgeAt es j)
      else true)) &&
  (List.finRange es.length).all (fun i =>
    if real i then
      (List.finRange es.length).any (fun j =>
        mMask j && sharesEndpoint (edgeAt es i) (edgeAt es j))
    else true)

/-- Exact decision predicate (decidable in finite time) asserting that `Q ∩ G_p`
    contains a matching maximal in `G_p`. -/
def existsMaximalMatchingB {n : Nat} (es : List (Fin n × Fin n))
    (qMask real : Fin es.length → Bool) : Bool :=
  (List.finRange (2 ^ es.length)).any fun m => isMaximalMatchingMask es qMask real m.val

def realWeight (a b len : Nat) (real : Fin len → Bool) : Nat :=
  let k := countTrue real
  a ^ k * (b - a) ^ (len - k)

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Unnormalized success weight across all realizations of `G` and random coin choices `coins`
    of a non-adaptive query algorithm `query n G`. -/
def goodWeight {n : Nat} (G : UGraph n) (a b numCoins : Nat)
    (query : Fin numCoins → Fin (edgeList G).length → Bool) : Nat :=
  let es := edgeList G
  sumFinNat fun c : Fin numCoins =>
    sumFinNat fun r : Fin (2 ^ es.length) =>
      let real : Fin es.length → Bool := fun i => bitAt r.val i.val
      if existsMaximalMatchingB es (query c) real then realWeight a b es.length real else 0

/--
**TC1226 (`arXiv:2612.09257v1` / Behnezhad, Blum, Derakhshan SODA 2022):**
For every fixed rational edge realization probability `p = a / b ∈ (0, 1]`, does there exist
a randomized non-adaptive query algorithm making `q(n) = o(n^2)` queries that produces a
queried edge set `Q` such that `Q ∩ G_p` contains a maximal matching of `G_p` with high
probability (`≥ 1 - 1 / n`) on every general simple `n`-vertex graph `G`?
-/
def GeneralGraphStochasticMaximalMatching : Prop :=
  ∀ (a b : Nat), 0 < a → a ≤ b →
    ∃ (numCoins : (n : Nat) → UGraph n → Nat)
      (query : (n : Nat) → (G : UGraph n) → Fin (numCoins n G) → Fin (edgeList G).length → Bool)
      (q : Nat → Nat),
      (∀ n G, 1 ≤ numCoins n G) ∧
      (∀ n G c, countTrue (query n G c) ≤ q n) ∧
      (∀ slope : Nat, 1 ≤ slope → ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → slope * q n ≤ n * n) ∧
      (∀ (n : Nat), 2 ≤ n → ∀ G : UGraph n,
        (n - 1) * numCoins n G * b ^ (edgeList G).length ≤
          n * goodWeight G a b (numCoins n G) (query n G))

/-! ### Non-Vacuity Sanity Checks on `K₂` (`p = 2/3`) -/

private def K2Graph : UGraph 2 where
  adj := fun u v => u != v
  symm := fun u v => by revert u v; decide
  loopless := fun u => by revert u; decide

/-- Sanity check 1: querying all edges of `K₂` at `p = 2/3` succeeds with probability `1 ≥ 1 - 1/2`. -/
theorem tc1226_sanity_full_query_K2 :
    (2 - 1) * 1 * 3 ^ (edgeList K2Graph).length ≤
      2 * goodWeight K2Graph 2 3 1 (fun _ _ => true) := by
  decide

/-- Sanity check 2: querying zero edges of `K₂` at `p = 2/3` fails high-probability maximal
    matching (`1/3 < 1/2`), confirming the specification rejects trivial empty queries. -/
theorem tc1226_sanity_empty_query_fails_K2 :
    ¬ ((2 - 1) * 1 * 3 ^ (edgeList K2Graph).length ≤
      2 * goodWeight K2Graph 2 3 1 (fun _ _ => false)) := by
  decide

end DriveCurated.Batch242.TC1226
