/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B186ccf-TC1001): the minimum
fraction of synchronizing road colourings of a primitive digraph.

Source: V. V. Gusev and M. Szykuła, "On the Number of Synchronizing Colorings of Digraphs", CIAA 2015,
arXiv:1508.02133. Abstract: "we conjecture that 1 - 1/k is the smallest possible fraction of
synchronizing colorings, except for a single exceptional example on 6 vertices for k = 2."

What `Goal` states: for every primitive `k`-out-regular directed multigraph `D` on `n` vertices
(`n ≥ 1`, `k ≥ 2`) that is not isomorphic to the exceptional digraph `G30` of the paper (Figure 2, 6 vertices,
`k = 2`, only 30 of its 64 road colourings synchronize), at least a `(k - 1) / k` fraction of the
`(k!)^n` road colourings of `D` are synchronizing.

Modelling choices: a digraph stores the `k` targets of the arcs leaving each vertex (indexed by
`Fin k`, loops and parallel arcs allowed). A road colouring gives each vertex a bijection from its
arcs to the `k` letters (so there are `(k!)^n` colourings of the arc-indexed digraph; colourings are
counted per arc-indexing, which scales the count of the paper by a uniform factor for parallel
arcs and leaves the fraction unchanged). Primitive means that some exponent `m ≥ 1` has every
vertex reaching every vertex in exactly `m` steps. A colouring is synchronizing when some word of
letters maps all vertices to one vertex. The excluded digraph is `G30`: arcs 1→3, 1→6, 2→3, 2→6,
3→2, 3→5, 4→2, 4→5, 5→1, 5→4, 6→1, 6→4 (read from the LaTeX source of Figure 2), excluded up to
isomorphism. Only this one digraph is excluded, not all `(n, k) = (6, 2)` digraphs.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace Boundless.Problems.Curated.SynchronizingColoringFraction

/-- A `k`-out-regular directed multigraph on `n` vertices: `target v i` is the head of the
`i`-th arc leaving `v`. -/
structure KOutRegDigraph (n k : Nat) where
  target : Fin n → Fin k → Fin n

/-- `m` steps from `u` can reach `v`. -/
def Reach {n k : Nat} (D : KOutRegDigraph n k) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | t + 1, u, v => ∃ i : Fin k, Reach D t (D.target u i) v

/-- Primitive: some `m ≥ 1` such that every vertex reaches every vertex in exactly `m` steps. -/
def IsPrimitive {n k : Nat} (D : KOutRegDigraph n k) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ ∀ u v : Fin n, Reach D m u v

/-- A road colouring: at each vertex, the arcs are bijectively assigned the `k` letters. -/
def IsRoadColoring {n k : Nat} (col : Fin n → Fin k → Fin k) : Prop :=
  ∀ v : Fin n, Function.Bijective (col v)

/-- Follow a word of letters from a vertex: at `q` the letter `c` takes the arc `i` with
`col q i = c`; equivalently the arc `(col q).symm c` for a road colouring. -/
def step {n k : Nat} (D : KOutRegDigraph n k) (col : Fin n → Fin k → Fin k)
    (q : Fin n) (c : Fin k) (q' : Fin n) : Prop :=
  ∃ i : Fin k, col q i = c ∧ D.target q i = q'

/-- `w` sends `q` to `q'`. -/
def Runs {n k : Nat} (D : KOutRegDigraph n k) (col : Fin n → Fin k → Fin k) :
    Fin n → List (Fin k) → Fin n → Prop
  | q, [], q' => q = q'
  | q, c :: w, q' => ∃ r, step D col q c r ∧ Runs D col r w q'

/-- A road colouring is synchronizing if some word sends every vertex to one common vertex. -/
def IsSyncColoring {n k : Nat} (D : KOutRegDigraph n k) (col : Fin n → Fin k → Fin k) : Prop :=
  IsRoadColoring col ∧ ∃ (w : List (Fin k)) (t : Fin n), ∀ q, Runs D col q w t

/-- Out-neighbours of the exceptional digraph `G30` (vertices `1..6` of the paper as `0..5`). -/
def g30Out : Fin 6 → Multiset (Fin 6)
  | 0 => {2, 5}
  | 1 => {2, 5}
  | 2 => {1, 4}
  | 3 => {1, 4}
  | 4 => {0, 3}
  | 5 => {0, 3}

/-- `D` is isomorphic to `G30`: some relabelling of vertices matches out-neighbour multisets. -/
def IsG30 {n k : Nat} (D : KOutRegDigraph n k) : Prop :=
  ∃ σ : Fin n ≃ Fin 6, ∀ v : Fin n,
    (Finset.univ.val.map (D.target v)).map σ = g30Out (σ v)

/-- Gusev–Szykuła conjecture: apart from `G30`, every primitive `k`-out-regular digraph has at
least a `(k - 1) / k` fraction of its road colourings synchronizing. -/
def Goal : Prop :=
  ∀ (n k : Nat), 1 ≤ n → 2 ≤ k → ∀ D : KOutRegDigraph n k, IsPrimitive D → ¬ IsG30 D →
    (k - 1) * Nat.card {col : Fin n → Fin k → Fin k // IsRoadColoring col} ≤
      k * Nat.card {col : Fin n → Fin k → Fin k // IsSyncColoring D col}

end Boundless.Problems.Curated.SynchronizingColoringFraction
