/-!
Open Problem CS-F-GRPH-0605:
The Cames van Batenburg--de Joannis de Verclos--Kang--Pirot conjecture:
is the strong chromatic index of every K_k-minor-free multigraph at most (3/2)(k - 2) Delta?

Primary source:
- Cames van Batenburg, de Joannis de Verclos, Kang, and Pirot, "Strong chromatic index and
  Hadwiger number" (arXiv:1905.06031; Journal of Graph Theory 100 (2022), 435-457).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_GRPH_0605

/-- A finite loopless multigraph on `n` vertices and `m` edges (parallel edges allowed). -/
structure Multigraph (n m : Nat) where
  u : Fin m -> Fin n
  v : Fin m -> Fin n
  hLoopless : ∀ e : Fin m, u e ≠ v e

/-- Vertex `x` is an endpoint of edge `e`. -/
def incident {n m : Nat} (G : Multigraph n m) (e : Fin m) (x : Fin n) : Prop :=
  G.u e = x ∨ G.v e = x

/-- Degree of vertex `x` in multigraph `G` (counting parallel edges with multiplicity). -/
def deg {n m : Nat} (G : Multigraph n m) (x : Fin n) : Nat :=
  ((List.finRange m).filter (fun e => G.u e == x || G.v e == x)).length

/-- Maximum degree of `G` is at most `delta`. -/
def maxDegLe {n m : Nat} (G : Multigraph n m) (delta : Nat) : Prop :=
  ∀ x : Fin n, deg G x ≤ delta

/-- Edges `e1` and `e2` share at least one endpoint in `G`. -/
def edgesAdjacent {n m : Nat} (G : Multigraph n m) (e1 e2 : Fin m) : Prop :=
  ∃ x : Fin n, incident G e1 x ∧ incident G e2 x

/-- Edges `e1` and `e2` are at distance at most 2 in `G`: either they share an endpoint
    or there exists a third edge `e3` adjacent to both `e1` and `e2`. -/
def withinDist2 {n m : Nat} (G : Multigraph n m) (e1 e2 : Fin m) : Prop :=
  edgesAdjacent G e1 e2 ∨ ∃ e3 : Fin m, edgesAdjacent G e1 e3 ∧ edgesAdjacent G e3 e2

/-- `G` admits a proper strong edge coloring using `C` colors: no two distinct edges at
    distance at most 2 receive the same color. -/
def hasStrongEdgeColoring {n m : Nat} (G : Multigraph n m) (C : Nat) : Prop :=
  ∃ col : Fin m -> Fin C,
    ∀ e1 e2 : Fin m, e1 ≠ e2 -> withinDist2 G e1 e2 -> col e1 ≠ col e2

/-- Reachability between `x` and `y` in `G` using only vertices assigned to branch set `i`. -/
inductive reachesInBag {n m k : Nat} (G : Multigraph n m)
    (bag : Fin n -> Option (Fin k)) (i : Fin k) : Fin n -> Fin n -> Prop where
  | refl {x : Fin n} : bag x = some i -> reachesInBag G bag i x x
  | step {x y z : Fin n} (e : Fin m) :
      bag x = some i -> bag y = some i ->
      ((G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)) ->
      reachesInBag G bag i y z ->
      reachesInBag G bag i x z

/-- `G` contains `K_k` as a minor iff there exist `k` pairwise disjoint nonempty connected
    vertex branch sets (encoded by `bag : Fin n -> Option (Fin k)`) with an edge of `G`
    joining every distinct pair of branch sets. -/
def hasCliqueMinor {n m : Nat} (G : Multigraph n m) (k : Nat) : Prop :=
  ∃ bag : Fin n -> Option (Fin k),
    (∀ i : Fin k, ∃ x : Fin n, bag x = some i) ∧
    (∀ (i : Fin k) (x y : Fin n),
      bag x = some i -> bag y = some i -> reachesInBag G bag i x y) ∧
    (∀ i j : Fin k, i ≠ j ->
      ∃ e : Fin m,
        (bag (G.u e) = some i ∧ bag (G.v e) = some j) ∨
        (bag (G.u e) = some j ∧ bag (G.v e) = some i))

/-- `G` is `K_k`-minor-free iff `G` does not contain `K_k` as a minor. -/
def isCliqueMinorFree {n m : Nat} (G : Multigraph n m) (k : Nat) : Prop :=
  ¬ hasCliqueMinor G k

/-- Open Problem CS-F-GRPH-0605:
    For every integer `k ≥ 4`, every `K_k`-minor-free multigraph `G` of maximum degree at
    most `delta` has strong chromatic index at most `(3/2)(k - 2) * delta` (equivalently
    admits a strong edge coloring with `(3 * (k - 2) * delta) / 2` colors). -/
def OpenProblem : Prop :=
  ∀ (k : Nat), 4 ≤ k ->
    ∀ (n m delta : Nat) (G : Multigraph n m),
      maxDegLe G delta ->
      isCliqueMinorFree G k ->
      hasStrongEdgeColoring G ((3 * (k - 2) * delta) / 2)

end Boundless.Curated.CS_F_GRPH_0605
