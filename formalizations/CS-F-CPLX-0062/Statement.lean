/-!
Open Problem CS-F-CPLX-0062:
Bondy's linear-length cycle conjecture for cyclically 4-edge-connected cubic graphs.

Primary sources:
- Bondy–Murty, Graph Theory (Appendix A: Open Problems).
- Graph Conjectures Benchmark: BM_bondy_cubic_cyclically_4_connected_long_cycle
  (https://inria.hal.science/hal-05211979v1).

Faithful Lean 4 v4.36.0 formalization of the problem statement using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_CPLX_0062

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  hSymm : ∀ u v, adj u v = adj v u
  hLoopless : ∀ v, adj v v = false

/-- A graph `G` is cubic (3-regular) iff every vertex has degree exactly 3. -/
def isCubic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, ((List.finRange n).filter (fun w => G.adj v w)).length = 3

/-- A simple cycle in `G` is a duplicate-free list `cyc` of at least 3 vertices whose
    consecutive entries (cyclically) are adjacent in `G`. -/
def isCycle {n : Nat} (G : SimpleGraph n) (cyc : List (Fin n)) : Prop :=
  ∃ hLen : 3 ≤ cyc.length,
    cyc.Nodup ∧
    ∀ (i : Nat) (hi : i < cyc.length),
      G.adj cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = true

/-- Reachability between `u` and `v` in `G` while avoiding a forbidden vertex set `S`. -/
inductive reachesAvoiding {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) :
    Fin n -> Fin n -> Prop where
  | refl {u : Fin n} : u ∉ S -> reachesAvoiding G S u u
  | step {u w v : Fin n} :
      u ∉ S -> w ∉ S -> G.adj u w = true ->
      reachesAvoiding G S w v -> reachesAvoiding G S u v

/-- A finite simple graph `G` on `n` vertices is 3-connected iff `4 ≤ n` and deleting any
    set `S` of at most 2 vertices leaves a connected graph. -/
def is3Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  4 ≤ n ∧
  ∀ (S : List (Fin n)), S.length ≤ 2 ->
    ∀ (u v : Fin n), u ∉ S -> v ∉ S -> reachesAvoiding G S u v

/-- Number of edges of `G` crossing from `{u | side u = false}` to `{v | side v = true}`. -/
def cutSize {n : Nat} (G : SimpleGraph n) (side : Fin n -> Bool) : Nat :=
  ((List.finRange n).filter (fun u => side u == false)).foldl (fun acc u =>
    acc + ((List.finRange n).filter (fun v => side v == true && G.adj u v)).length) 0

/-- A graph `G` is cyclically 4-edge-connected iff every edge cut separating two cycles
    (equivalently, every bipartition `side : Fin n -> Bool` with a cycle on each side)
    has at least 4 crossing edges. -/
def isCyclically4EdgeConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ (side : Fin n -> Bool),
    (∃ c0 : List (Fin n), isCycle G c0 ∧ ∀ v, v ∈ c0 -> side v = false) ->
    (∃ c1 : List (Fin n), isCycle G c1 ∧ ∀ v, v ∈ c1 -> side v = true) ->
    4 ≤ cutSize G side

/-- Open Problem CS-F-CPLX-0062 (Bondy's conjecture):
    There exists a positive constant `c = 1 / m` (`1 ≤ m`) such that every 3-connected,
    cyclically 4-edge-connected cubic graph on `n` vertices contains a simple cycle of
    length at least `c * n` (i.e., `n ≤ m * cyc.length`). -/
def OpenProblem : Prop :=
  ∃ m : Nat, 1 ≤ m ∧
    ∀ (n : Nat) (G : SimpleGraph n),
      isCubic G ->
      is3Connected G ->
      isCyclically4EdgeConnected G ->
      ∃ cyc : List (Fin n), isCycle G cyc ∧ n ≤ m * cyc.length

end Boundless.Curated.CS_F_CPLX_0062
