import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Open Problem CS-F-CPLX-0063:
Weighted Caccetta–Häggkvist conjecture.

Primary sources:
- Bondy–Murty, Graph Theory (Appendix A: Open Problems).
- Graph Conjectures Benchmark: BM_caccetta_haggkvist_weighted_cycle
  (https://inria.hal.science/hal-05211979v1).

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_F_CPLX_0063

open scoped BigOperators

/-- A finite loopless directed graph on vertex set `Fin n` (`1 ≤ n`). -/
structure Digraph (n : Nat) where
  hPos : 1 ≤ n
  arc : Fin n -> Fin n -> Bool
  hLoopless : ∀ v, arc v v = false

/-- Directed reachability from `u` to `v` in `D`. -/
inductive reaches {n : Nat} (D : Digraph n) : Fin n -> Fin n -> Prop where
  | refl (u : Fin n) : reaches D u u
  | step {u w v : Fin n} : D.arc u w = true -> reaches D w v -> reaches D u v

/-- A digraph `D` is strongly connected iff every vertex reaches every other vertex. -/
def isStronglyConnected {n : Nat} (D : Digraph n) : Prop :=
  ∀ u v : Fin n, reaches D u v

/-- Out-weight `w^+(v) = ∑_{(v, u) ∈ A(D)} w(v, u)` at vertex `v`. -/
noncomputable def outWeight {n : Nat} (D : Digraph n) (w : Fin n -> Fin n -> ℝ)
    (v : Fin n) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => D.arc v u = true), w v u

/-- In-weight `w^-(v) = ∑_{(u, v) ∈ A(D)} w(u, v)` at vertex `v`. -/
noncomputable def inWeight {n : Nat} (D : Digraph n) (w : Fin n -> Fin n -> ℝ)
    (v : Fin n) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => D.arc u v = true), w u v

/-- Total weight of a directed cycle `cyc` of length `≥ 2`. -/
noncomputable def cycleWeight {n : Nat} (w : Fin n -> Fin n -> ℝ)
    (cyc : List (Fin n)) (hLen : 2 ≤ cyc.length) : ℝ :=
  ∑ i : Fin cyc.length,
    w (cyc[i.val]'i.isLt) (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))

/-- Open Problem CS-F-CPLX-0063 (Weighted Caccetta–Häggkvist conjecture):
    Every strongly connected digraph `D` with a positive real weight function `w` on its
    arcs satisfying `w^-(v) ≥ 1` and `w^+(v) ≥ 1` for every vertex `v` contains a directed
    cycle of total weight at least `1`. -/
def OpenProblem : Prop :=
  ∀ (n : Nat) (D : Digraph n) (w : Fin n -> Fin n -> ℝ),
    isStronglyConnected D ->
    (∀ u v : Fin n, D.arc u v = true -> 0 < w u v) ->
    (∀ v : Fin n, 1 ≤ inWeight D w v) ->
    (∀ v : Fin n, 1 ≤ outWeight D w v) ->
    ∃ (cyc : List (Fin n)) (hLen : 2 ≤ cyc.length),
      cyc.Nodup ∧
      (∀ (i : Nat) (hi : i < cyc.length),
        D.arc cyc[i] (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = true) ∧
      (1 : ℝ) ≤ cycleWeight w cyc hLen

end Boundless.Curated.CS_F_CPLX_0063
