/-
Boundless Curated CS-F-GRPH-0615: does every oriented graph with minimum out-degree `δ`
contain a directed path of length `2δ`?

Question: this is the girth-3 case of Thomassé's conjecture. Cheng and Keevash ("On the length of
directed paths in digraphs", arXiv:2402.16776v4) state it as Conjecture 1: "Any oriented graph with
minimum out-degree δ contains a directed path of length 2δ". They disprove the strengthening to
girth g ≥ 4 and, for girth 3, prove only a directed path of length 1.5δ; the 2δ case remains open.
The bound is best possible (regular tournaments on 2δ+1 vertices).

What `Goal` states: for all `n δ` and every oriented graph `D` on `Fin n` (irreflexive and
asymmetric) with minimum out-degree at least `δ`, if `1 ≤ n` then `D` contains a simple directed
path of length `2 * δ`, i.e. `2δ + 1` distinct vertices with consecutive arcs.

Formalisation choices:
* Vertices are `Fin n`; an oriented graph is an irreflexive, asymmetric binary relation
  (`IsOriented`).
* Minimum out-degree ≥ `δ` means every vertex has at least `δ` out-neighbours, counted as the
  cardinality of the `Finset` of `v` with `D u v` (`MinOutDegGe`).
* A simple directed path of length `L` is an injective `p : Fin (L+1) → Fin n` with an arc from each
  vertex to the next (`HasDirectedPath`).
* The `1 ≤ n` guard is necessary: over the empty vertex set the out-degree premise is vacuous and
  the path conclusion would fail. When `δ ≥ n` the minimum-out-degree premise is unsatisfiable, so
  `Goal` holds vacuously for those parameters, which matches the mathematics.
* This is the full open conjecture, not the proved 1.5δ bound.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.DirectedPathOutDegree

open Classical

/-- An oriented graph on `Fin n` is an irreflexive, asymmetric binary relation. -/
def IsOriented {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  (∀ u, ¬ D u u) ∧ (∀ u v, D u v → ¬ D v u)

/-- Every vertex of `D` has out-degree at least `δ`. -/
noncomputable def MinOutDegGe {n : ℕ} (D : Fin n → Fin n → Prop) (δ : ℕ) : Prop :=
  ∀ u : Fin n, δ ≤ (Finset.univ.filter (fun v => D u v)).card

/-- `D` contains a simple directed path of length `L` (`L + 1` distinct vertices). -/
def HasDirectedPath {n : ℕ} (D : Fin n → Fin n → Prop) (L : ℕ) : Prop :=
  ∃ p : Fin (L + 1) → Fin n,
    Function.Injective p ∧
    ∀ i : Fin L, D (p i.castSucc) (p i.succ)

/-- Conjecture 1 (girth-3 Thomassé): every nonempty finite oriented graph with minimum out-degree
at least `δ` contains a simple directed path of length `2 * δ`. -/
def Goal : Prop :=
  ∀ (n δ : ℕ) (D : Fin n → Fin n → Prop),
    1 ≤ n →
    IsOriented D →
    MinOutDegGe D δ →
    HasDirectedPath D (2 * δ)

end Boundless.Problems.Curated.DirectedPathOutDegree
