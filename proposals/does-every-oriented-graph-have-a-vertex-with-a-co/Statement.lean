/-
Boundless Curated CS-F-GRPH-0599 (literature; Curated Formal Open Problems (Drive), B162db-TC908):
the complete-matching strengthening of Seymour's Second Neighborhood Conjecture.

Question: does every finite oriented graph `D` contain a vertex `x` admitting a complete matching
from its first out-neighborhood `N⁺(x)` into its second out-neighborhood `N⁺⁺(x)` — an injective
map `m : N⁺(x) → N⁺⁺(x)` with an arc `y → m(y)` for every `y ∈ N⁺(x)`?

Source: Yandong Bai, Binlong Li and Boram Park, "Towards a strengthening of the second neighborhood
conjecture", arXiv:2607.18047 (20 Jul 2026). They "study a stronger property, asking for a vertex
`x` such that there exists a complete matching from `N⁺_D(x)` to `N⁺⁺_D(x)`", and prove it "for every
oriented graph with minimum out-degree at most 5, and also for every 5-anti-transitive oriented
graph" (hence for every oriented planar graph); it remains open for general oriented graphs.

What `Goal` states: for every `n` and every oriented graph `D` on `Fin n`, there exist a vertex `x`
and a function `mate : Fin n → Fin n` that, restricted to `N⁺(x)`, lands in `N⁺⁺(x)` along arcs of
`D` and is injective on `N⁺(x)`.

Formalisation choices / caveats:
* An `OrientedGraph` on `Fin n` (`n ≥ 1`) is a loopless digraph with no 2-cycles (`arc u v →
  ¬ arc v u`). `firstOutNbr D x = N⁺(x) = {y : arc x y}`. `secondOutNbr D x = N⁺⁺(x) = {z ≠ x :
  ¬ arc x z ∧ ∃ y, arc x y ∧ arc y z}` (vertices reachable in exactly two steps and not already an
  out-neighbor), the standard second out-neighborhood.
* A complete matching is a map `mate` that sends each `y ∈ N⁺(x)` to some `mate y ∈ N⁺⁺(x)` with
  `arc y (mate y)`, and is injective on `N⁺(x)`; this is exactly an injection `N⁺(x) ↪ N⁺⁺(x)`
  along arcs.
* Strength: this is STRICTLY STRONGER than Seymour's original Second Neighborhood Conjecture
  `|N⁺⁺(x)| ≥ |N⁺(x)|` (a complete matching immediately forces that cardinality inequality). The
  cardinality version is a different, weaker statement; see the `README` for 2026 claimed proofs of
  the weaker version, which do NOT resolve this matching strengthening.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace Boundless.Problems.Curated.SeymourSecondNeighborhoodCompleteMatching

/-- A finite oriented graph on `Fin n` (`n ≥ 1`): no loops and no directed 2-cycles. -/
structure OrientedGraph (n : Nat) where
  hN : 1 ≤ n
  arc : Fin n → Fin n → Bool
  hNoLoop : ∀ u, arc u u = false
  hAntisymm : ∀ u v, arc u v = true → arc v u = false

/-- First out-neighborhood `N⁺(x)`. -/
def firstOutNbr {n : Nat} (D : OrientedGraph n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y : Fin n => D.arc x y = true)

/-- Second out-neighborhood `N⁺⁺(x)`: vertices at directed distance exactly 2 from `x`. -/
def secondOutNbr {n : Nat} (D : OrientedGraph n) (x : Fin n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun z : Fin n =>
    z ≠ x ∧ D.arc x z = false ∧ ∃ y : Fin n, D.arc x y = true ∧ D.arc y z = true)

/--
**CS-F-GRPH-0599 (arXiv:2607.18047, Bai–Li–Park).**
Does every finite oriented graph `D` contain a vertex `x` admitting a complete matching from
`N⁺(x)` into `N⁺⁺(x)` (an injective `m : N⁺(x) → N⁺⁺(x)` with an arc `y → m(y)` for every
`y ∈ N⁺(x)`)? Strictly stronger than Seymour's Second Neighborhood Conjecture.
-/
def Goal : Prop :=
  ∀ (n : Nat) (D : OrientedGraph n),
    ∃ (x : Fin n) (mate : Fin n → Fin n),
      (∀ y ∈ firstOutNbr D x, mate y ∈ secondOutNbr D x ∧ D.arc y (mate y) = true) ∧
      (∀ y1 ∈ firstOutNbr D x, ∀ y2 ∈ firstOutNbr D x, mate y1 = mate y2 → y1 = y2)

end Boundless.Problems.Curated.SeymourSecondNeighborhoodCompleteMatching
