import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Sullivan's second neighbourhood conjecture for oriented graphs (Conjecture 3)

Primary source: Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Shujing Wang, Anders Yeo and Yacong Zhou,
"On Seymour's and Sullivan's Second Neighbourhood Conjectures",
arXiv:2306.03493v2 (v2, 15 Jul 2026), Conjecture 3 (citing B. D. Sullivan, 2006).

Statement: Every nonempty finite oriented graph `D` (irreflexive and asymmetric digraph) has
a vertex `u` whose second out-neighborhood `N^{++}(u)` (vertices at directed distance 2 from
`u`, i.e. `w ≠ u`, `¬ D u w`, and `∃ v, D u v ∧ D v w`) is at least as large as its
in-neighborhood `N^-(u)` (`{v | D v u}`).

Modelling: oriented graphs are relations on `Fin n` that are irreflexive and asymmetric; `n ≥ 1`
is required (the empty graph has no vertex). This is Sullivan's conjecture, distinct from
Seymour's `|N⁺(u)| ≤ |N⁺⁺(u)|`.
-/

namespace Boundless.Problems.Curated.SullivanSecondNeighbourhood

open Classical

/-- An oriented graph on `Fin n` is an irreflexive, asymmetric binary relation. -/
def IsOriented {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  (∀ u, ¬ D u u) ∧ (∀ u v, D u v → ¬ D v u)

/-- The in-neighborhood `N^-(u)` of vertex `u` in `D`. -/
noncomputable def inNeighbors {n : ℕ} (D : Fin n → Fin n → Prop) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => D v u)

/-- The second out-neighborhood `N^{++}(u)` of vertex `u` in `D`: vertices `w ≠ u` with no
arc `u → w` that are reachable from `u` via a directed path of length 2. -/
noncomputable def secondOutNeighbors {n : ℕ} (D : Fin n → Fin n → Prop) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ u ∧ ¬ D u w ∧ ∃ v : Fin n, D u v ∧ D v w)

/-- Sullivan's Second Neighbourhood Conjecture: every nonempty finite oriented graph contains
a vertex `u` with `|N^-(u)| ≤ |N^{++}(u)|`. -/
def Goal : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop),
    1 ≤ n →
    IsOriented D →
    ∃ u : Fin n, (inNeighbors D u).card ≤ (secondOutNeighbors D u).card

end Boundless.Problems.Curated.SullivanSecondNeighbourhood
