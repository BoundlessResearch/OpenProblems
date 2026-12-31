import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# SE986: Local Hadwiger's Conjecture

Source: Benjamin Moore, Luke Postle, and Lise Turner,
"Local Hadwiger's Conjecture", `arXiv:2203.06718v3` [math.CO] (14 Sep 2023),
Definition 1.8 and Conjecture 1.9 (Section 1).

For a finite simple graph `G`, a vertex `v ∈ V(G)`, and a radius `r : ℕ`, let `B_r[v]` be
the subgraph induced by all vertices reachable from `v` within graph distance `≤ r`. A graph
`G` is `r`-locally-`K_t`-minor-free if for every `v ∈ V(G)`, `B_r[v]` contains no `K_t` minor.
Moore, Postle, and Turner conjectured (Conjecture 1.9) that for every positive integer `t`,
there exists a constant `c_t > 0` such that every `⌈c_t log(v(G))⌉`-locally-`K_t`-minor-free
finite graph `G` is `t`-colourable. They proved Conjecture 1.9 for `t ≤ 5` (Theorem 1.11)
and showed tightness (Observation 1.13), leaving general `t ≥ 6` open.
-/

namespace DriveCurated.Batch231.SE986

open SimpleGraph

/-- The closed ball `B_r[v]` of radius `r` around `v` in `G`: all vertices `u`
    reachable from `v` with shortest-path distance `G.dist v u ≤ r` (requiring `G.Reachable`
    avoids the convention `G.dist v u = 0` on unreachable components). -/
def ballSet {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {u : V | G.edist v u ≤ (r : ℕ∞)}

/-- A simple graph `H` contains a `K_t`-minor if there exist `t` pairwise disjoint nonempty
    branch sets `B : Fin t → Set W`, each inducing a connected subgraph of `H`, with at least
    one edge of `H` joining `B i` and `B j` whenever `i ≠ j`. -/
def HasCliqueMinor {W : Type*} (H : SimpleGraph W) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set W,
    (∀ i : Fin t, (B i).Nonempty) ∧
    (∀ i j : Fin t, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i : Fin t, (H.induce (B i)).Connected) ∧
    (∀ i j : Fin t, i ≠ j → ∃ u ∈ B i, ∃ w ∈ B j, H.Adj u w)

/-- `G` is `r`-locally-`K_t`-minor-free if for every vertex `v`, the induced subgraph `B_r[v]`
    has no `K_t`-minor. -/
def LocallyMinorFree {V : Type*} (G : SimpleGraph V) (r t : ℕ) : Prop :=
  ∀ v : V, ¬ HasCliqueMinor (G.induce (ballSet G v r)) t

/-- **Open Problem SE986** (Moore, Postle, and Turner `arXiv:2203.06718v3`, Conjecture 1.9):
    For every integer `t ≥ 1`, there exists `c_t > 0` such that every finite graph `G`
    on `n` vertices that is `max 1 ⌈c_t log n⌉`-locally-`K_t`-minor-free is `t`-colorable. -/
def LocalHadwigerConjecture : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      LocallyMinorFree G (max 1 (Nat.ceil (c * Real.log (n : ℝ)))) t → G.Colorable t

/-- Sanity check: the complete graph `K_t` (`⊤` on `Fin t`) contains a `K_t`-minor. -/
theorem sanity_top_hasCliqueMinor (t : ℕ) :
    HasCliqueMinor (⊤ : SimpleGraph (Fin t)) t := by
  refine ⟨fun i => {i}, fun i => ⟨i, rfl⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_singleton.mpr hij
  · intro i
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨i, rfl⟩, fun w => ?_⟩
    have hw : w = ⟨i, rfl⟩ := Subtype.ext w.property
    subst hw
    exact SimpleGraph.Reachable.refl _
  · intro i j hij
    exact ⟨i, rfl, j, rfl, hij⟩

end DriveCurated.Batch231.SE986
