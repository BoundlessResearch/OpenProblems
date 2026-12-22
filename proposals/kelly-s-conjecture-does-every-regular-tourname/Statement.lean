/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B139fm-FM474): Kelly's
conjecture on Hamiltonian-cycle decompositions of regular tournaments.

Source: Zhou, Bang-Jensen and Gao (arXiv:2612.07611, December 2026), which recalls the conjecture
posed by Kelly in 1968 — every regular tournament decomposes into (directed) Hamiltonian cycles —
and writes: "The conjecture, famously known as the Kelly Conjecture, has been verified by Kühn and
Osthus for sufficiently large regular tournaments but remains open in general."

Known: Kühn and Osthus (arXiv:1202.6219) proved Kelly's conjecture for all sufficiently large `n`,
so the remaining open content is the conjecture for all `n` (the small cases). A regular tournament
on `n` vertices exists only for odd `n = 2k + 1`, and then every vertex has out-degree `k` and the
arc set has size `k(2k + 1)`, which is exactly `k` Hamiltonian cycles' worth of arcs.

What `Goal` states: for every `k ≥ 1` and every regular tournament `T` on `2k + 1` vertices, the arc
set of `T` decomposes into `k` pairwise arc-disjoint directed Hamiltonian cycles.

Modelling choices:
* `RegularTournament k`: a complete, irreflexive relation `arc` on `Fin (2*k+1)` with every
  out-degree equal to `k`. `dec : DecidableRel arc` is a harmless field used only to count
  out-neighbours (`Decidable` is a subsingleton, so it does not add information).
* A directed Hamiltonian cycle is a single-cycle permutation `σ`: every vertex `v` has the arc
  `v → σ v`, and `σ` acts transitively (every `u` reaches every `v` by iterating `σ` fewer than `m`
  times). On `Fin m` this is exactly a spanning directed cycle.
* `k` cycles `C 0, …, C (k-1)` are arc-disjoint iff `C i v ≠ C j v` for `i ≠ j` and every vertex
  `v`: distinct cycles leave `v` along distinct arcs. Since each cycle uses exactly the `2k + 1`
  out-arcs of the vertices, `k` such arc-disjoint cycles exactly cover the `k(2k + 1)` arcs of `T`.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

namespace Boundless.Problems.Curated.KellyRegularTournamentDecomposition

/-- A regular tournament on `2 * k + 1` vertices (`k ≥ 1`): every vertex has out-degree `k`. -/
structure RegularTournament (k : ℕ) where
  arc : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop
  dec : DecidableRel arc
  irrefl : ∀ v, ¬ arc v v
  complete : ∀ u v, u ≠ v → (arc u v ↔ ¬ arc v u)
  regular : ∀ u, (Finset.univ.filter (fun v => @decide (arc u v) (dec u v))).card = k

/-- A directed Hamiltonian cycle on `Fin m` as a single-cycle permutation `σ`: every vertex has the
arc `v → σ v`, and `σ` acts transitively on the vertices. -/
def IsHamiltonianCycle {m : ℕ} (arc : Fin m → Fin m → Prop) (σ : Equiv.Perm (Fin m)) : Prop :=
  (∀ v, arc v (σ v)) ∧ (∀ u v : Fin m, ∃ r : ℕ, r < m ∧ (σ ^ r) u = v)

/-- **Kelly's conjecture** (Kelly 1968; Zhou, Bang-Jensen and Gao, arXiv:2612.07611): for every
`k ≥ 1` and every regular tournament `T` on `2 * k + 1` vertices, the arcs of `T` decompose into `k`
pairwise arc-disjoint directed Hamiltonian cycles. -/
def Goal : Prop :=
  ∀ (k : ℕ), 1 ≤ k →
    ∀ (T : RegularTournament k),
      ∃ C : Fin k → Equiv.Perm (Fin (2 * k + 1)),
        (∀ i : Fin k, IsHamiltonianCycle T.arc (C i)) ∧
        (∀ i j : Fin k, i ≠ j → ∀ v : Fin (2 * k + 1), C i v ≠ C j v)

end Boundless.Problems.Curated.KellyRegularTournamentDecomposition
