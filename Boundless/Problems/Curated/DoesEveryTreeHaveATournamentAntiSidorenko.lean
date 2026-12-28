/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B199ai-AS1563): the
Fox–Himwich–Mani–Zhou conjecture on tournament anti-Sidorenko orientations of trees.

An oriented graph `H` is tournament anti-Sidorenko if `hom(H, T) ≤ 2^{-e(H)} m^{v(H)}` for every
tournament `T` on `m` vertices (Definition 1.1 of arXiv:2611.23222, following Fox, Himwich,
Mani and Zhou). Fox, Himwich, Mani and Zhou (arXiv:2402.08418) conjectured that every tree has
at least one tournament anti-Sidorenko orientation. Known for paths, stars, trees with exactly
one vertex of even degree, caterpillars, three-legged spiders and perfectly balanced trees.

Formalisation choices:
* A tree on `Fin v` (`v ≥ 1`) has `v - 1` edges, so the inequality is stated over `ℕ` as
  `2^{v-1} · hom(T⃗, K) ≤ m^v`, for every tournament `K` on `Fin m`, `m ≥ 1`.
* Homomorphisms are all maps `Fin v → Fin m` sending arcs to arcs (not necessarily injective),
  as in the definition.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite

namespace Boundless.Problems.Curated.TournamentAntiSidorenkoTrees

/-- `o` orients `T`: arcs are edges, and each edge gets exactly one direction. -/
def IsOrientation {v : ℕ} (T : SimpleGraph (Fin v)) (o : Fin v → Fin v → Prop) : Prop :=
  (∀ x y, o x y → T.Adj x y) ∧
  (∀ x y, T.Adj x y → (o x y ∧ ¬ o y x) ∨ (o y x ∧ ¬ o x y))

/-- `K` is a tournament on `Fin m`. -/
def IsTournament {m : ℕ} (K : Fin m → Fin m → Prop) : Prop :=
  (∀ a, ¬ K a a) ∧ (∀ a b, a ≠ b → (K a b ∧ ¬ K b a) ∨ (K b a ∧ ¬ K a b))

/-- The number of homomorphisms from `(Fin v, o)` to `(Fin m, K)`. -/
noncomputable def homCount {v m : ℕ} (o : Fin v → Fin v → Prop) (K : Fin m → Fin m → Prop) :
    ℕ :=
  Nat.card {φ : Fin v → Fin m // ∀ x y, o x y → K (φ x) (φ y)}

/-- Every tree has a tournament anti-Sidorenko orientation. -/
def Goal : Prop :=
  ∀ v : ℕ, 1 ≤ v → ∀ T : SimpleGraph (Fin v), T.IsTree →
    ∃ o : Fin v → Fin v → Prop, IsOrientation T o ∧
      ∀ m : ℕ, 1 ≤ m → ∀ K : Fin m → Fin m → Prop, IsTournament K →
        2 ^ (v - 1) * homCount o K ≤ m ^ v

end Boundless.Problems.Curated.TournamentAntiSidorenkoTrees
