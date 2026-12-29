/-
Boundless Curated CS-F-GRPH-0583 (Drive B137db-TC810): the
Gishboliner–Tomon conjecture on polynomial removal lemmas for ordered graphs, in its reduced
form: does every ordered forest have a polynomial (non-induced) removal lemma?

Source: L. Gishboliner, B. Šimić, "Polynomial removal lemma for ordered matchings"
(arXiv:2307.01652v2, 14 Feb 2025). Gishboliner and Tomon "conjectured that the (non-induced)
`H`-removal lemma has polynomial bounds if and only if the ordered core of `H` is an (ordered)
forest. As observed in [14], to prove this conjecture it suffices to show that the `H`-removal
lemma has polynomial bounds for every ordered forest `H`." Gishboliner–Šimić prove it for every
ordered matching (`(ε/C)^C n^t` copies with `C = C(t)`) and write: "It would be interesting to
extend this result to other families of ordered forests, such as ordered paths."

What `Goal` states: for every ordered forest `H` on `Fin t` (`t ≥ 2`, at least one edge) there
are `c > 0` and `k ≥ 1` such that for all `0 < ε < 1`, `n ≥ 1` and every simple graph `G` on
`Fin n` (ordered by the order of `Fin n`) from which at least `ε n²` edges must be deleted to
destroy all order-preserving copies of `H`, `G` contains at least `c εᵏ nᵗ` such copies.

Relation to the source's conjecture: `Goal` is exactly the "if" half of the Gishboliner–Tomon
conjecture. The ordered core of a forest is a subgraph of it, hence a forest, so the "if" half
implies `Goal`; conversely, by the observation of Gishboliner–Tomon quoted above, polynomial
bounds for all ordered forests give polynomial bounds for every `H` whose ordered core is a
forest. The "only if" half (no polynomial bound when the ordered core is not a forest) is
attributed to Gishboliner–Tomon (Combinatorial Theory 2, 2022); the Gishboliner–Šimić text only
restates the conjecture and the reduction, and calls the forest case open beyond matchings.

Modelling choices:
* Graphs are symmetric loopless Boolean adjacency matrices on `Fin n`; the vertex order is the
  order of `Fin n`. A copy of `H` is a strictly increasing map `Fin t → Fin n` sending edges to
  edges (non-induced); copies are counted as maps.
* "Forest": no injective closed walk `f 0, …, f (L-1), f 0` of length `L ≥ 3` along edges.
* `ε`-far: every `H`-free simple spanning subgraph of `G` misses at least `ε n²` of its pairs.
* Edgeless `H` and `t ≤ 1` are excluded; they are trivial.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace Boundless.Problems.Curated.OrderedForestPolynomialRemoval

/-- A graph on `Fin n` as a Boolean adjacency matrix. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- Simple undirected: loopless and symmetric. -/
def Simple {n : ℕ} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- Number of unordered pairs `u < v` on which `G` and `H` differ. -/
noncomputable def editDist {n : ℕ} (G H : Graph n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G p.1 p.2 ≠ H p.1 p.2)).card

/-- `H` has an edge. -/
def HasEdge {t : ℕ} (H : Graph t) : Prop :=
  ∃ u v : Fin t, H u v = true

/-- `H` has no cycle of length at least 3. -/
def IsForest {t : ℕ} (H : Graph t) : Prop :=
  ∀ (L : ℕ) (hL : 3 ≤ L) (f : Fin L → Fin t), Function.Injective f →
    ¬ ∀ j : Fin L, H (f j) (f ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true

/-- `φ` is an order-preserving (non-induced) copy of `H` in `G`. -/
def IsOrderedCopy {t n : ℕ} (H : Graph t) (G : Graph n) (φ : Fin t → Fin n) : Prop :=
  StrictMono φ ∧ ∀ u v : Fin t, H u v = true → G (φ u) (φ v) = true

open Classical in
/-- Number of ordered copies of `H` in `G`. -/
noncomputable def orderedCopyCount {t n : ℕ} (H : Graph t) (G : Graph n) : ℕ :=
  (Finset.univ.filter (fun φ : Fin t → Fin n => IsOrderedCopy H G φ)).card

/-- `G'` is obtained from `G` by deleting edges. -/
def IsSubgraph {n : ℕ} (G' G : Graph n) : Prop :=
  ∀ u v : Fin n, G' u v = true → G u v = true

/-- At least `ε n²` edges must be deleted from `G` to make it `H`-free. -/
def IsEpsFar {t n : ℕ} (H : Graph t) (G : Graph n) (ε : ℝ) : Prop :=
  ∀ G' : Graph n, Simple G' → IsSubgraph G' G → (∀ φ, ¬ IsOrderedCopy H G' φ) →
    ε * (n : ℝ) ^ 2 ≤ (editDist G G' : ℝ)

/-- Every ordered forest has a polynomial removal lemma (reduced Gishboliner–Tomon conjecture). -/
def Goal : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ H : Graph t, Simple H → HasEdge H → IsForest H →
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧ 1 ≤ k ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 1 ≤ n → ∀ G : Graph n, Simple G → IsEpsFar H G ε →
        c * ε ^ k * (n : ℝ) ^ t ≤ (orderedCopyCount H G : ℝ)

end Boundless.Problems.Curated.OrderedForestPolynomialRemoval
