import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase

/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B182ai-AS1523): for every
`r ≥ 3` and `n ≥ (r - 1)^2 + 1`, is there a minimal uncolorable `r`-uniform bi-hypergraph of order
`n`, i.e. is `MUC(n, r)` nonempty?

Source: Meiqiao Zhang, Fengming Dong, Ruixue Zhang, "On the colorability of bi-hypergraphs"
(arXiv:2310.06464v1, 10 Oct 2023), Conjecture 1: "For any n, r ∈ ℕ with r ≥ 3 and n ≥ (r−1)²+1, the
set MUC(n, r) is not empty." The paper proves the conjecture for `r = 3` (MUC(n,3) ≠ ∅ for n ≥ 6);
the cases `r ≥ 4` are left open.

What `Goal` states: for all `r n : ℕ` with `3 ≤ r` and `(r - 1)^2 + 1 ≤ n`, there is a finite family
`E` of `r`-element subsets of `Fin n` (the edge set of an `r`-uniform bi-hypergraph on `n` vertices)
that is a minimal uncolorable bi-hypergraph.

Modelling choices:
* A bi-hypergraph is given by its edge set `E : Finset (Finset (Fin n))` on the `n` vertices `Fin n`.
* `IsBiColorable E`: there is a vertex colouring `c : Fin n → ℕ` such that every edge is neither
  monochromatic nor rainbow — it contains two vertices of equal colour and two of distinct colour.
  (This is the standard "mixed/bi-hypergraph" proper colouring: every edge is both a C-edge and a
  D-edge.)
* `IsMinUncolorable r E`: `E` is `r`-uniform (every edge has `r` vertices), has no isolated vertex
  (every vertex lies in some edge), is not bi-colorable, and is edge-minimal with respect to this
  (deleting any single edge yields a bi-colorable hypergraph).
-/

namespace Boundless.Problems.Curated.MinUncolorableBiHypergraph

/-- A finite `r`-uniform bi-hypergraph `E` on `Fin n` is properly colorable if some vertex
coloring makes every edge neither rainbow nor monochromatic. -/
def IsBiColorable {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Fin n → ℕ,
    ∀ e ∈ E,
      (∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ c u = c v) ∧
      (∃ u ∈ e, ∃ v ∈ e, c u ≠ c v)

/-- `E` is a minimal uncolorable `r`-uniform bi-hypergraph on `Fin n` (with no isolated
vertices). -/
def IsMinUncolorable {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.card = r) ∧
  (∀ v : Fin n, ∃ e ∈ E, v ∈ e) ∧
  ¬ IsBiColorable E ∧
  (∀ e ∈ E, IsBiColorable (E.erase e))

/-- Conjecture 1: for every `r ≥ 3` and `n ≥ (r - 1)^2 + 1`, the set `MUC(n, r)` of minimal
uncolorable `r`-uniform bi-hypergraphs of order `n` is nonempty. -/
def Goal : Prop :=
  ∀ r n : ℕ, 3 ≤ r → (r - 1) ^ 2 + 1 ≤ n →
    ∃ E : Finset (Finset (Fin n)), IsMinUncolorable r E

end Boundless.Problems.Curated.MinUncolorableBiHypergraph
