/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B174ai-AS1467): the Erdős
bipartite `r`-degenerate Turán-exponent conjecture, `ex(n, H) = O_H(n^{2 - 1/r})`, Conjecture 1.1.

Source: Wang and Yang, "..." (arXiv:2607.28295, v2, August 2026), Conjecture 1.1, restating a 1967
conjecture of Erdős: every bipartite `r`-degenerate graph `H` has extremal number
`ex(n, H) = O_H(n^{2 - 1/r})`. This generalises the Kővári-Sós-Turán theorem. It is known when one
bipartition class has maximum degree `≤ r` (Füredi; Alon-Krivelevich-Sudakov) and for certain
Cartesian products of trees; the general upper bound is `O(n^{2 - 1/(4r)})`. The source states the
conjecture "remains open in general even for `r = 2`".

HEADER NOTE — MAY BE DISPROVED: an unrefereed, AI-generated OpenAI release, "Counterexamples to the
Compactness and Degeneracy Conjectures for Extremal Numbers" (Ch. 10 of "Ten Advances in Mathematics
and TCS", ~1 August 2026; listed under MathWorld "Refuted Conjectures" as the Erdős Degeneracy
Conjecture), CLAIMS a fixed connected 2-degenerate bipartite `H` with `ex(n,H) ≥ c·n^{3/2 + ε}`,
disproving the `r = 2` case. A web check (December 2026) found no peer-reviewed or independent
confirmation; the only other artifact is an anonymous, non-refereed GitHub Lean repository making a
similar claim for all `r ≥ 2`. The distinct Erdős-Simonovits *converse* ("`O(n^{3/2})` ⟹
2-degenerate") was refuted earlier by Janzer (arXiv:2109.06110, 2021), which does not bear on this
forward-direction conjecture. The primary source (contemporaneous, August 2026) still states this
conjecture open for `r = 2`, so it is recorded here as OPEN with the counterexample claim pending
review (see the problem's `literature` entry). `Goal` encodes the conjecture as stated (true); if the
OpenAI counterexample is confirmed, `Goal` becomes false.

What `Goal` states: for every `r ≥ 1` and every bipartite `r`-degenerate `H`, there is a constant
`C > 0` with `e(G) ≤ C · n^{2 - 1/r}` for every `H`-free graph `G` on `n` vertices.

Modelling choices and caveats:
* `r`-degeneracy is via an ordering (`Equiv.Perm`) in which each vertex has at most `r` earlier
  neighbours; bipartiteness is a proper 2-colouring; `H`-freeness is absence of an injective
  adjacency-preserving copy; `edgeCount` counts undirected edges. All standard.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.ErdosDegeneracyTuranExponent

/-- `H` on `Fin m` is bipartite: a proper 2-colouring exists. -/
def IsBipartite {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∃ c : Fin m → Bool, ∀ u v : Fin m, H.Adj u v → c u ≠ c v

/-- `H` is `r`-degenerate: some ordering gives each vertex at most `r` earlier neighbours. -/
def IsRDegenerate {m : ℕ} (H : SimpleGraph (Fin m)) (r : ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin m), ∀ i : Fin m,
    letI := Classical.decRel H.Adj
    (Finset.univ.filter fun j : Fin m => j.val < i.val ∧ H.Adj (p j) (p i)).card ≤ r

/-- `G` contains a copy of `H` via an injective adjacency-preserving map. -/
def ContainsCopy {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ u v : Fin m, H.Adj u v → G.Adj (f u) (f v)

/-- Number of undirected edges of `G`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter fun p : Fin n × Fin n => p.1.val < p.2.val ∧ G.Adj p.1 p.2).card

/-- Erdős Conjecture 1.1: `ex(n, H) = O_H(n^{2 - 1/r})` for bipartite `r`-degenerate `H`. -/
def Goal : Prop :=
  ∀ (r m : ℕ), 1 ≤ r → 1 ≤ m →
    ∀ H : SimpleGraph (Fin m), IsBipartite H → IsRDegenerate H r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ), 1 ≤ n →
          ∀ G : SimpleGraph (Fin n), ¬ ContainsCopy G H →
            (edgeCount G : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) - (1 : ℝ) / (r : ℝ))

end Boundless.Problems.Curated.ErdosDegeneracyTuranExponent
