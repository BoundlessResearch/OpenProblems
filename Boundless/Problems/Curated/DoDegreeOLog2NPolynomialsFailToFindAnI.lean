/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B169db-TC934):
Low-degree polynomial failure threshold for finding large independent sets in `G(n, 1/2)`:
no degree `o((log n)^2)` polynomial algorithm finds an independent set of size `0.9 log₂ n`.

Source: D. Gamarnik, E. C. Kızıldağ and L. Warnke, "Optimal Hardness of Online Algorithms
for Large Independent Sets" (arXiv:2504.11450v2), Conjecture 1.1. In the dense random graph
`G(n, 1/2)` the largest independent set has size about `2 log₂ n`, while the greedy algorithm
reaches about `log₂ n`. The paper PROVES hardness only for a broad class of online algorithms;
the low-degree-polynomial statement below is left as an OPEN conjecture (Conjecture 1.1, an AIM
low-degree-workshop conjecture), targeting a size `0.9 log₂ n` that is strictly below even the
greedy threshold `log₂ n`.

What `Goal` states: for every degree schedule `D : ℕ → ℕ` with `D n = o((log n)^2)`, for all
sufficiently large `n`, every degree-`D n` multilinear polynomial algorithm `P` (one multilinear
polynomial per vertex in the edge-indicator variables) fails, on a strict majority of the
`2^(n(n-1)/2)` graphs on `Fin n`, to output an independent set of size at least `0.9 log₂ n`.
"Succeeds on `G`" means the rounded vertex set `{v | P(G)_v ≥ 1/2}` is both independent and of
size at least `0.9 log₂ n`; "fails on a strict majority" is encoded as `2 * goodCount <
allGraphs.length`, i.e. the success probability under uniform `G(n, 1/2)` is below `1/2`.

Modelling choices (every one documented, per the standard):
* Edge-indicator polynomials: `P` gives, per vertex, a finite list of monomials `(coeff, edges)`
  of degree at most `D n` over the `{0,1}` edge indicators; `P.eval G v` sums the monomials whose
  edges are all present in `G`. This is one standard encoding of a degree-`D` multilinear
  polynomial in the `n(n-1)/2` edge variables.
* Rounding at threshold `1/2`: the polynomial's output is turned into a vertex set by the rule
  `{v | P(G)_v ≥ 1/2}`. Per-vertex threshold-`1/2` rounding is ONE modelling choice; the source
  conjecture speaks of a low-degree algorithm "finding" the set and does not fix the rounding rule.
* Probability as counts: `allGraphs` is required to enumerate every graph on `Fin n` exactly once
  (`Nodup` and surjective), so uniform `G(n, 1/2)` probability is a count, and success probability
  below `1/2` is `2 * goodCount < allGraphs.length`.
* STRENGTH: `Goal` asserts failure for ALL sufficiently large `n` (`∃ N₀, ∀ n ≥ N₀`), which is
  slightly STRONGER than the conjecture's "for infinitely many `n`". The direction `log₂ n` is
  `Real.log n / Real.log 2`; `(log n)^2` is the squared natural logarithm.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Boundless.Problems.Curated.LowDegreePolynomialIndependentSet

open Classical

/-- Simple undirected graph on `Fin n` represented by a Boolean adjacency matrix. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- `S : Finset (Fin n)` is an independent set in `G`: no two of its vertices are adjacent. -/
def IsIndepSet {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = false

/-- A degree-`D` multilinear polynomial in the `n(n-1)/2` edge-indicator `{0,1}` variables,
    represented per vertex as a finite list of monomials `(coeff, list of edges)` of size `≤ D`. -/
structure EdgePoly (n D : Nat) where
  monos : Fin n → List (Real × List (Fin n × Fin n))
  degBound : ∀ v : Fin n, ∀ m ∈ monos v, m.2.length ≤ D

/-- Evaluate the polynomial at vertex `v` on graph `G`: sum the monomials all of whose edges are
    present in `G` (each edge indicator is `1` if the edge is present, else `0`). -/
def EdgePoly.eval {n D : Nat} (P : EdgePoly n D) (G : Graph n) (v : Fin n) : Real :=
  (P.monos v).foldl (fun acc m =>
    let prodVal : Real := if m.2.all (fun e => G.adj e.1 e.2) then 1 else 0
    acc + m.1 * prodVal) 0

/-- The vertex set selected by `P` on `G` via per-vertex threshold-`1/2` rounding:
    `{ v | P(G)_v ≥ 1/2 }`. -/
noncomputable def EdgePoly.selected {n D : Nat} (P : EdgePoly n D) (G : Graph n) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun v => P.eval G v ≥ (1 : Real) / 2)

/--
**Gamarnik–Kızıldağ–Warnke, arXiv:2504.11450v2, Conjecture 1.1 (open):**
On `G(n, 1/2)`, no degree `D(n) = o((log n)^2)` polynomial algorithm outputs (with probability at
least `1/2` over uniform `G(n, 1/2)`) an independent set of size at least `0.9 log₂ n`.

Encoded as: for every degree schedule `D` that is `o((log n)^2)`, for all large `n`, for every
degree-`D n` polynomial `P` and every duplicate-free enumeration `allGraphs` of all graphs on
`Fin n`, strictly fewer than half of the graphs are "good" (independent set of size `≥ 0.9 log₂ n`
after threshold-`1/2` rounding). Stated for all large `n`, slightly stronger than the source's
"infinitely many `n`".
-/
def Goal : Prop :=
  ∀ (D : Nat → Nat),
    (∀ eps : Real, eps > 0 → ∃ N : Nat, ∀ n ≥ N, (D n : Real) ≤ eps * (Real.log (n : Real)) ^ 2) →
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      ∀ (P : EdgePoly n (D n)) (allGraphs : List (Graph n)),
        allGraphs.Nodup →
        (∀ G : Graph n, G ∈ allGraphs) →
        let goodCount := (allGraphs.filter (fun G =>
          decide (IsIndepSet G (P.selected G)) &&
          decide (((P.selected G).card : Real) ≥ (9 : Real) / 10 * (Real.log (n : Real) / Real.log 2)))).length
        2 * goodCount < allGraphs.length

end Boundless.Problems.Curated.LowDegreePolynomialIndependentSet
