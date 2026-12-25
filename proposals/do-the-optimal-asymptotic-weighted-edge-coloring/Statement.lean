/-
Boundless Curated CS-F-GRPH-0598 (literature; Curated Formal Open Problems (Drive), B162db-TC906):
do the optimal asymptotic weighted edge-coloring coefficients for general and bipartite multigraphs
coincide?

Question: let `c_bip` (resp. `c_gen`) be the least constant such that every bipartite (resp. every
loopless) weighted multigraph `G` with all edge weights in `(0, 1]` admits a proper weighted edge
coloring using `(c + o(1)) · bp(G)` colors, where `bp(G)` is the local bin-packing lower bound. Is
`c_gen = c_bip`?

Source: Rishikesh Gajjala and Arindam Khan, "Asymptotically Optimal Weighted Edge Colorings via
Local Bin Packing", arXiv:2611.03190 (2 Nov 2026), Section 6.2. They pose, verbatim: "It remains an
open question whether the optimal asymptotic coefficients for bipartite and general multigraphs
coincide, i.e., whether c_gen = c_bip." They derive the bounds `1 ≤ c_gen / c_bip ≤ 3/2`.

What `Goal` states: for every `α ≥ 1`, `α` is an asymptotic upper bound for the bipartite class iff
it is one for the general loopless class, i.e. the two asymptotically-valid-coefficient sets
coincide — equivalently their infima `c_bip` and `c_gen` agree.

Formalisation choices / caveats:
* A weighted multigraph has `n ≥ 2` vertices, `m` edges (as endpoint maps `u, v : Fin m → Fin n`
  with `u e ≠ v e`), and weights `wt e ∈ (0, 1]`.
* `BinPackAtMost G B`: for every vertex `x`, the edges at `x` can be packed into `B` bins each of
  total weight `≤ 1` (the local bin-packing bound `bp(G) ≤ B`). `Colorable G k`: a `k`-coloring in
  which, at every vertex, each color class has total incident weight `≤ 1` (a proper weighted
  `k`-edge-coloring).
* `IsAsympBipBound α` / `IsAsympGenBound α`: for every `ε > 0` there is `B0` such that every graph
  (bipartite, resp. arbitrary loopless) with `bp(G) ≤ B` and `B ≥ B0` is `k`-colorable for some
  `k ≤ (α + ε)·B`. `Goal` asks these two predicates to be equivalent on `α ≥ 1`. Since each is
  downward-closed in nothing but defines exactly the valid coefficients, equivalence of the
  predicates for all `α ≥ 1` is equivalent to the equality of the optimal coefficients `c_gen = c_bip`.
* Distinct from site entry CS-B-NET-0079, which — from the SAME paper — states the Chung–Ross exact
  conjecture `χ'_w(G) ≤ 2·bp(G) − 1` for bipartite multigraphs. That is an exact (non-asymptotic)
  conjecture; this record is the asymptotic-coefficient equality and is a different question.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.WeightedEdgeColoringCoeffGenEqBip

/-- A finite loopless weighted multigraph on `n ≥ 2` vertices with `m` edges of weight in `(0, 1]`. -/
structure WeightedMultigraph where
  n : Nat
  hN : 2 ≤ n
  m : Nat
  u : Fin m → Fin n
  v : Fin m → Fin n
  hNoLoop : ∀ e, u e ≠ v e
  wt : Fin m → Real
  hWtPos : ∀ e, 0 < wt e
  hWtLeOne : ∀ e, wt e ≤ 1

/-- `G` is bipartite if its vertices have a 2-coloring with no monochromatic edge. -/
def WeightedMultigraph.IsBipartite (G : WeightedMultigraph) : Prop :=
  ∃ side : Fin G.n → Bool, ∀ e : Fin G.m, side (G.u e) ≠ side (G.v e)

/-- Local bin-packing bound `bp(G) ≤ B`: the edges at each vertex pack into `B` unit bins. -/
def WeightedMultigraph.BinPackAtMost (G : WeightedMultigraph) (B : Nat) : Prop :=
  ∀ x : Fin G.n, ∃ bin : Fin G.m → Fin B,
    ∀ b : Fin B,
      (Finset.univ.filter (fun e : Fin G.m => (G.u e = x ∨ G.v e = x) ∧ bin e = b)).sum G.wt ≤ 1

/-- Proper weighted `k`-edge-coloring of `G`. -/
def WeightedMultigraph.Colorable (G : WeightedMultigraph) (k : Nat) : Prop :=
  ∃ col : Fin G.m → Fin k,
    ∀ (x : Fin G.n) (c : Fin k),
      (Finset.univ.filter (fun e : Fin G.m => (G.u e = x ∨ G.v e = x) ∧ col e = c)).sum G.wt ≤ 1

/-- `α` is an asymptotic upper bound on `χ'_w(G) / bp(G)` over bipartite multigraphs. -/
def IsAsympBipBound (alpha : Real) : Prop :=
  ∀ eps : Real, 0 < eps →
    ∃ B0 : Nat, ∀ (G : WeightedMultigraph) (B : Nat),
      G.IsBipartite → B0 ≤ B → 1 ≤ B →
      G.BinPackAtMost B →
      ∃ k : Nat, (k : Real) ≤ (alpha + eps) * (B : Real) ∧ G.Colorable k

/-- `α` is an asymptotic upper bound on `χ'_w(G) / bp(G)` over all loopless multigraphs. -/
def IsAsympGenBound (alpha : Real) : Prop :=
  ∀ eps : Real, 0 < eps →
    ∃ B0 : Nat, ∀ (G : WeightedMultigraph) (B : Nat),
      B0 ≤ B → 1 ≤ B →
      G.BinPackAtMost B →
      ∃ k : Nat, (k : Real) ≤ (alpha + eps) * (B : Real) ∧ G.Colorable k

/--
**CS-F-GRPH-0598 (arXiv:2611.03190, Section 6.2).**
Do the optimal asymptotic weighted edge-coloring coefficients for general loopless multigraphs and
for bipartite multigraphs coincide (`c_gen = c_bip`), i.e. is every asymptotic upper bound `α ≥ 1`
valid for bipartite multigraphs also valid for all loopless multigraphs (and conversely)?
-/
def Goal : Prop :=
  ∀ alpha : Real, 1 ≤ alpha → (IsAsympBipBound alpha ↔ IsAsympGenBound alpha)

end Boundless.Problems.Curated.WeightedEdgeColoringCoeffGenEqBip
