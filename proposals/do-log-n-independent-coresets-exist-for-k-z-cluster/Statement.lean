/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B168db-DB796): do
`log n`-independent coresets exist for `(k, z)`-clustering in every metric space of bounded scatter
dimension?

Source: S. Bhore, A. Gadekar, T. Inamdar et al., "Coresets for Clustering in Metrics of Bounded
Scatter Dimension" (arXiv:2504.06980v3), Section 4.3. The paper records (equivalently) that the
best prior construction "gives coresets of size independent of `log n` in most known metric spaces
of bounded scatter dimension, [but] it is not known to yield such coresets for all metric spaces of
bounded scatter dimension", and that their result "does not answer the open question of [1] in its
entirety". The open question, attributed to [1] (Abbasi et al., who introduced scatter dimension),
asks whether every bounded-scatter-dimension metric admits an `ε`-coreset for `(k, z)`-clustering
whose size is independent of `log n` (and of `n`). The scatter dimension was introduced by Abbasi
et al.

What `Goal` states: for every number of centers `k ≥ 1`, power `z ≥ 1`, accuracy `0 < ε < 1`, and
scatter-dimension bound `λ ≥ 1`, there is a size `S` (depending only on `k, z, ε, λ`) such that for
every finite metric space `M` on `n ≥ 1` points of `(ε, λ)`-scatter dimension at most `λ`, there is
a weighted subset `W` (a coreset) of at most `S` weighted points, with nonnegative weights, that
`ε`-approximates the `(k, z)`-clustering cost of every non-empty center set `C` of at most `k`
points: `(1 − ε)·cost(C) ≤ cost_W(C) ≤ (1 + ε)·cost(C)`.

Modelling choices and caveats:
* The crux is that the coreset size `S` is chosen *before* the metric and, in particular, before
  `n`: `S` is quantified outside `∀ n M`, so it cannot depend on `n` or `log n`. This is exactly
  the content of the open question.
* `(ε, λ)`-scatter dimension (Abbasi et al.): `HasScatterDimAtMost M ε λ` says no
  `ε`-scattered sequence of `ℓ` pairs `(pᵢ, cᵢ)` with `d(pᵢ, cᵢ) ≤ r` and `d(pⱼ, cᵢ) > (1 + ε)·r`
  for all `j < i` has length `ℓ` exceeding `λ`.
* `(k, z)`-clustering cost: for a center set `C`, each point contributes `(min_{c ∈ C} d(x, c))^z`,
  with the power `z` taken as a real exponent (`Real` `rpow` via `^`). The unweighted full cost sums
  over all `n` points; the weighted coreset cost sums `weight · (min distance)^z` over `W`.
* Finite metric spaces carry the usual axioms (nonnegativity, identity of indiscernibles, symmetry,
  triangle inequality). Centers and coreset points are drawn from the ground set `Fin n`.
* The problem is open: the paper proves the `log n`-independent bound for broad subclasses but not
  for all bounded-scatter-dimension metrics. It is distinct from the `k`-median/`k`-means streaming
  lower-bound entry (CS-E-STRM-0016): there is no scatter-dimension coreset entry on the site.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Boundless.Problems.Curated.LogNIndependentCoresetsScatterDim

open scoped BigOperators

/-- A finite metric space on `n ≥ 1` points with all metric axioms. -/
structure FiniteMetric (n : Nat) where
  dist : Fin n → Fin n → Real
  nonneg : ∀ x y, dist x y ≥ 0
  eq_zero_iff : ∀ x y, dist x y = 0 ↔ x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- `(ε, λ)`-scatter dimension bound (Abbasi et al., FOCS 2023): no `ε`-scattered sequence of `ℓ`
pairs `(pᵢ, cᵢ)` with `d(pᵢ, cᵢ) ≤ r` and `d(pⱼ, cᵢ) > (1 + ε)·r` for `j < i` has length
exceeding `lam`. -/
def HasScatterDimAtMost {n : Nat} (M : FiniteMetric n) (eps : Real) (lam : Nat) : Prop :=
  ∀ (L : Nat) (r : Real) (p c : Fin L → Fin n),
    r > 0 →
    (∀ i : Fin L, M.dist (p i) (c i) ≤ r) →
    (∀ i j : Fin L, j.val < i.val → M.dist (p j) (c i) > (1 + eps) * r) →
    L ≤ lam

/-- Minimum distance from point `x` to a non-empty center set `C`, raised to the power `z`. -/
noncomputable def minDistPow {n : Nat} (M : FiniteMetric n) (z : Real) (x : Fin n)
    (C : List (Fin n)) : Real :=
  match C with
  | [] => 0
  | c :: cs =>
      let d := cs.foldl (fun acc y => min acc (M.dist x y)) (M.dist x c)
      d ^ z

/-- Weighted `(k, z)`-clustering cost of center set `C` on weighted subset
`W : List (Fin n × Real)`. -/
noncomputable def weightedKZCost {n : Nat} (M : FiniteMetric n) (z : Real)
    (W : List (Fin n × Real)) (C : List (Fin n)) : Real :=
  W.foldl (fun acc pw => acc + pw.2 * minDistPow M z pw.1 C) 0

/-- Unweighted `(k, z)`-clustering cost of `C` on all points `Fin n`. -/
noncomputable def fullKZCost {n : Nat} (M : FiniteMetric n) (z : Real) (C : List (Fin n)) : Real :=
  (List.finRange n).foldl (fun acc x => acc + minDistPow M z x C) 0

/-- **Open question of Abbasi et al., recorded by Bhore–Gadekar–Inamdar et al.
(arXiv:2504.06980v3, Sec 4.3).** Every finite metric space of scatter dimension at most `λ(ε)`
admits an `ε`-coreset for `(k, z)`-clustering whose size depends only on `k, z, ε, λ` — in
particular, independent of `log n` and of `n`. -/
def Goal : Prop :=
  ∀ (k : Nat) (z eps : Real) (lam : Nat),
    k ≥ 1 → z ≥ 1 → 0 < eps → eps < 1 → lam ≥ 1 →
    ∃ S : Nat,
      ∀ (n : Nat) (M : FiniteMetric n),
        n ≥ 1 → HasScatterDimAtMost M eps lam →
        ∃ W : List (Fin n × Real),
          W.length ≤ S ∧
          (∀ pw ∈ W, pw.2 ≥ 0) ∧
          ∀ C : List (Fin n), C ≠ [] → C.length ≤ k →
            (1 - eps) * fullKZCost M z C ≤ weightedKZCost M z W C ∧
            weightedKZCost M z W C ≤ (1 + eps) * fullKZCost M z C

end Boundless.Problems.Curated.LogNIndependentCoresetsScatterDim
