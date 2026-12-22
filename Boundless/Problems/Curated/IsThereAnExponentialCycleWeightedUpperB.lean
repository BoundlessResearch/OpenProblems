/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B139fm-FM475): the
Srimani–Verstraete–Yang exponential cycle-count upper-bound conjecture for Eulerian orientations of
regular pseudographs.

Source: Srimani, Verstraete and Yang (arXiv:2611.29726, November 2026), Conjecture C. The paper
proves a matching lower bound (Theorem 1.1) and conjectures the companion upper bound, quoting: "The
bound is almost tight for random regular graphs, and we conjecture for each even d ≥ 4 that there
exists a constant c_d > 0 such that ε(G) ≤ exp(c_d λ ℓ(G)) · S_d(n) for every n-vertex d-regular
pseudograph." Here ε(G) is the number of Eulerian orientations of G, S_d(n) the Lieb–Wu–Schrijver
baseline, ℓ(G) a weighted cycle functional, and λ = (d-1) log(1 + 1/(d-1)).

What `Goal` states: for every even `d ≥ 4` there is a constant `c_d > 0` such that every `n`-vertex
`d`-regular pseudograph `G` (with `n ≥ 1`) satisfies
`ε(G) ≤ exp(c_d · (d-1) log(1 + 1/(d-1)) · ℓ(G)) · S_d(n)`.

Modelling choices and CAVEATS (faithful up to constants; see README §6.2.5):
* A pseudograph is an edge-indexed multigraph `RegularPseudograph n d E` (edges `Fin E` with ordered
  endpoints `u, v : Fin E → Fin n`), `d`-regular: each vertex is an endpoint of exactly `d` edge-ends.
  Loops (`u e = v e`) and parallel edges are allowed. An Eulerian orientation (`dir : Fin E → Bool`)
  has equal in- and out-degree at every vertex; a loop contributes to both, so it has two
  orientations, exactly as in the paper.
* CAVEAT 1: the length-2 cycle count `cycleCount G 2 = raw / 2` counts each unordered parallel pair
  twice (the paper uses `C(t,2)` for `t` parallel edges). This rescales `c_d` and is equivalent to
  Conjecture C after absorbing a factor of 2 into the constant.
* CAVEAT 2: the factor `λ = (d-1) log(1 + 1/(d-1))` is the one stated in the abstract; the body
  Conjecture C omits it (writes `exp(c_d ℓ(G))`). The two forms are equivalent, since `λ` depends
  only on `d` and can be absorbed into `c_d`.
* CAVEAT 3: the exact count `ε(G)` and the real-valued cycle functional `ℓ(G)` are defined by
  classical counting; `cycleCount` normalises length-`i` cycles by `2i` for `i ≥ 3`, `2` for `i = 2`
  and `1` for `i = 1`, as in the paper.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Boundless.Problems.Curated.EulerianOrientationCycleCountBound

/-- A finite `n`-vertex `d`-regular pseudograph with edge index set `Fin E` and ordered endpoint
maps `u, v`; `d`-regularity counts each vertex's incidences (loops counted twice). -/
structure RegularPseudograph (n d E : ℕ) where
  u : Fin E → Fin n
  v : Fin E → Fin n
  reg : ∀ x : Fin n,
    (Finset.univ.filter (fun e : Fin E => u e = x)).card +
    (Finset.univ.filter (fun e : Fin E => v e = x)).card = d

/-- An orientation `dir : Fin E → Bool` is Eulerian if every vertex has equal in- and out-degree. -/
def IsEulerianOrientation {n d E : ℕ} (G : RegularPseudograph n d E) (dir : Fin E → Bool) : Prop :=
  ∀ x : Fin n,
    ((Finset.univ.filter (fun e : Fin E => (dir e = true ∧ G.u e = x) ∨ (dir e = false ∧ G.v e = x))).card) =
    ((Finset.univ.filter (fun e : Fin E => (dir e = true ∧ G.v e = x) ∨ (dir e = false ∧ G.u e = x))).card)

/-- The exact count `ε(G)` of Eulerian orientations of `G`. -/
noncomputable def eulerianCount {n d E : ℕ} (G : RegularPseudograph n d E) : ℕ :=
  letI := Classical.decPred (IsEulerianOrientation G)
  (Finset.univ.filter (IsEulerianOrientation G)).card

/-- A closed simple cycle of length `i ≥ 1` in `G`: distinct vertices and distinct edges closing up. -/
def IsSimpleCycle {n d E : ℕ} (G : RegularPseudograph n d E) (i : ℕ)
    (verts : Fin i → Fin n) (edges : Fin i → Fin E) : Prop :=
  Function.Injective verts ∧ Function.Injective edges ∧
  ∀ t : Fin i,
    let nxt : Fin i := ⟨(t.1 + 1) % i, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h; subst h; exact Fin.elim0 t))⟩
    (G.u (edges t) = verts t ∧ G.v (edges t) = verts nxt) ∨
    (G.v (edges t) = verts t ∧ G.u (edges t) = verts nxt)

/-- The count `ℓ_i(G)` of unoriented simple cycles of length `i` (normalised by `2i` for `i ≥ 3`,
`2` for `i = 2`, `1` for `i = 1`). CAVEAT: the `i = 2` normalisation double-counts parallel pairs. -/
noncomputable def cycleCount {n d E : ℕ} (G : RegularPseudograph n d E) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else
    letI := Classical.decPred (fun p : (Fin i → Fin n) × (Fin i → Fin E) => IsSimpleCycle G i p.1 p.2)
    let raw := ((Finset.univ.filter (fun p : (Fin i → Fin n) × (Fin i → Fin E) =>
      IsSimpleCycle G i p.1 p.2)).card : ℝ)
    if i = 1 then raw else if i = 2 then raw / 2 else raw / (2 * (i : ℝ))

/-- The weighted cycle functional `ℓ(G) = ∑_{i=1}^n ℓ_i(G) / (d-1)^i`. -/
noncomputable def weightedCycleSum {n d E : ℕ} (G : RegularPseudograph n d E) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, cycleCount G i / ((d - 1 : ℝ) ^ i)

/-- The Lieb–Wu–Schrijver baseline `S_d(n) = 2^{-dn/2} · C(d, d/2)^n`. -/
noncomputable def schrijverBaseline (d n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (-((d * n : ℝ) / 2))) * ((Nat.choose d (d / 2) : ℝ) ^ n)

/-- **Srimani–Verstraete–Yang Conjecture C** (arXiv:2611.29726): for every even `d ≥ 4` there is a
constant `c_d > 0` with `ε(G) ≤ exp(c_d · (d-1) log(1 + 1/(d-1)) · ℓ(G)) · S_d(n)` for every
`n`-vertex `d`-regular pseudograph `G`. -/
def Goal : Prop :=
  ∀ (d : ℕ), 4 ≤ d → Even d →
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (n E : ℕ), 1 ≤ n →
        ∀ (G : RegularPseudograph n d E),
          (eulerianCount G : ℝ) ≤
            Real.exp (c_d * ((d - 1 : ℝ) * Real.log (1 + 1 / (d - 1 : ℝ))) * weightedCycleSum G) *
              schrijverBaseline d n

end Boundless.Problems.Curated.EulerianOrientationCycleCountBound
