import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1175: Non-Negativity of Spherical Inner-Product Basis Expectations on Planar Graphs

Source: Chris Jones and Aaron Potechin,
"Almost-Orthogonal Bases for Inner Product Polynomials",
arXiv:2107.00216v2 [math.CO] (Nov 2021), Abstract, Section 3.1, and Lemma 3.17.

Given random unit vectors `x_u` drawn independently and uniformly from the sphere `S^{n-1}`
in `ℝ^n` (`n = dAmb ≥ 1`) and loopless multigraphs `G, H` on a common vertex set `V = Fin k`,
let `p_G` and `p_H` be the spherical harmonic inner-product basis polynomials introduced by
Jones and Potechin. By Lemma 3.14, `𝔼[p_G · p_H] = 0` unless `deg_G(v) = deg_H(v)` for all
`v ∈ V`. Whenever `deg_G(v) = deg_H(v) = d(v)` for all `v`, Lemma 3.17 gives the exact
combinatorial formula
  `𝔼[p_G · p_H] = (∏_v n^{\overline{\overline{-d(v)}}}) · ∑_{M ∈ PM(G ∪ H)} c_M`,
where the prefactor `∏_v n^{\overline{\overline{-d(v)}}} > 0` for all `n ≥ 1`, `PM(G ∪ H)`
is the set of perfect matching collections pairing the `2 d(v)` incident half-edges of `G ∪ H`
at each vertex `v`, and
  `c_M = n^{cycles(M)} · ∏_{v ∈ V} (-2)^{\underline{\underline{g_M(v)}}} / (n + 2 d(v) - 4)^{\underline{\underline{g_M(v)}}}`
with `g_M(v)` counting the `G`-`G` matched pairs at `v` and `x^{\underline{\underline{r}}} = ∏_{i < r} (x - 2i)`.

Jones and Potechin showed that in the spherical setting `𝔼[p_G · p_H]` can be negative on
non-planar graphs (e.g., `K_5 = C_5 ∪ C_5` gives `-8(n-1)(n-2)(n-4) / (n^8 (n+2)^4) < 0` for
`n ≥ 5`), and conjectured that whenever the underlying union graph `G ∪ H` is planar,
`𝔼[p_G · p_H] ≥ 0`.
-/

namespace DriveCurated.Batch229.TC1175

/-- A finite loopless multigraph on `Fin k` specified by an indexed family of edges. -/
structure LooplessMultigraph (k : ℕ) where
  numEdges : ℕ
  ends : Fin numEdges → Fin k × Fin k
  loopless : ∀ e : Fin numEdges, (ends e).1 ≠ (ends e).2

/-- Degree of vertex `v` in a loopless multigraph `G`. -/
def deg {k : ℕ} (G : LooplessMultigraph k) (v : Fin k) : ℕ :=
  (Finset.univ.filter fun e : Fin G.numEdges => (G.ends e).1 = v).card +
  (Finset.univ.filter fun e : Fin G.numEdges => (G.ends e).2 = v).card

/-- Underlying simple graph of the union `G ∪ H`. -/
def unionSimpleGraph {k : ℕ} (G H : LooplessMultigraph k) : SimpleGraph (Fin k) where
  Adj u v :=
    u ≠ v ∧
    ((∃ e : Fin G.numEdges, G.ends e = (u, v) ∨ G.ends e = (v, u)) ∨
     (∃ e : Fin H.numEdges, H.ends e = (u, v) ∨ H.ends e = (v, u)))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨e, he | he⟩ | ⟨e, he | he⟩
    · exact Or.inl ⟨e, Or.inr he⟩
    · exact Or.inl ⟨e, Or.inl he⟩
    · exact Or.inr ⟨e, Or.inr he⟩
    · exact Or.inr ⟨e, Or.inl he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Exact Planarity via Fáry Straight-Line Drawings in `ℚ²` -/

/-- Affine combination `(1 - t) p + t q` in `ℚ²`. -/
def segPt (p q : ℚ × ℚ) (t : ℚ) : ℚ × ℚ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

/-- Point `r` lies on the closed line segment `[p, q]` in `ℚ²`. -/
def OnClosedSeg (p q r : ℚ × ℚ) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ segPt p q t = r

/-- Closed segments `[p, q]` and `[r, s]` share a point in `ℚ²`. -/
def SegsIntersect (p q r s : ℚ × ℚ) : Prop :=
  ∃ a b : ℚ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ segPt p q a = segPt r s b

/-- By Fáry's Theorem, a finite simple graph on `Fin k` is planar iff it has an injective
    straight-line drawing `pos : Fin k → ℚ × ℚ` with no vertex lying on a non-incident edge
    segment and no two vertex-disjoint edge segments intersecting. -/
def IsPlanar {k : ℕ} (Γ : SimpleGraph (Fin k)) : Prop :=
  ∃ pos : Fin k → ℚ × ℚ,
    Function.Injective pos ∧
    (∀ u v w : Fin k, Γ.Adj u v → w ≠ u → w ≠ v →
      ¬ OnClosedSeg (pos u) (pos v) (pos w)) ∧
    (∀ u v w z : Fin k, Γ.Adj u v → Γ.Adj w z →
      u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      ¬ SegsIntersect (pos u) (pos v) (pos w) (pos z))

/-! ### Exact Lemma 3.17 Combinatorial Sum over Perfect Matching Collections -/

/-- Half-edges (darts) of the union multigraph `G ∪ H`: `Sum.inl` labels `G`-edges,
    `Sum.inr` labels `H`-edges, and `Bool` selects the first (`false`) or second (`true`)
    endpoint of each edge. -/
abbrev Dart {k : ℕ} (G H : LooplessMultigraph k) :=
  (Fin G.numEdges ⊕ Fin H.numEdges) × Bool

/-- Incident vertex of a dart in `G ∪ H`. -/
def dartVertex {k : ℕ} (G H : LooplessMultigraph k) : Dart G H → Fin k
  | (Sum.inl e, false) => (G.ends e).1
  | (Sum.inl e, true) => (G.ends e).2
  | (Sum.inr e, false) => (H.ends e).1
  | (Sum.inr e, true) => (H.ends e).2

/-- Whether a dart belongs to `G` (`true`) or `H` (`false`). -/
def isGDart {k : ℕ} {G H : LooplessMultigraph k} : Dart G H → Bool
  | (Sum.inl _, _) => true
  | (Sum.inr _, _) => false

/-- Fixed-point-free edge involution swapping the two half-edges of each edge in `G ∪ H`. -/
def edgeInv {k : ℕ} {G H : LooplessMultigraph k} : Dart G H → Dart G H
  | (e, b) => (e, !b)

/-- A perfect matching collection `M ∈ PM(G ∪ H)` is a fixed-point-free involution on
    `Dart G H` pairing darts incident to the same vertex. -/
def PerfMatchColl {k : ℕ} (G H : LooplessMultigraph k) :=
  { f : Dart G H → Dart G H //
    (∀ d, f (f d) = d) ∧ (∀ d, f d ≠ d) ∧ (∀ d, dartVertex G H (f d) = dartVertex G H d) }

noncomputable instance instFintypePerfMatchColl {k : ℕ} (G H : LooplessMultigraph k) :
    Fintype (PerfMatchColl G H) := by
  classical
  unfold PerfMatchColl
  infer_instance

/-- One-step adjacency relation on darts generated by `edgeInv` and matching `M`. -/
def CycleStep {k : ℕ} {G H : LooplessMultigraph k} (M : PerfMatchColl G H)
    (d₁ d₂ : Dart G H) : Prop :=
  d₂ = edgeInv d₁ ∨ d₂ = M.1 d₁

/-- Number of alternating cycles formed by `edgeInv` and `M` on `G ∪ H`. -/
noncomputable def numCycles {k : ℕ} {G H : LooplessMultigraph k} (M : PerfMatchColl G H) : ℕ :=
  Nat.card (Quot (Relation.EqvGen (CycleStep M)))

/-- Number `g_M(v)` of unordered `G`-`G` matched pairs at vertex `v` in `M`. -/
def gPairs {k : ℕ} (G H : LooplessMultigraph k) (M : PerfMatchColl G H) (v : Fin k) : ℕ :=
  (Finset.univ.filter fun d : Dart G H =>
    dartVertex G H d = v ∧ isGDart d = true ∧ isGDart (M.1 d) = true).card / 2

/-- Double falling factorial `x^{\underline{\underline{r}}} = ∏_{i < r} (x - 2i)`. -/
def fall2 (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => (x - 2 * (r : ℚ)) * fall2 x r

/-- Exact rescaled spherical inner-product expectation from Lemma 3.17 of `arXiv:2107.00216v2`,
    omitting only the strictly positive prefactor `∏_v dAmb^{\overline{\overline{-d(v)}}}`. -/
noncomputable def sphInnerProdSum {k : ℕ} (G H : LooplessMultigraph k) (dAmb : ℕ) : ℚ :=
  ∑ M : PerfMatchColl G H,
    ((dAmb : ℚ) ^ numCycles M) *
    ∏ v : Fin k,
      fall2 (-2) (gPairs G H M v) /
      fall2 ((dAmb : ℚ) + 2 * (deg G v : ℚ) - 4) (gPairs G H M v)

/-- **Open Problem TC1175** (Jones & Potechin `arXiv:2107.00216v2`, Abstract & Section 3.1):
    For any loopless multigraphs `G, H` on `Fin k` with matching vertex degrees
    (`∀ v, deg G v = deg H v`) whose union `G ∪ H` is planar, and any ambient dimension
    `dAmb ≥ 1`, the spherical inner-product basis expectation `𝔼[p_G · p_H]` is non-negative. -/
def SphericalPlanarInnerProductNonNeg : Prop :=
  ∀ (k dAmb : ℕ) (G H : LooplessMultigraph k),
    1 ≤ dAmb →
    (∀ v : Fin k, deg G v = deg H v) →
    IsPlanar (unionSimpleGraph G H) →
    0 ≤ sphInnerProdSum G H dAmb

/-- Sanity check 1: The empty multigraph on `Fin k` has planar union (`IsPlanar ⊥`) via
    placing vertices on the parabola `(i, i^2)`. -/
theorem sanity_empty_union_planar (k : ℕ) :
    IsPlanar (⊥ : SimpleGraph (Fin k)) := by
  refine ⟨fun i => ((i.val : ℚ), ((i.val : ℚ) ^ 2)), ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : (i.val : ℚ) = (j.val : ℚ) := congrArg Prod.fst hij
    exact Fin.ext (by exact_mod_cast h1)
  · intro _ _ _ hadj
    exact False.elim hadj
  · intro _ _ _ _ hadj
    exact False.elim hadj

/-- Sanity check 2: `fall2 (-2) 1 / fall2 (n + 2*2 - 4) 1 = -2 / n`, matching Appendix C's
    vertex factor for a `G`-`G` pair at a degree-2 vertex. -/
theorem sanity_fall2_deg2 (n : ℚ) :
    fall2 (-2) 1 / fall2 (n + 2 * 2 - 4) 1 = -2 / n := by
  simp only [fall2, Nat.cast_zero, mul_zero, sub_zero, mul_one]
  congr 1
  ring

end DriveCurated.Batch229.TC1175
