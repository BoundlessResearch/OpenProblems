/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B148ai-AS1229): in a planar
metric graph, is there a contraction onto every loop of a shortest homology basis?

Source: Ž. Virk, "Contractions in persistence and metric graphs", Bull. Malays. Math. Sci. Soc.
(2022), arXiv:2201.11478, Conjecture 5.6: "Suppose X is a planar metric graph and α ⊂ X is a
simple closed loop such that [α] is a member of a shortest homology basis of H_1(X, G). We
conjecture that then there exists a contraction X → α." A contraction is a 1-Lipschitz retraction;
a metric graph is a geodesic space homeomorphic to a finite 1-dimensional simplicial complex.
Virk proves the case of a shortest loop (Theorem 5.7); his Example 5.4 shows that membership in a
shortest basis is not enough for non-planar graphs.

What `Goal` states: for every coefficient field `K`, every connected finite graph drawn in the
plane with non-crossing edge arcs and positive edge lengths, with its intrinsic (shortest-walk)
metric, every minimum-total-length basis `B` of the cycle space `H_1(G; K) = ker ∂₁ ⊆ K^E`, and
every member `B k`, there is a map from the graph onto the union of the edges in the support of
`B k` that fixes that union pointwise and is 1-Lipschitz for the intrinsic metric.

Modelling choices:
* Coefficients: `Goal` quantifies over all fields `K` (covering `ℤ₂`, `ℚ`, `ℝ`, `𝔽_p`; minimum
  cycle bases genuinely depend on the field). Virk writes a general group `G`; a basis of
  `H_1(X; G)` only makes sense for free modules, and the field case is the natural reading.
  Non-field rings such as `ℤ` are not covered.
* Length of a cycle = total length of its support. Every member of a minimum-total-length basis
  is a nonzero multiple of a signed circuit vector (otherwise a strictly shorter circuit inside its
  support could replace it), so its support is a simple closed loop `α`, and minimum-total-length
  bases are exactly the shortest homology bases (by the matroid property they are also the
  lexicographically shortest ones used by Virk).
* The planar metric graph is given combinatorially (vertices, oriented edges without self-loops,
  positive lengths; parallel edges allowed) together with a planar drawing: injective continuous
  arcs `[0, len e] → ℝ²` meeting only at common endpoints. The metric is intrinsic: the length of
  a walk is the sum of parameter lengths of its edge pieces, unrelated to Euclidean length in the
  drawing. Every finite planar metric graph has such a description (subdivide loops).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace Boundless.Problems.Curated.VirkPlanarGraphContraction

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A finite metric graph with a planar drawing: edge `e` is an injective arc of parameter length
`len e` from `vPos (src e)` to `vPos (dst e)`; distinct arcs meet only at common endpoints. -/
structure PlanarMetricGraph where
  numVerts : ℕ
  numEdges : ℕ
  src : Fin numEdges → Fin numVerts
  dst : Fin numEdges → Fin numVerts
  noLoop : ∀ e, src e ≠ dst e
  len : Fin numEdges → ℝ
  len_pos : ∀ e, 0 < len e
  vPos : Fin numVerts → Plane
  vPos_inj : Function.Injective vPos
  arc : Fin numEdges → ℝ → Plane
  arc_cont : ∀ e, ContinuousOn (arc e) (Set.Icc 0 (len e))
  arc_start : ∀ e, arc e 0 = vPos (src e)
  arc_end : ∀ e, arc e (len e) = vPos (dst e)
  arc_inj : ∀ e, Set.InjOn (arc e) (Set.Icc 0 (len e))
  disjoint : ∀ (e₁ e₂ : Fin numEdges) (t₁ t₂ : ℝ), e₁ ≠ e₂ →
    t₁ ∈ Set.Ioo 0 (len e₁) → t₂ ∈ Set.Icc 0 (len e₂) → arc e₁ t₁ ≠ arc e₂ t₂

namespace PlanarMetricGraph

variable (G : PlanarMetricGraph)

/-- The points of the graph (the union of the arcs). -/
def Point : Type :=
  { p : Plane // ∃ e : Fin G.numEdges, ∃ t ∈ Set.Icc 0 (G.len e), G.arc e t = p }

/-- A piece of edge `edge` traversed from parameter `t₀` to parameter `t₁`. -/
structure Piece where
  edge : Fin G.numEdges
  t₀ : ℝ
  t₁ : ℝ
  ht₀ : t₀ ∈ Set.Icc 0 (G.len edge)
  ht₁ : t₁ ∈ Set.Icc 0 (G.len edge)

/-- A walk in the graph from `p` to `q`, as a sequence of edge pieces. -/
inductive Walk : Plane → Plane → Type
  | nil (p : Plane) : Walk p p
  | cons {p q : Plane} (s : G.Piece) (start : G.arc s.edge s.t₀ = p)
      (rest : Walk (G.arc s.edge s.t₁) q) : Walk p q

/-- Intrinsic length of a walk. -/
def Walk.length {G : PlanarMetricGraph} {p q : Plane} : G.Walk p q → ℝ
  | .nil _ => 0
  | .cons s _ rest => |s.t₁ - s.t₀| + rest.length

/-- Any two points are joined by a walk. -/
def Connected : Prop := ∀ p q : G.Point, Nonempty (G.Walk p.1 q.1)

/-- The intrinsic (shortest-walk) metric. -/
noncomputable def dist (p q : G.Point) : ℝ :=
  sInf { L : ℝ | ∃ w : G.Walk p.1 q.1, w.length = L }

/-- Signed incidence: `+1` at the head of `e`, `-1` at its tail. -/
def incidence (K : Type) [Field K] (v : Fin G.numVerts) (e : Fin G.numEdges) : K :=
  (if G.dst e = v then 1 else 0) - (if G.src e = v then 1 else 0)

/-- The cycle space `H_1(G; K) = ker ∂₁` inside `K^E`. -/
def cycleSpace (K : Type) [Field K] : Submodule K (Fin G.numEdges → K) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.of (G.incidence K)))

open Classical in
/-- Length of a chain: total length of the edges in its support. -/
noncomputable def chainLength {K : Type} [Field K] (c : Fin G.numEdges → K) : ℝ :=
  ∑ e : Fin G.numEdges, if c e ≠ 0 then G.len e else 0

/-- The points on the edges of the support of `c`. -/
def supportSet {K : Type} [Field K] (c : Fin G.numEdges → K) : Set G.Point :=
  { p | ∃ e : Fin G.numEdges, c e ≠ 0 ∧ ∃ t ∈ Set.Icc 0 (G.len e), G.arc e t = p.1 }

/-- `B` is a basis of `H_1(G; K)` of minimum total length. -/
def IsShortestBasis {K : Type} [Field K] {r : ℕ} (B : Fin r → G.cycleSpace K) : Prop :=
  LinearIndependent K B ∧ Submodule.span K (Set.range B) = ⊤ ∧
    ∀ B' : Fin r → G.cycleSpace K, LinearIndependent K B' →
      Submodule.span K (Set.range B') = ⊤ →
      ∑ k, G.chainLength (B k).1 ≤ ∑ k, G.chainLength (B' k).1

end PlanarMetricGraph

open PlanarMetricGraph

/-- Virk's Conjecture 5.6, over every coefficient field. -/
def Goal : Prop :=
  ∀ (K : Type) [Field K] (G : PlanarMetricGraph), G.Connected →
    ∀ (r : ℕ) (B : Fin r → G.cycleSpace K), G.IsShortestBasis B →
      ∀ k : Fin r, ∃ f : G.Point → G.Point,
        (∀ p, f p ∈ G.supportSet (B k).1) ∧
        (∀ p ∈ G.supportSet (B k).1, f p = p) ∧
        ∀ p q, G.dist (f p) (f q) ≤ G.dist p q

end Boundless.Problems.Curated.VirkPlanarGraphContraction
