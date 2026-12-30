import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1198: Multiple-Linking Conway–Gordon–Sachs Conjecture for Spatial Graphs

Primary source:
  E. Alkin, Yu. Khromin, and A. Skopenkov,
  "Linking invariants of spatial graphs",
  arXiv:2608.15860v1 [math.GT] (August 16, 2026),
  Sections 3, 4 (Conjecture 4.5, `t:div3mp`), and 8 (`rem:def-emb`, `r:emvsdi`).
  URL: https://arxiv.org/abs/2608.15860

Verbatim open quote (arXiv:2608.15860v1, Section 4, Conjecture 4.5):
  "For any graph K there is an embedding K → ℝ³ such that for any three pairwise
   disjoint cycles of length 3, the greatest common divisor of their pairwise
   linking numbers is 1."

Formalization notes:
  - Re-formalized faithfully against arXiv:2608.15860v1 (§3, §4, §8 `rem:def-emb`),
    eliminating the unconstrained free-field `SpatialEmbeddingTheory` interface in Batch 235
    `Domain6_TheoryCS.lean` (which made the statement trivially true or false depending on
    choice of `Embedding` and `lk`).
  - Represents piecewise-linear spatial embeddings `K → ℝ³` (`GenericSpatialEmbedding`) in
    generic XY-projection position (every graph and bend vertex projects to a distinct XY
    point not on any non-incident projected segment, no two projected segments overlap
    collinearly, no three segments meet at a point, and at every XY crossing the two
    segments have distinct `z`-heights, ensuring 3D disjointness and well-defined over/under
    crossings). Since any PL embedding in `ℝ³` can be perturbed arbitrarily slightly into
    generic XY position without changing linking numbers, this matches `rem:def-emb` and
    `r:emvsdi` identically.
  - Computes the exact signed integer linking number `linkNum` via projected crossing signs
    (`orientDet`) where the first cycle passes above the second (`arXiv:2608.15860v1`, §3).
  - Sanity theorem constructs an explicit 6-vertex straight-line Hopf link embedding of
    `K₃ ⊔ K₃` in `ℝ³`, proves it satisfies every `GenericSpatialEmbedding` invariant, and
    verifies `linkNum = 1`.
-/

namespace DriveCurated.Batch235.TC1198

open Classical

/-! ### 3D Piecewise-Linear Geometry, Generic Projections, and Linking Numbers -/

/-- A point in `ℝ³`. -/
abbrev Pt3 : Type := ℝ × ℝ × ℝ

/-- Orthogonal projection `(x, y, z) ↦ (x, y)` onto the plane. -/
def proj2 (p : Pt3) : ℝ × ℝ :=
  (p.1, p.2.1)

/-- Vertical `z`-coordinate of a 3D point. -/
def zCoord (p : Pt3) : ℝ :=
  p.2.2

/-- Point at parameter `t ∈ [0, 1]` on the 2D segment from `A` to `B`. -/
def segPoint2 (A B : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2)

/-- Vertical height at parameter `t ∈ [0, 1]` on the 3D segment from `p` to `q`. -/
def zOnSeg (p q : Pt3) (t : ℝ) : ℝ :=
  (1 - t) * zCoord p + t * zCoord q

/-- 2D orientation determinant `det(B - A, C - A)`. Negative iff `(A, B, C)` is clockwise. -/
def orientDet (A B C : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- Denominator `det(B - A, D - C)` for the intersection of lines `AB` and `CD`. -/
def crossDenom (A B C D : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1)

/-- Numerator for `t₁` in `segPoint2 A B t₁ = segPoint2 C D t₂`. -/
def crossNum1 (A _B C D : ℝ × ℝ) : ℝ :=
  (C.1 - A.1) * (D.2 - C.2) - (C.2 - A.2) * (D.1 - C.1)

/-- Numerator for `t₂` in `segPoint2 A B t₁ = segPoint2 C D t₂`. -/
def crossNum2 (A B C _D : ℝ × ℝ) : ℝ :=
  (B.1 - A.1) * (A.2 - C.2) - (B.2 - A.2) * (A.1 - C.1)

/-- Parameter `t₁` along `(A, B)` at the intersection of lines `AB` and `CD`. -/
noncomputable def crossT1 (A B C D : ℝ × ℝ) : ℝ :=
  crossNum1 A B C D / crossDenom A B C D

/-- Parameter `t₂` along `(C, D)` at the intersection of lines `AB` and `CD`. -/
noncomputable def crossT2 (A B C D : ℝ × ℝ) : ℝ :=
  crossNum2 A B C D / crossDenom A B C D

/-- Transverse interior intersection of open 2D segments `(A, B)` and `(C, D)`. -/
noncomputable def SegCross2D (A B C D : ℝ × ℝ) : Prop :=
  crossDenom A B C D ≠ 0 ∧
  0 < crossT1 A B C D ∧ crossT1 A B C D < 1 ∧
  0 < crossT2 A B C D ∧ crossT2 A B C D < 1

/-- Exact linking-number sign contribution (`arXiv:2608.15860v1`, §3) of directed segment `s₁`
    passing strictly above directed segment `s₂` at a transverse XY crossing. -/
noncomputable def segLinkContrib (s₁ s₂ : Pt3 × Pt3) : Int :=
  if SegCross2D (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2) ∧
     zOnSeg s₂.1 s₂.2 (crossT2 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)) <
       zOnSeg s₁.1 s₁.2 (crossT1 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)) then
    if orientDet (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) < 0 then 1 else -1
  else 0

/-! ### Simple Graphs, Triangles, and Generic PL Spatial Embeddings -/

/-- A finite undirected simple graph on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- A 3-cycle (triangle) `(a, b, c)` in `G`. -/
structure Triangle {n : Nat} (G : SimpleGraph n) where
  a : Fin n
  b : Fin n
  c : Fin n
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a
  eab : G.adj a b = true
  ebc : G.adj b c = true
  eca : G.adj c a = true

/-- Two triangles are vertex-disjoint. -/
def DisjointTriangles {n : Nat} {G : SimpleGraph n} (T₁ T₂ : Triangle G) : Prop :=
  T₁.a ≠ T₂.a ∧ T₁.a ≠ T₂.b ∧ T₁.a ≠ T₂.c ∧
  T₁.b ≠ T₂.a ∧ T₁.b ≠ T₂.b ∧ T₁.b ≠ T₂.c ∧
  T₁.c ≠ T₂.a ∧ T₁.c ≠ T₂.b ∧ T₁.c ≠ T₂.c

/-- Ordered list of undirected edges `(u, v)` (`u < v`) of `G`. -/
def allEdges {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val) && G.adj u v).map fun v => (u, v)

/-- Polygonal vertex chain `p :: mid ++ [q]` representing an edge. -/
def chainPts (p q : Pt3) (mid : List Pt3) : List Pt3 :=
  p :: mid ++ [q]

/-- Consecutive directed segments along a vertex chain. -/
def chainSegs : List Pt3 → List (Pt3 × Pt3)
  | a :: b :: rest => (a, b) :: chainSegs (b :: rest)
  | _ => []

/-- All vertex and internal bend points of a PL spatial graph drawing. -/
def allNodes {n : Nat} (G : SimpleGraph n) (vpos : Fin n → Pt3)
    (internal : Fin n → Fin n → List Pt3) : List Pt3 :=
  (List.finRange n).map vpos ++ (allEdges G).flatMap fun e => internal e.1 e.2

/-- All undirected edge segments of a PL spatial graph drawing (oriented `u → v` for `u < v`). -/
def allSegs {n : Nat} (G : SimpleGraph n) (vpos : Fin n → Pt3)
    (internal : Fin n → Fin n → List Pt3) : List (Pt3 × Pt3) :=
  (allEdges G).flatMap fun e => chainSegs (chainPts (vpos e.1) (vpos e.2) (internal e.1 e.2))

/--
A piecewise-linear spatial embedding `K → ℝ³` in generic XY-projection position
(`arXiv:2608.15860v1`, §8 `rem:def-emb` and §4 `r:emvsdi`):
- All graph vertices and internal bend vertices have pairwise distinct XY projections;
- No projected vertex lies on any projected segment of which it is not an endpoint;
- Every segment projects to a non-degenerate 2D segment;
- Any two distinct segments intersect in open XY interior only transversely (`crossDenom ≠ 0`)
  and with strictly distinct `z`-heights (hence disjoint in `ℝ³`);
- No three distinct segments meet at a common interior XY point.
-/
structure GenericSpatialEmbedding {n : Nat} (G : SimpleGraph n) where
  vpos : Fin n → Pt3
  internal : Fin n → Fin n → List Pt3
  noDegenerateSeg : ∀ s ∈ allSegs G vpos internal, proj2 s.1 ≠ proj2 s.2
  nodesDistinctXY : (allNodes G vpos internal).Pairwise (fun p q => proj2 p ≠ proj2 q)
  noNodeOnNonIncSeg :
    ∀ q ∈ allNodes G vpos internal, ∀ s ∈ allSegs G vpos internal,
      proj2 q ≠ proj2 s.1 → proj2 q ≠ proj2 s.2 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → segPoint2 (proj2 s.1) (proj2 s.2) t ≠ proj2 q
  segInteriorsGeneric :
    (allSegs G vpos internal).Pairwise fun s₁ s₂ =>
      ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 →
        segPoint2 (proj2 s₁.1) (proj2 s₁.2) t₁ = segPoint2 (proj2 s₂.1) (proj2 s₂.2) t₂ →
        crossDenom (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2) ≠ 0 ∧
        zOnSeg s₁.1 s₁.2 t₁ ≠ zOnSeg s₂.1 s₂.2 t₂
  noTripleCrossing :
    ∀ s₁ ∈ allSegs G vpos internal,
    ∀ s₂ ∈ allSegs G vpos internal,
    ∀ s₃ ∈ allSegs G vpos internal,
      s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ →
      ∀ t₁ t₂ t₃ : ℝ, 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 → 0 < t₃ → t₃ < 1 →
        segPoint2 (proj2 s₁.1) (proj2 s₁.2) t₁ = segPoint2 (proj2 s₂.1) (proj2 s₂.2) t₂ →
        segPoint2 (proj2 s₁.1) (proj2 s₁.2) t₁ = segPoint2 (proj2 s₃.1) (proj2 s₃.2) t₃ →
        False

/-- Directed segment chain from `u` to `v` in `E`. -/
def directedChainSegs {n : Nat} {G : SimpleGraph n} (E : GenericSpatialEmbedding G)
    (u v : Fin n) : List (Pt3 × Pt3) :=
  if u.val < v.val then
    chainSegs (chainPts (E.vpos u) (E.vpos v) (E.internal u v))
  else
    (chainSegs (chainPts (E.vpos v) (E.vpos u) (E.internal v u))).reverse.map Prod.swap

/-- Ordered closed polygonal chain of directed segments for 3-cycle `T = (a, b, c)`. -/
def cycleSegs {n : Nat} {G : SimpleGraph n} (E : GenericSpatialEmbedding G)
    (T : Triangle G) : List (Pt3 × Pt3) :=
  directedChainSegs E T.a T.b ++ directedChainSegs E T.b T.c ++ directedChainSegs E T.c T.a

/-- Linking number `lk(T₁, T₂) ∈ ℤ` (`arXiv:2608.15860v1`, §3). -/
noncomputable def linkNum {n : Nat} {G : SimpleGraph n} (E : GenericSpatialEmbedding G)
    (T₁ T₂ : Triangle G) : Int :=
  ((cycleSegs E T₁).flatMap fun s₁ =>
    (cycleSegs E T₂).map fun s₂ => segLinkContrib s₁ s₂).sum

/--
**Conjecture 4.5 of Alkin, Khromin, and Skopenkov (`arXiv:2608.15860v1`, `t:div3mp`)**:
For every finite simple graph `K`, there exists a spatial PL embedding `K → ℝ³` such that
for any three pairwise vertex-disjoint 3-cycles `T₁, T₂, T₃` in `K`, the greatest common
divisor of their pairwise linking numbers `lk(T₁, T₂)`, `lk(T₂, T₃)`, and `lk(T₃, T₁)` is `1`.
-/
def MultipleLinkingConjecture : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n),
    ∃ E : GenericSpatialEmbedding G,
      ∀ T₁ T₂ T₃ : Triangle G,
        DisjointTriangles T₁ T₂ →
        DisjointTriangles T₂ T₃ →
        DisjointTriangles T₃ T₁ →
        Nat.gcd (Nat.gcd (linkNum E T₁ T₂).natAbs (linkNum E T₂ T₃).natAbs)
                (linkNum E T₃ T₁).natAbs = 1

/-! ### Sanity Check: Explicit Hopf-Linked 3D Embedding of `K₃ ⊔ K₃` -/

private lemma segPoint2_ne_of_orient_ne {A B Q : ℝ × ℝ} (hne : orientDet A B Q ≠ 0) (t : ℝ) :
    segPoint2 A B t ≠ Q := by
  intro heq
  apply hne
  have h0 : orientDet A B (segPoint2 A B t) = 0 := by
    simp only [orientDet, segPoint2]
    ring
  rw [heq] at h0
  exact h0

private lemma segPoint2_eq_imp_cramer {A B C D : ℝ × ℝ} {t₁ t₂ : ℝ}
    (heq : segPoint2 A B t₁ = segPoint2 C D t₂) :
    t₁ * crossDenom A B C D = crossNum1 A B C D ∧
    t₂ * crossDenom A B C D = crossNum2 A B C D := by
  have h1 : (1 - t₁) * A.1 + t₁ * B.1 = (1 - t₂) * C.1 + t₂ * D.1 := congrArg Prod.fst heq
  have h2 : (1 - t₁) * A.2 + t₁ * B.2 = (1 - t₂) * C.2 + t₂ * D.2 := congrArg Prod.snd heq
  constructor
  · have hsub : t₁ * crossDenom A B C D - crossNum1 A B C D = 0 := by
      calc t₁ * crossDenom A B C D - crossNum1 A B C D
          = (D.2 - C.2) * (((1 - t₁) * A.1 + t₁ * B.1) - ((1 - t₂) * C.1 + t₂ * D.1)) -
            (D.1 - C.1) * (((1 - t₁) * A.2 + t₁ * B.2) - ((1 - t₂) * C.2 + t₂ * D.2)) := by
              simp only [crossDenom, crossNum1]; ring
        _ = 0 := by rw [h1, h2]; ring
    exact sub_eq_zero.mp hsub
  · have hsub : t₂ * crossDenom A B C D - crossNum2 A B C D = 0 := by
      calc t₂ * crossDenom A B C D - crossNum2 A B C D
          = (B.2 - A.2) * (((1 - t₁) * A.1 + t₁ * B.1) - ((1 - t₂) * C.1 + t₂ * D.1)) -
            (B.1 - A.1) * (((1 - t₁) * A.2 + t₁ * B.2) - ((1 - t₂) * C.2 + t₂ * D.2)) := by
              simp only [crossDenom, crossNum2]; ring
        _ = 0 := by rw [h1, h2]; ring
    exact sub_eq_zero.mp hsub

private lemma segPoint2_eq_imp_params {A B C D : ℝ × ℝ} {t₁ t₂ : ℝ}
    (heq : segPoint2 A B t₁ = segPoint2 C D t₂) (hden : crossDenom A B C D ≠ 0) :
    t₁ = crossT1 A B C D ∧ t₂ = crossT2 A B C D := by
  obtain ⟨hc1, hc2⟩ := segPoint2_eq_imp_cramer heq
  exact ⟨eq_div_of_mul_eq hden hc1, eq_div_of_mul_eq hden hc2⟩

private lemma segLinkContrib_eq_zero_of_no_cross {s₁ s₂ : Pt3 × Pt3}
    (h : ¬ SegCross2D (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)) :
    segLinkContrib s₁ s₂ = 0 := by
  dsimp [segLinkContrib]
  split_ifs with h1 <;> first | rfl | exact False.elim (h h1.1)

private lemma segLinkContrib_eq_zero_of_under {s₁ s₂ : Pt3 × Pt3}
    (h : zOnSeg s₁.1 s₁.2 (crossT1 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)) ≤
         zOnSeg s₂.1 s₂.2 (crossT2 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2))) :
    segLinkContrib s₁ s₂ = 0 := by
  dsimp [segLinkContrib]
  split_ifs with h1 <;> first | rfl | exact False.elim (not_lt.mpr h h1.2)

private lemma segLinkContrib_eq_one {s₁ s₂ : Pt3 × Pt3}
    (hc : SegCross2D (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2))
    (hz : zOnSeg s₂.1 s₂.2 (crossT2 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)) <
          zOnSeg s₁.1 s₁.2 (crossT1 (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) (proj2 s₂.2)))
    (ho : orientDet (proj2 s₁.1) (proj2 s₁.2) (proj2 s₂.1) < 0) :
    segLinkContrib s₁ s₂ = 1 := by
  simp [segLinkContrib, hc, hz, ho]

/-- Disjoint union of two triangles `K₃ ⊔ K₃` on `{0, 1, 2}` and `{3, 4, 5}`. -/
private def hopfGraph : SimpleGraph 6 where
  adj u v := decide (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u.val ≥ 3 ∧ v.val ≥ 3)))
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  loopless u := by fin_cases u <;> decide

/-- Explicit Hopf-linked coordinates in `ℝ³`:
    triangle `{0, 1, 2}` in `z = 0`, triangle `{3, 4, 5}` piercing it once above `(0, 1)`
    and once below `(1, 2)`. -/
private def hopfVpos : Fin 6 → Pt3
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (4, 0, 0)
  | ⟨2, _⟩ => (2, 4, 0)
  | ⟨3, _⟩ => (2, 1, 1)
  | ⟨4, _⟩ => (2, -2, 1)
  | ⟨5, _⟩ => (7, -1, -3)

private lemma hopf_nodes_eq :
    allNodes hopfGraph hopfVpos (fun _ _ => []) =
      [hopfVpos 0, hopfVpos 1, hopfVpos 2, hopfVpos 3, hopfVpos 4, hopfVpos 5] := by
  have hr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  have he : allEdges hopfGraph = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] := by decide
  rw [allNodes, hr, he]
  simp

private lemma hopf_segs_eq :
    allSegs hopfGraph hopfVpos (fun _ _ => []) =
      [(hopfVpos 0, hopfVpos 1), (hopfVpos 0, hopfVpos 2), (hopfVpos 1, hopfVpos 2),
       (hopfVpos 3, hopfVpos 4), (hopfVpos 3, hopfVpos 5), (hopfVpos 4, hopfVpos 5)] := by
  have he : allEdges hopfGraph = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] := by decide
  rw [allSegs, he]
  simp [chainPts, chainSegs]

/-- Explicit generic PL spatial embedding of `K₃ ⊔ K₃` realizing the Hopf link. -/
private def hopfEmb : GenericSpatialEmbedding hopfGraph where
  vpos := hopfVpos
  internal _ _ := []
  noDegenerateSeg s hs := by
    rw [hopf_segs_eq] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · intro h
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only [proj2, hopfVpos] at hx hy
        linarith
  nodesDistinctXY := by
    rw [hopf_nodes_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true,
      List.Pairwise.nil]
    repeat' constructor
    all_goals
      intro h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      simp only [proj2, hopfVpos] at hx hy
      linarith
  noNodeOnNonIncSeg q hq s hs hq1 hq2 t ht0 ht1 := by
    rw [hopf_nodes_eq] at hq
    rw [hopf_segs_eq] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hs
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hq1
      | exact absurd rfl hq2
      | (intro heq
         have hx := congrArg Prod.fst heq
         have hy := congrArg Prod.snd heq
         simp only [segPoint2, proj2, hopfVpos] at hx hy
         linarith)
  segInteriorsGeneric := by
    rw [hopf_segs_eq]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true,
      List.Pairwise.nil]
    repeat' constructor
    all_goals
      intro t₁ t₂ h10 h11 h20 h21 heq
      first
      | (exfalso
         have hx := congrArg Prod.fst heq
         have hy := congrArg Prod.snd heq
         simp only [segPoint2, proj2, hopfVpos] at hx hy
         linarith)
      | (constructor
         · simp only [crossDenom, proj2, hopfVpos]; norm_num
         · intro hz
           have hx := congrArg Prod.fst heq
           have hy := congrArg Prod.snd heq
           simp only [segPoint2, zOnSeg, zCoord, proj2, hopfVpos] at hx hy hz
           linarith)
  noTripleCrossing s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h23 h13 t₁ t₂ t₃ h10 h11 h20 h21 h30 h31 heq12 heq13 := by
    rw [hopf_segs_eq] at hs₁ hs₂ hs₃
    have only_two : ∀ a b,
        a ∈ [(hopfVpos 0, hopfVpos 1), (hopfVpos 0, hopfVpos 2), (hopfVpos 1, hopfVpos 2),
             (hopfVpos 3, hopfVpos 4), (hopfVpos 3, hopfVpos 5), (hopfVpos 4, hopfVpos 5)] →
        b ∈ [(hopfVpos 0, hopfVpos 1), (hopfVpos 0, hopfVpos 2), (hopfVpos 1, hopfVpos 2),
             (hopfVpos 3, hopfVpos 4), (hopfVpos 3, hopfVpos 5), (hopfVpos 4, hopfVpos 5)] →
        a ≠ b →
        ∀ ta tb : ℝ, 0 < ta → ta < 1 → 0 < tb → tb < 1 →
        segPoint2 (proj2 a.1) (proj2 a.2) ta = segPoint2 (proj2 b.1) (proj2 b.2) tb →
        (a = (hopfVpos 0, hopfVpos 1) ∧ b = (hopfVpos 3, hopfVpos 4)) ∨
        (a = (hopfVpos 3, hopfVpos 4) ∧ b = (hopfVpos 0, hopfVpos 1)) ∨
        (a = (hopfVpos 1, hopfVpos 2) ∧ b = (hopfVpos 3, hopfVpos 5)) ∨
        (a = (hopfVpos 3, hopfVpos 5) ∧ b = (hopfVpos 1, hopfVpos 2)) := by
      intro a b ha hb hab ta tb hta0 hta1 htb0 htb1 heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | (exfalso
           have hx := congrArg Prod.fst heq
           have hy := congrArg Prod.snd heq
           simp only [segPoint2, proj2, hopfVpos] at hx hy
           linarith)
    have c12 := only_two s₁ s₂ hs₁ hs₂ h12 t₁ t₂ h10 h11 h20 h21 heq12
    have c13 := only_two s₁ s₃ hs₁ hs₃ h13 t₁ t₃ h10 h11 h30 h31 heq13
    rcases c12 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;>
      rcases c13 with ⟨h1b, h3b⟩ | ⟨h1b, h3b⟩ | ⟨h1b, h3b⟩ | ⟨h1b, h3b⟩
    all_goals first
      | (rw [h2a, h3b] at h23; exact h23 rfl)
      | (have hEq := h1a.symm.trans h1b
         have hp1 := congrArg (fun x : Pt3 × Pt3 => x.1.1) hEq
         have hp2 := congrArg (fun x : Pt3 × Pt3 => x.2.1) hEq
         simp only [hopfVpos] at hp1 hp2
         linarith)

private def hopfT1 : Triangle hopfGraph :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private def hopfT2 : Triangle hopfGraph :=
  ⟨⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Sanity theorem: `hopfEmb` is a valid generic 3D PL embedding of `K₃ ⊔ K₃` whose
    two vertex-disjoint 3-cycles `hopfT1` and `hopfT2` have exact linking number `1`. -/
theorem tc1198_sanity_hopf_link_equals_one :
    DisjointTriangles hopfT1 hopfT2 ∧ linkNum hopfEmb hopfT1 hopfT2 = 1 := by
  constructor
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩
  · have hc1 : cycleSegs hopfEmb hopfT1 =
        [(hopfVpos 0, hopfVpos 1), (hopfVpos 1, hopfVpos 2), (hopfVpos 2, hopfVpos 0)] := by
      simp [cycleSegs, directedChainSegs, hopfT1, hopfEmb, chainPts, chainSegs]
    have hc2 : cycleSegs hopfEmb hopfT2 =
        [(hopfVpos 3, hopfVpos 4), (hopfVpos 4, hopfVpos 5), (hopfVpos 5, hopfVpos 3)] := by
      simp [cycleSegs, directedChainSegs, hopfT2, hopfEmb, chainPts, chainSegs]
    rw [linkNum, hc1, hc2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
    have z01_34 : segLinkContrib (hopfVpos 0, hopfVpos 1) (hopfVpos 3, hopfVpos 4) = 0 :=
      segLinkContrib_eq_zero_of_under (by
        simp only [zOnSeg, zCoord, crossT1, crossT2, crossNum1, crossNum2, crossDenom, proj2,
          hopfVpos]
        norm_num)
    have z01_45 : segLinkContrib (hopfVpos 0, hopfVpos 1) (hopfVpos 4, hopfVpos 5) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, _, h11, _, _⟩
        simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos] at h11
        norm_num at h11)
    have z01_53 : segLinkContrib (hopfVpos 0, hopfVpos 1) (hopfVpos 5, hopfVpos 3) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, _, h11, _, _⟩
        simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos] at h11
        norm_num at h11)
    have z12_34 : segLinkContrib (hopfVpos 1, hopfVpos 2) (hopfVpos 3, hopfVpos 4) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, _, h11, _, _⟩
        simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos] at h11
        norm_num at h11)
    have z12_45 : segLinkContrib (hopfVpos 1, hopfVpos 2) (hopfVpos 4, hopfVpos 5) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, h10, _, _, _⟩
        simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos] at h10
        norm_num at h10)
    have o12_53 : segLinkContrib (hopfVpos 1, hopfVpos 2) (hopfVpos 5, hopfVpos 3) = 1 :=
      segLinkContrib_eq_one
        ⟨by simp only [crossDenom, proj2, hopfVpos]; norm_num,
         by simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos]; norm_num,
         by simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos]; norm_num,
         by simp only [crossT2, crossNum2, crossDenom, proj2, hopfVpos]; norm_num,
         by simp only [crossT2, crossNum2, crossDenom, proj2, hopfVpos]; norm_num⟩
        (by simp only [zOnSeg, zCoord, crossT1, crossT2, crossNum1, crossNum2, crossDenom, proj2,
              hopfVpos]; norm_num)
        (by simp only [orientDet, proj2, hopfVpos]; norm_num)
    have z20_34 : segLinkContrib (hopfVpos 2, hopfVpos 0) (hopfVpos 3, hopfVpos 4) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, h10, _, _, _⟩
        simp only [crossT1, crossNum1, crossDenom, proj2, hopfVpos] at h10
        norm_num at h10)
    have z20_45 : segLinkContrib (hopfVpos 2, hopfVpos 0) (hopfVpos 4, hopfVpos 5) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, _, _, h20, _⟩
        simp only [crossT2, crossNum2, crossDenom, proj2, hopfVpos] at h20
        norm_num at h20)
    have z20_53 : segLinkContrib (hopfVpos 2, hopfVpos 0) (hopfVpos 5, hopfVpos 3) = 0 :=
      segLinkContrib_eq_zero_of_no_cross (by
        rintro ⟨_, _, _, _, h21⟩
        simp only [crossT2, crossNum2, crossDenom, proj2, hopfVpos] at h21
        norm_num at h21)
    rw [z01_34, z01_45, z01_53, z12_34, z12_45, o12_53, z20_34, z20_45, z20_53]
    decide

end DriveCurated.Batch235.TC1198
