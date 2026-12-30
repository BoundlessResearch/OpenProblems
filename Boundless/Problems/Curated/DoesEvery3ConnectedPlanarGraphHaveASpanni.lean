import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation

/-!
# FM587: Grünbaum's 1970 Conjecture on Primal–Dual 3-Trees in 3-Connected Planar Graphs

Source: Christian Ortlieb and Jens M. Schmidt,
"Toward Grünbaum's Conjecture", arXiv:2402.05681v1 [cs.DM] (SWAT 2024),
Abstract and Section 1 (citing Branko Grünbaum 1970, p. 1148).

Every simple 3-connected planar graph `G` admits a spanning tree `T` such that
both `T` and its dual co-tree `¬T*` (the spanning tree of the planar dual `G*`
formed by the duals of `E(G) \ E(T)`) have maximum degree at most 3.

The planar graph and its planar dual are represented simultaneously via a
genus-0 combinatorial map (rotation system on darts `Fin E × Bool`), so primal
and dual incidence are rigidly coupled by the embedding.
-/

namespace DriveCurated.Batch195.FM587

/-- Edge-reversal involution on darts `Fin E × Bool`. -/
def edgeFlip {E : Nat} (d : Fin E × Bool) : Fin E × Bool :=
  (d.1, !d.2)

/-- A connected finite loopless planar map (genus-0 rotation system on darts).
    Each edge `e : Fin E` has primal endpoints `src e, dst e : Fin V` and
    dual endpoints `face (e, false), face (e, true) : Fin F`. -/
structure PlanarMap where
  V : Nat
  E : Nat
  F : Nat
  src : Fin E → Fin V
  dst : Fin E → Fin V
  loopless : ∀ e : Fin E, src e ≠ dst e
  σ : Equiv.Perm (Fin E × Bool)
  face : Fin E × Bool → Fin F
  σ_preserves_vert :
    ∀ d : Fin E × Bool,
      (if (σ d).2 then dst (σ d).1 else src (σ d).1) =
      (if d.2 then dst d.1 else src d.1)
  σ_transitive_vert :
    ∀ d₁ d₂ : Fin E × Bool,
      (if d₁.2 then dst d₁.1 else src d₁.1) =
      (if d₂.2 then dst d₂.1 else src d₂.1) →
      ∃ n : Nat, (σ^[n]) d₁ = d₂
  vert_nonisolated :
    ∀ v : Fin V, ∃ d : Fin E × Bool, (if d.2 then dst d.1 else src d.1) = v
  face_surj : Function.Surjective face
  face_invariant : ∀ d : Fin E × Bool, face (σ (edgeFlip d)) = face d
  face_transitive :
    ∀ d₁ d₂ : Fin E × Bool, face d₁ = face d₂ →
      ∃ n : Nat, ((fun d => σ (edgeFlip d))^[n]) d₁ = d₂
  connected :
    ∀ u v : Fin V,
      Relation.ReflTransGen
        (fun a b : Fin V => ∃ e : Fin E, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a))
        u v
  euler_sphere : V + F = E + 2

/-- Vertex incident to a dart `d`. -/
def pEnd (M : PlanarMap) (d : Fin M.E × Bool) : Fin M.V :=
  if d.2 then M.dst d.1 else M.src d.1

/-- Face incident to a dart `d` (endpoint of the dual edge `d.1*`). -/
def dEnd (M : PlanarMap) (d : Fin M.E × Bool) : Fin M.F :=
  M.face d

/-- No parallel edges (combined with `M.loopless`, `M` is a simple graph). -/
def IsSimple (M : PlanarMap) : Prop :=
  ∀ e₁ e₂ : Fin M.E,
    ({M.src e₁, M.dst e₁} : Finset (Fin M.V)) = {M.src e₂, M.dst e₂} → e₁ = e₂

/-- Adjacency in `M` restricted to vertices outside `{u, w}`. -/
def AdjAvoiding (M : PlanarMap) (u w a b : Fin M.V) : Prop :=
  a ≠ u ∧ a ≠ w ∧ b ≠ u ∧ b ≠ w ∧
  ∃ e : Fin M.E, (M.src e = a ∧ M.dst e = b) ∨ (M.src e = b ∧ M.dst e = a)

/-- `M` is 3-vertex-connected: `|V| ≥ 4` and removing any two vertices leaves a
    connected graph. -/
def Is3Connected (M : PlanarMap) : Prop :=
  4 ≤ M.V ∧
  ∀ u w x y : Fin M.V,
    x ≠ u → x ≠ w → y ≠ u → y ≠ w →
    Relation.ReflTransGen (AdjAvoiding M u w) x y

/-- Adjacency in the primal subgraph induced by edge subset `T`. -/
def PrimalAdj (M : PlanarMap) (T : Finset (Fin M.E)) (a b : Fin M.V) : Prop :=
  ∃ e ∈ T, (M.src e = a ∧ M.dst e = b) ∨ (M.src e = b ∧ M.dst e = a)

/-- Adjacency in the dual subgraph induced by edge subset `S` (using dual edges `e*`). -/
def DualAdj (M : PlanarMap) (S : Finset (Fin M.E)) (f₁ f₂ : Fin M.F) : Prop :=
  ∃ e ∈ S,
    (M.face (e, false) = f₁ ∧ M.face (e, true) = f₂) ∨
    (M.face (e, false) = f₂ ∧ M.face (e, true) = f₁)

/-- `T` is a spanning tree of the primal graph `M`: connected with `|T| = |V| - 1`. -/
def IsPrimalSpanningTree (M : PlanarMap) (T : Finset (Fin M.E)) : Prop :=
  T.card + 1 = M.V ∧
  ∀ u v : Fin M.V, Relation.ReflTransGen (PrimalAdj M T) u v

/-- `S` is a spanning tree of the planar dual `M*`: connected with `|S| = |F| - 1`. -/
def IsDualSpanningTree (M : PlanarMap) (S : Finset (Fin M.E)) : Prop :=
  S.card + 1 = M.F ∧
  ∀ f₁ f₂ : Fin M.F, Relation.ReflTransGen (DualAdj M S) f₁ f₂

/-- Degree of vertex `v` in primal subgraph `T` (counted by incident darts). -/
def primalDeg (M : PlanarMap) (T : Finset (Fin M.E)) (v : Fin M.V) : Nat :=
  (Finset.univ.filter (fun d : Fin M.E × Bool => d.1 ∈ T ∧ pEnd M d = v)).card

/-- Degree of dual vertex (face) `f` in dual subgraph `S` (counted by incident darts). -/
def dualDeg (M : PlanarMap) (S : Finset (Fin M.E)) (f : Fin M.F) : Nat :=
  (Finset.univ.filter (fun d : Fin M.E × Bool => d.1 ∈ S ∧ dEnd M d = f)).card

/-- **Open Problem FM587** (Grünbaum's 1970 Conjecture, Ortlieb & Schmidt 2024):
    Every simple 3-connected planar graph admits a spanning tree `T` whose primal
    maximum degree and dual co-tree `E \ T` maximum degree are both at most 3. -/
def GrunbaumDual3TreeConjecture : Prop :=
  ∀ (M : PlanarMap),
    IsSimple M →
    Is3Connected M →
    ∃ T : Finset (Fin M.E),
      IsPrimalSpanningTree M T ∧
      IsDualSpanningTree M (Finset.univ \ T) ∧
      (∀ v : Fin M.V, primalDeg M T v ≤ 3) ∧
      (∀ f : Fin M.F, dualDeg M (Finset.univ \ T) f ≤ 3)

/-- Sanity check: Every valid `PlanarMap` satisfies the Euler invariant `V + F = E + 2`,
    and for any edge subset `T` with `|T| + 1 = V`, the complement `univ \ T` has
    cardinality `F - 1` (`|univ \ T| + 1 = F`). -/
theorem sanity_cotree_card (M : PlanarMap) (T : Finset (Fin M.E))
    (hT : T.card + 1 = M.V) :
    (Finset.univ \ T).card + 1 = M.F := by
  have hcard : (Finset.univ \ T).card = M.E - T.card := by
    rw [Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : T.card ≤ M.E := by
    simpa [Fintype.card_fin] using Finset.card_le_univ T
  have heuler := M.euler_sphere
  omega

end DriveCurated.Batch195.FM587
