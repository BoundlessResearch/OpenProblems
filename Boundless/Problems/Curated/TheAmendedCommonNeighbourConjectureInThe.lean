/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B170fm-FM537): the
Rizzoli–Thomas amended common neighbour conjecture for Saxl graphs, almost simple case.

Source: A. Rizzoli, A. R. Thomas, Common neighbour conjectures for Saxl graphs fail at every base
size (arXiv:2609.01367), Conjecture 1.3: "Let G be a primitive permutation group of almost simple or
diagonal type with b(G)=2. Then any two vertices of Σ(G) have a common neighbour." The original
Burness–Giudici conjecture (all primitive groups of base size two; Kourovka Notebook 21.29) is false
in the affine, product and twisted wreath types.

What `Goal` states: for every finite group `G` acting faithfully and primitively on a set `Ω`, if
`G` is almost simple and has base size exactly two, then any two points of `Ω` have a common
neighbour in the Saxl graph (points `α ≠ β` are adjacent when `{α, β}` is a base).

Strength: `Goal` is the almost simple half of Conjecture 1.3 only. The diagonal half (socle `T^k`,
`k ≥ 2`, with a full diagonal subgroup as socle point stabiliser) is not formalised; it is stated in
the README. `Goal` is therefore weaker than Conjecture 1.3, and a counterexample to `Goal` refutes it.

Formalisation choices: a permutation group is a finite group with a faithful action
(`FaithfulSMul`); primitivity is Mathlib's `MulAction.IsPreprimitive`. A base is a set of points
whose pointwise stabiliser is trivial; base size two means that neither the empty set nor any
single point is a base, while some pair is. `G` is almost simple when it has a non-abelian simple
normal subgroup `T` with trivial centraliser; then conjugation embeds `G` into `Aut T` with image
containing `Inn T`, which is the usual definition `T ≤ G ≤ Aut T`, and conversely the socle of an
almost simple group has this property.
-/
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Set.Insert

namespace Boundless.Problems.Curated.SaxlGraphCommonNeighbourAlmostSimple

/-- A set of points is a base for the action of `G` if only the identity fixes all its points. -/
def IsBase (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (B : Set Ω) : Prop :=
  ∀ g : G, (∀ x ∈ B, g • x = x) → g = 1

/-- The base size of the action is exactly two: no set with at most one point is a base, and some
pair of points is a base. -/
def BaseSizeTwo (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  ¬ IsBase G (∅ : Set Ω) ∧ (∀ α : Ω, ¬ IsBase G ({α} : Set Ω)) ∧
    ∃ α β : Ω, IsBase G ({α, β} : Set Ω)

/-- Adjacency in the Saxl graph: two distinct points that form a base. -/
def SaxlAdj (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] (α β : Ω) : Prop :=
  α ≠ β ∧ IsBase G ({α, β} : Set Ω)

/-- `G` is almost simple: it has a non-abelian simple normal subgroup with trivial centraliser. -/
def IsAlmostSimple (G : Type*) [Group G] : Prop :=
  ∃ T : Subgroup G, T.Normal ∧ IsSimpleGroup T ∧
    (∃ x ∈ T, ∃ y ∈ T, x * y ≠ y * x) ∧ Subgroup.centralizer (T : Set G) = ⊥

/-- Rizzoli–Thomas Conjecture 1.3, almost simple case: in the Saxl graph of a finite almost simple
primitive permutation group of base size two, any two vertices have a common neighbour. -/
def Goal : Prop :=
  ∀ (G Ω : Type) [Group G] [Finite G] [MulAction G Ω] [Finite Ω] [FaithfulSMul G Ω],
    MulAction.IsPreprimitive G Ω → IsAlmostSimple G → BaseSizeTwo G Ω →
      ∀ α β : Ω, ∃ γ : Ω, SaxlAdj G α γ ∧ SaxlAdj G β γ

end Boundless.Problems.Curated.SaxlGraphCommonNeighbourAlmostSimple
