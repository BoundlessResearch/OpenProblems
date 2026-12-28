import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation

/-!
# FM559: Canonical Graph Parameter Characterizing the Erdős-Pósa Property in Minor-Closed Classes

Primary source:
  Christophe Paul, Evangelos Protopapas, Dimitrios M. Thilikos, and Sebastian Wiederrecht,
  "Delineating Half-Integrality of the Erdős-Pósa Property for Minors: the Case of Surfaces",
  arXiv:2406.16647v1 [math.CO] (June 24, 2024), Section 1, Conjecture 1.1 (and Abstract / Sec. 1.2).
  URL: https://arxiv.org/abs/2406.16647

Verbatim open quote (Abstract & Section 1, Conjecture 1.1):
  "We conjecture that for every graph H, there exists a unique (up to a suitable equivalence
  relation) graph parameter EP_H such that H has the Erdős-Pósa property in a minor-closed
  graph class G if and only if sup{EP_H(G) | G ∈ G} is finite."
  Conjecture 1.1: "For every graph H there exists a minor-monotone graph parameter EP_H such
  that M_H has the Erdős-Pósa property in a minor-closed graph class G if and only if EP_H is
  bounded in G."

Mathematical definitions (Section 1 & Section 1.2 of arXiv:2406.16647v1):
  - A finite simple graph `G` is represented on `Fin G.n` with symmetric irreflexive adjacency
    `G.adj : SimpleGraph (Fin G.n)`.
  - An `H`-minor model inside a vertex subset `U ⊆ V(G)` consists of pairwise disjoint,
    nonempty, connected branch sets `B : Fin H.n → Finset (Fin G.n)` contained in `U` such that
    every edge `H.adj.Adj i j` is witnessed by an edge between `B i` and `B j` in `G`.
  - `HasMinorPacking H G k` asserts the existence of `k` pairwise vertex-disjoint `H`-hosts
    (subsets `U_a ⊆ V(G)` each containing an `H`-minor model).
  - `HasMinorCover H G t` asserts the existence of a transversal `X ⊆ V(G)` with `|X| ≤ t`
    intersecting every `H`-host `U` in `G` (equivalently, `G - X` is `H`-minor-free).
  - `H` has the Erdős-Pósa property in a graph class `Cls` (`HasErdosPosaIn H Cls`) iff there
    exists `f : ℕ → ℕ` such that every `G ∈ Cls` with no `(k + 1)`-packing of `H` admits a
    cover of size at most `f k`.
  - Two graph parameters `p₁, p₂ : FinGraph → ℕ` are asymptotically equivalent (`ParamEquiv p₁ p₂`)
    iff each is bounded by a function of the other across all finite graphs.
  - Note: we require `1 ≤ H.n` (nonempty pattern graphs `H`), avoiding the empty-graph pathology
    where every `G` admits infinitely many vertex-disjoint empty models `U = ∅` and no cover can
    intersect `∅`.
-/

namespace DriveCurated.Batch181.FM559

open Classical

/-- A finite simple graph on `n` vertices. -/
structure FinGraph where
  n : ℕ
  adj : SimpleGraph (Fin n)

/-- A vertex subset `S ⊆ Fin G.n` induces a connected nonempty subgraph of `G`. -/
def IsConnectedSubgraph (G : FinGraph) (S : Finset (Fin G.n)) : Prop :=
  S.Nonempty ∧
    ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.adj.Adj a b) u v

/-- A vertex subset `U ⊆ Fin G.n` hosts an `H`-minor model in `G` (`H`-host). -/
def HasMinorModelIn (H G : FinGraph) (U : Finset (Fin G.n)) : Prop :=
  ∃ B : Fin H.n → Finset (Fin G.n),
    (∀ i, B i ⊆ U ∧ IsConnectedSubgraph G (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, H.adj.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.adj.Adj u v)

/-- `H` is a minor of `G`. -/
def IsMinor (H G : FinGraph) : Prop :=
  HasMinorModelIn H G Finset.univ

/-- `G` contains `k` pairwise vertex-disjoint `H`-hosts (`pack_{M_H}(G) ≥ k`). -/
def HasMinorPacking (H G : FinGraph) (k : ℕ) : Prop :=
  ∃ U : Fin k → Finset (Fin G.n),
    (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
    (∀ a, HasMinorModelIn H G (U a))

/-- `G` admits an `H`-transversal (cover) `X` of size at most `t` (`cover_{M_H}(G) ≤ t`). -/
def HasMinorCover (H G : FinGraph) (t : ℕ) : Prop :=
  ∃ X : Finset (Fin G.n),
    X.card ≤ t ∧
    ∀ U : Finset (Fin G.n), HasMinorModelIn H G U → (X ∩ U).Nonempty

/-- `H` (meaning the minor-ideal `M_H`) has the Erdős-Pósa property in graph class `Cls`. -/
def HasErdosPosaIn (H : FinGraph) (Cls : Set FinGraph) : Prop :=
  ∃ f : ℕ → ℕ,
    ∀ G ∈ Cls, ∀ k : ℕ, ¬ HasMinorPacking H G (k + 1) → HasMinorCover H G (f k)

/-- A class of finite graphs `Cls` is minor-closed if taking minors preserves membership. -/
def IsMinorClosed (Cls : Set FinGraph) : Prop :=
  ∀ ⦃H G : FinGraph⦄, G ∈ Cls → IsMinor H G → H ∈ Cls

/-- A graph parameter `p : FinGraph → ℕ` is minor-monotone. -/
def IsMinorMonotone (p : FinGraph → ℕ) : Prop :=
  ∀ ⦃H G : FinGraph⦄, IsMinor H G → p H ≤ p G

/-- Asymptotic equivalence (`∼`) of two natural-valued graph parameters (Section 1.2). -/
def ParamEquiv (p₁ p₂ : FinGraph → ℕ) : Prop :=
  (∃ g₁ : ℕ → ℕ, ∀ G, p₁ G ≤ g₁ (p₂ G)) ∧ (∃ g₂ : ℕ → ℕ, ∀ G, p₂ G ≤ g₂ (p₁ G))

/-- Sanity check 1: every finite graph is a minor of itself (`IsMinor G G`). -/
theorem isMinor_refl (G : FinGraph) : IsMinor G G := by
  refine ⟨fun i => {i}, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.subset_univ _, ⟨Finset.singleton_nonempty i, ?_⟩⟩
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv
    subst hu
    subst hv
    exact Relation.ReflTransGen.refl
  · intro i j hij
    exact Finset.disjoint_singleton.mpr hij
  · intro i j hadj
    exact ⟨i, Finset.mem_singleton_self i, j, Finset.mem_singleton_self j, hadj⟩

/-- Sanity check 2: every graph admits a `0`-packing of `H`-hosts. -/
theorem hasMinorPacking_zero (H G : FinGraph) : HasMinorPacking H G 0 :=
  ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- Sanity check 3: for any nonempty graph `H`, taking `X = Finset.univ` covers all `H`-hosts
    in `G` with size `G.n`. -/
theorem hasMinorCover_all (H G : FinGraph) (hH : 1 ≤ H.n) :
    HasMinorCover H G G.n := by
  refine ⟨Finset.univ, (Finset.card_fin G.n).le, fun U hU => ?_⟩
  rcases hU with ⟨B, hB, _, _⟩
  rcases (hB ⟨0, hH⟩).2.1 with ⟨v, hv⟩
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_univ v, (hB ⟨0, hH⟩).1 hv⟩⟩

/-- Sanity check 4: packing-covering duality (`pack ≤ cover`), i.e., if `G` has `k` disjoint
    `H`-hosts and an `H`-cover of size `≤ t`, then `k ≤ t`. -/
theorem hasMinorPacking_le_cover (H G : FinGraph) (k t : ℕ)
    (hpack : HasMinorPacking H G k) (hcover : HasMinorCover H G t) : k ≤ t := by
  rcases hpack with ⟨U, hdisj, hU⟩
  rcases hcover with ⟨X, hXt, hX⟩
  let x : Fin k → Fin G.n := fun a => Classical.choose (hX (U a) (hU a))
  have hx : ∀ a, x a ∈ X ∧ x a ∈ U a := fun a =>
    Finset.mem_inter.mp (Classical.choose_spec (hX (U a) (hU a)))
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have h1 : x a ∈ U a := (hx a).2
    have h2 : x a ∈ U b := hab ▸ (hx b).2
    exact (Finset.disjoint_left.mp (hdisj a b hne) h1) h2
  have hsub : (Finset.univ : Finset (Fin k)).map ⟨x, hinj⟩ ⊆ X := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨a, _, rfl⟩
    exact (hx a).1
  calc
    k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = ((Finset.univ : Finset (Fin k)).map ⟨x, hinj⟩).card := (Finset.card_map _).symm
    _ ≤ X.card := Finset.card_le_card hsub
    _ ≤ t := hXt

private theorem ep_param_upper_bound (H : FinGraph) (p₁ p₂ : FinGraph → ℕ)
    (hm₂ : IsMinorMonotone p₂)
    (hp₁ : ∀ Cls : Set FinGraph, IsMinorClosed Cls →
      (HasErdosPosaIn H Cls ↔ ∃ B : ℕ, ∀ G ∈ Cls, p₁ G ≤ B))
    (hp₂ : ∀ Cls : Set FinGraph, IsMinorClosed Cls →
      (HasErdosPosaIn H Cls ↔ ∃ B : ℕ, ∀ G ∈ Cls, p₂ G ≤ B)) :
    ∃ g : ℕ → ℕ, ∀ G : FinGraph, p₁ G ≤ g (p₂ G) := by
  have hbound : ∀ k : ℕ, ∃ B : ℕ, ∀ G : FinGraph, p₂ G ≤ k → p₁ G ≤ B := by
    intro k
    let Cls : Set FinGraph := { G : FinGraph | p₂ G ≤ k }
    have hclosed : IsMinorClosed Cls := by
      intro H' G' hG' hminor
      exact le_trans (hm₂ hminor) hG'
    have hep : HasErdosPosaIn H Cls :=
      (hp₂ Cls hclosed).mpr ⟨k, fun _ hG => hG⟩
    exact (hp₁ Cls hclosed).mp hep
  refine ⟨fun k => Classical.choose (hbound k), fun G => ?_⟩
  exact Classical.choose_spec (hbound (p₂ G)) G le_rfl

/-- Sanity check 5: any two minor-monotone parameters characterizing the Erdős-Pósa
    property of `H` over all minor-closed classes are asymptotically equivalent (`ParamEquiv`),
    justifying uniqueness up to `∼` in Conjecture 1.1. -/
theorem ep_param_unique_up_to_equiv (H : FinGraph) (p₁ p₂ : FinGraph → ℕ)
    (hm₁ : IsMinorMonotone p₁) (hm₂ : IsMinorMonotone p₂)
    (hp₁ : ∀ Cls : Set FinGraph, IsMinorClosed Cls →
      (HasErdosPosaIn H Cls ↔ ∃ B : ℕ, ∀ G ∈ Cls, p₁ G ≤ B))
    (hp₂ : ∀ Cls : Set FinGraph, IsMinorClosed Cls →
      (HasErdosPosaIn H Cls ↔ ∃ B : ℕ, ∀ G ∈ Cls, p₂ G ≤ B)) :
    ParamEquiv p₁ p₂ :=
  ⟨ep_param_upper_bound H p₁ p₂ hm₂ hp₁ hp₂,
   ep_param_upper_bound H p₂ p₁ hm₁ hp₂ hp₁⟩

/--
**Paul-Protopapas-Thilikos-Wiederrecht Conjecture 1.1** (arXiv:2406.16647v1, Section 1):
For every nonempty finite graph `H` (`1 ≤ H.n`), there exists a minor-monotone graph parameter
`epH : FinGraph → ℕ` (unique up to `ParamEquiv` by `ep_param_unique_up_to_equiv`) such that
for every minor-closed class `Cls`, `H` has the Erdős-Pósa property in `Cls` if and only if
`epH` is uniformly bounded on `Cls`.
(Proved for Kuratowski-connected shallow-vortex minors in Theorem 1.2; open for general `H`.)
-/
def ErdosPosaCanonicalParameterConjecture : Prop :=
  ∀ H : FinGraph, 1 ≤ H.n →
    ∃ epH : FinGraph → ℕ,
      IsMinorMonotone epH ∧
      ∀ Cls : Set FinGraph, IsMinorClosed Cls →
        (HasErdosPosaIn H Cls ↔ ∃ B : ℕ, ∀ G ∈ Cls, epH G ≤ B)

end DriveCurated.Batch181.FM559
