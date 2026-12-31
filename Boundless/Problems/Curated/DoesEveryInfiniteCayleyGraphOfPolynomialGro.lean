/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B163db-TC910): does every
infinite Cayley graph of polynomial growth have additive spanner cost `C_add(G) = 1`?

Source: Itai Benjamini, "Sparse Additive Spanners and the Cost Spectra of Group Actions"
(arXiv:2611.32607v1, 2026-11-24), Section 10, Open Problem 1. The question verbatim: "Does every
infinite Cayley graph of polynomial growth have C_add(G)=1?"

Source definitions (Benjamini, Sec. 10 and the cost definition): for a Cayley graph `G = (Γ, S)`,
a spanning subgraph `H` is an *additive `L`-spanner* when `d_G(g,h) ≤ d_H(g,h) ≤ d_G(g,h) + L` for
all `g, h`. Spanners are *invariant*: "An invariant law assigns the same distribution to `H` and to
each of its translates" and "One may equivalently require the spanner law to be invariant under all
graph automorphisms." The cost measures density by half the mean degree: `C_add(G)` is the infimum
over `L` and invariant additive `L`-spanners `H` of `(1/2)·E[deg_H(e)]` at the root `e`.

What `Goal` states: the yes/no question `C_add(G) = 1` for every infinite Cayley graph of
polynomial growth. Since any infinite connected graph has mean degree `≥ 2`, one has
`C_add(G) ≥ 1` unconditionally; so `C_add(G) = 1` is equivalent to `C_add(G) ≤ 1`, i.e. for every
`ε > 0` there is an additive `L`-spanner whose (half) mean degree is `≤ 1 + ε`. `Goal` asserts this
upper direction for every polynomial-growth infinite Cayley graph (the open content).

Modelling choices (and the fix of the supplied defect):
* The defective supplied statement (a) dropped the invariance requirement on the spanner and
  (b) measured cost as the existence of a SINGLE finite window `F` with average degree `≤ 2(1+ε)`
  — an existentially chosen window can cherry-pick a low-degree region, making the constraint a
  near no-op. Here the density is instead the asymptotic mean root degree along a genuine Følner
  sequence (polynomial-growth groups are amenable and their balls Følner), which is the invariant
  expected root degree and cannot be cherry-picked: a fixed finite window is not a Følner sequence.
* A spanner is a symmetric edge relation `E` contained in the Cayley graph (`E x y → ∃ s ∈ S,
  y = x * s`). The additive-`L` property is `d_E(x,y) ≤ d_G(x,y) + L` (`cayleyReach` ⇒
  `subgraphReach` within `+L`); the lower bound `d_E ≥ d_G` is automatic since `E` is a subgraph.
* `edgeDeg S E x` is the degree of `x` in `E` (generators `s` with an `E`-edge `x — x·s`). The
  (half) mean degree along `F_n` is `(Σ_{x∈F_n} edgeDeg x) / (2 |F_n|)`; the bound `≤ 1 + ε` is
  written as `Σ ≤ 2(1+ε)|F_n|` holding eventually, i.e. `limsup (half mean degree) ≤ 1 + ε`.
* `IsFolnerSeq S F` requires `F_n` nonempty and, for each generator `s`, the fraction of `x ∈ F_n`
  with `x·s ∉ F_n` to tend to `0` (the standard Følner/almost-invariance condition). This forces
  `|F_n| → ∞` and rules out any fixed finite window, restoring the invariance of the cost.
* Right Cayley graph: a step is `x ↦ x·s` for `s ∈ S`, `S` finite and symmetric.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

namespace Boundless.Problems.Curated.CayleyAdditiveSpannerCostOne

open Classical

/-- Reachability within `r` steps in the (right) Cayley graph `(G, S)`: a step is `x ↦ x * s`. -/
def cayleyReach {G : Type} [Group G] (S : Finset G) : Nat → G → G → Prop
  | 0, x, y => x = y
  | r + 1, x, y => cayleyReach S r x y ∨ ∃ s ∈ S, cayleyReach S r (x * s) y

/-- A symmetric finite generating set `S` of `G`. -/
def IsFiniteSymmGenSet {G : Type} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ (∀ g : G, ∃ r : Nat, cayleyReach S r 1 g)

/-- Polynomial growth of `(G, S)`: every `r`-ball around `1` is covered by a finite set of
cardinality at most `C * r ^ d`. -/
def HasPolyGrowth {G : Type} [Group G] (S : Finset G) : Prop :=
  ∃ (C d : Nat), 1 ≤ C ∧
    ∀ r : Nat, 1 ≤ r →
      ∃ B : Finset G, B.card ≤ C * r ^ d ∧ ∀ g : G, cayleyReach S r 1 g → g ∈ B

/-- Reachability within `r` steps in a spanning subgraph with edge relation `E`. -/
def subgraphReach {G : Type} (E : G → G → Prop) : Nat → G → G → Prop
  | 0, x, y => x = y
  | r + 1, x, y => subgraphReach E r x y ∨ ∃ z : G, E x z ∧ subgraphReach E r z y

/-- Degree of vertex `x` in the spanner `E`: the generators `s ∈ S` with an `E`-edge `x — x·s`. -/
noncomputable def edgeDeg {G : Type} [Group G] (S : Finset G) (E : G → G → Prop) (x : G) : Nat :=
  (S.filter (fun s => E x (x * s))).card

/-- A Følner (almost-invariant) sequence of finite sets for the right action of `S`: each `F n` is
nonempty and, for every generator, the boundary fraction tends to `0`. This forces `|F n| → ∞`, so
no fixed finite window qualifies. -/
def IsFolnerSeq {G : Type} [Group G] (S : Finset G) (F : Nat → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ s ∈ S, ∀ δ : Real, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (((F n).filter (fun x => x * s ∉ F n)).card : Real) ≤ δ * ((F n).card : Real)

/-- There is an invariant additive `L`-spanner of `(G, S)` whose asymptotic (half) mean root degree
along some Følner sequence is at most `1 + eps`. -/
def HasInvariantAdditiveSpanner {G : Type} [Group G] (S : Finset G) (L : Nat) (eps : Real) : Prop :=
  ∃ (E : G → G → Prop) (F : Nat → Finset G),
    IsFolnerSeq S F ∧
    -- symmetric subgraph of the Cayley graph
    (∀ x y, E x y → E y x) ∧
    (∀ x y, E x y → ∃ s ∈ S, y = x * s) ∧
    -- additive `L`-spanner: `d_E(x,y) ≤ d_G(x,y) + L`
    (∀ (x y : G) (r : Nat), cayleyReach S r x y → subgraphReach E (r + L) x y) ∧
    -- half mean root degree `≤ 1 + eps` asymptotically along `F`
    (∃ N : Nat, ∀ n : Nat, N ≤ n →
      (((F n).sum (fun x => edgeDeg S E x)) : Real) ≤ 2 * (1 + eps) * ((F n).card : Real))

/--
**Benjamini, arXiv:2611.32607v1, Section 10, Open Problem 1.** Does every infinite Cayley graph of
polynomial growth have additive spanner cost `C_add(G) = 1`? Equivalently (as `C_add(G) ≥ 1`
always): for every infinite Cayley graph `(G, S)` of polynomial growth and every `ε > 0`, is there
an additive `L`-spanner of asymptotic half mean root degree `≤ 1 + ε`?
-/
def Goal : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (S : Finset G),
    IsFiniteSymmGenSet S → HasPolyGrowth S →
      ∀ eps : Real, 0 < eps → ∃ L : Nat, HasInvariantAdditiveSpanner S L eps

end Boundless.Problems.Curated.CayleyAdditiveSpannerCostOne
