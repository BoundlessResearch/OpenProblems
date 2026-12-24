import Mathlib.Logic.Equiv.Defs

/-!
# Open Problem CS-F-GRPH-0465: Is the Weisfeiler-Leman Dimension of Planar Graphs Equal to 2?

## Problem Statement
Kiefer, Ponomarenko, and Schweitzer (arXiv:1708.07354, LICS 2017) proved that the
3-dimensional Weisfeiler-Leman algorithm (`3-WL`) identifies every finite planar graph,
establishing that the Weisfeiler-Leman dimension of the class of planar graphs is either
`2` or `3`. No planar graph of WL dimension `3` is known.

Using Wagner's theorem (1937) for planarity (`¬ hasMinor G K₅ ∧ ¬ hasMinor G K₃,₃`) and
the folklore 2-dimensional Weisfeiler-Leman (`2-WL`) colour-refinement equivalence on
ordered vertex pairs, does `2-WL` distinguish every finite planar graph `G` from every
non-isomorphic finite graph `H`?

## References
- Sandra Kiefer, Ilia Ponomarenko, and Pascal Schweitzer,
  *The Weisfeiler-Leman Dimension of Planar Graphs is at most 3*,
  LICS 2017, arXiv:1708.07354 (2017).
- Li, Ponomarenko, and Zeman,
  *On the Weisfeiler-Leman dimension of some polyhedral graphs*,
  arXiv:2305.17302 (2023).
- Klaus Wagner,
  *Über eine Eigenschaft der ebenen Komplexe*,
  Mathematische Annalen 114 (1937), 570-590.
-/

namespace Boundless.Curated.CS_F_GRPH_0465

/-! ### Finite Simple Graphs, Graph Minors, Planarity (Wagner), and Isomorphism -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph : Type where
  n : Nat
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Reachability between `u` and `v` in `G` using only vertices in subset `S`. -/
inductive ReachableIn (G : FinGraph) (S : Fin G.n → Bool) : Fin G.n → Fin G.n → Prop where
  | refl {u : Fin G.n} : S u = true → ReachableIn G S u u
  | step {u v w : Fin G.n} :
      ReachableIn G S u v → G.adj v w = true → S w = true → ReachableIn G S u w

/-- Graph `H` is a minor of `G` iff there exist pairwise disjoint, non-empty, connected
branch sets `B : Fin H.n → (Fin G.n → Bool)` in `G` with an edge between `B a` and `B b`
whenever `H.adj a b = true`. -/
def hasMinor (G H : FinGraph) : Prop :=
  ∃ B : Fin H.n → (Fin G.n → Bool),
    (∀ a : Fin H.n, ∃ u : Fin G.n, B a u = true) ∧
    (∀ a b : Fin H.n, a ≠ b → ∀ u : Fin G.n, B a u = true → B b u = false) ∧
    (∀ a : Fin H.n, ∀ u v : Fin G.n,
      B a u = true → B a v = true → ReachableIn G (B a) u v) ∧
    (∀ a b : Fin H.n, H.adj a b = true →
      ∃ u v : Fin G.n, B a u = true ∧ B b v = true ∧ G.adj u v = true)

/-- The complete graph `K₅`. -/
def K5 : FinGraph where
  n := 5
  adj u v := u != v
  symm := by decide
  loopless := by decide

/-- The complete bipartite graph `K₃,₃` on `{0, 1, 2} ⊔ {3, 4, 5}`. -/
def K33 : FinGraph where
  n := 6
  adj u v := (u.val < 3 && 3 ≤ v.val) || (3 ≤ u.val && v.val < 3)
  symm := by decide
  loopless := by decide

/-- Planarity via Wagner's theorem: `G` is planar iff it has neither `K₅` nor `K₃,₃` as a
graph minor. -/
def isPlanar (G : FinGraph) : Prop :=
  ¬ hasMinor G K5 ∧ ¬ hasMinor G K33

/-- Graph isomorphism between `G` and `H`. -/
def areIsomorphic (G H : FinGraph) : Prop :=
  ∃ e : Fin G.n ≃ Fin H.n, ∀ u v : Fin G.n, G.adj u v = H.adj (e u) (e v)

/-! ### Folklore 2-Dimensional Weisfeiler-Leman (`2-WL`) Equivalence -/

/-- `wl2Same G H r (u₁, v₁) (u₂, v₂)` holds iff ordered vertex pairs `(u₁, v₁)` in `G` and
`(u₂, v₂)` in `H` receive the same colour after `r` refinement rounds of the folklore
2-dimensional Weisfeiler-Leman (`2-WL`) algorithm:
- Round `0`: same atomic type (equality and adjacency).
- Round `r + 1`: same round-`r` colour and equal multisets of colour pairs
  `{(col_r(u₁, w), col_r(w, v₁)) | w ∈ V(G)} = {(col_r(u₂, w'), col_r(w', v₂)) | w' ∈ V(H)}`,
  expressed via a bijection `π : Fin G.n ≃ Fin H.n`. -/
def wl2Same (G H : FinGraph) : Nat → Fin G.n × Fin G.n → Fin H.n × Fin H.n → Prop
  | 0, (u₁, v₁), (u₂, v₂) =>
      (u₁ = v₁ ↔ u₂ = v₂) ∧ G.adj u₁ v₁ = H.adj u₂ v₂
  | r + 1, (u₁, v₁), (u₂, v₂) =>
      wl2Same G H r (u₁, v₁) (u₂, v₂) ∧
      ∃ π : Fin G.n ≃ Fin H.n, ∀ w : Fin G.n,
        wl2Same G H r (u₁, w) (u₂, π w) ∧ wl2Same G H r (w, v₁) (π w, v₂)

/-- Graphs `G` and `H` are indistinguishable by `2-WL` iff at every round `r` the
multisets of round-`r` pair colours in `G` and `H` coincide. -/
def wl2Indistinguishable (G H : FinGraph) : Prop :=
  ∀ r : Nat, ∃ σ : (Fin G.n × Fin G.n) ≃ (Fin H.n × Fin H.n),
    ∀ p : Fin G.n × Fin G.n, wl2Same G H r p (σ p)

/-! ### Open Problem Statement -/

/-- **Weisfeiler-Leman Dimension of Planar Graphs Equals 2**:
Every finite planar simple graph `G` is identified by the folklore 2-dimensional
Weisfeiler-Leman algorithm: any finite simple graph `H` that is `2-WL`-indistinguishable
from `G` must be isomorphic to `G`. -/
def OpenProblem : Prop :=
  ∀ G H : FinGraph, isPlanar G → wl2Indistinguishable G H → areIsomorphic G H

end Boundless.Curated.CS_F_GRPH_0465
