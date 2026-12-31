/-
Boundless Curated: Zaker's conjecture that b-monotone graphs are (Γ, b)-bounded.

Source: M. Zaker, "A note concerning the Grundy and b-chromatic number of graphs", arXiv:2003.14233
(Conjecture): there exists a function `f(x)` such that if `G` is any b-monotone graph then
`Γ(G) ≤ f(b(G))`, where `Γ` is the Grundy (First-Fit) number, `b` the b-chromatic number, and `G` is
b-monotone if `b(H) ≤ b(G)` for every induced subgraph `H` of `G`.

Known: the paper proves it for `K_{t,t}`-free graphs (via Kierstead–Penrice); Masih and Zaker
study `K_{2,t}`-free graphs, trees and cacti. Open in general. Without b-monotonicity no such `f`
exists (the paper's graphs `B_t` have `Γ = t + 1` and `b = 2`).

`Goal` states the conjecture for all finite graphs (every finite graph is isomorphic to one on
`Fin n`).

Formalisation choices:
* Colourings are maps `V → ℕ`. A Grundy (First-Fit) colouring is proper and every vertex of colour
  `c` has a neighbour of each colour `j < c`; its number of colours is the size of its range, and
  `Γ` is the largest such number. A b-colouring is proper and every colour class contains a vertex
  with a neighbour in every other colour class; `b` is the largest number of colours.
* Both maxima are `sSup` of a set of naturals bounded by the number of vertices (nonempty by the
  standard facts that greedy colourings exist and `b ≥ χ`); for the empty graph both are `0`.
* The definitions are meant for finite vertex types (the range of a colouring is then finite).
* Induced subgraphs are `G.induce S` for `S : Set (Fin n)`, including the empty set.
* `f` is quantified before the graphs.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

namespace Boundless.Problems.Curated.ZakerBMonotoneGrundyBounded

/-- A proper colouring in which every vertex of colour `c` has a neighbour of each colour `j < c`
(a First-Fit colouring). -/
def IsGrundyColouring {V : Type} (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, ∀ j < c v, ∃ w, G.Adj v w ∧ c w = j

/-- A proper colouring in which every colour class has a vertex with a neighbour in every other
colour class (a b-colouring). -/
def IsBColouring {V : Type} (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ i ∈ Set.range c, ∃ v, c v = i ∧ ∀ j ∈ Set.range c, j ≠ i → ∃ w, G.Adj v w ∧ c w = j

/-- The Grundy number `Γ(G)`: the largest number of colours of a Grundy colouring. -/
noncomputable def grundyNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ c : V → ℕ, IsGrundyColouring G c ∧ (Set.range c).ncard = k}

/-- The b-chromatic number `b(G)`: the largest number of colours of a b-colouring. -/
noncomputable def bChromaticNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ c : V → ℕ, IsBColouring G c ∧ (Set.range c).ncard = k}

/-- `G` is b-monotone: every induced subgraph has b-chromatic number at most that of `G`. -/
def IsBMonotone {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Set (Fin n), bChromaticNumber (G.induce S) ≤ bChromaticNumber G

/-- Zaker's conjecture: the b-monotone graphs are `(Γ, b)`-bounded. -/
def Goal : Prop :=
  ∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsBMonotone G → grundyNumber G ≤ f (bChromaticNumber G)

end Boundless.Problems.Curated.ZakerBMonotoneGrundyBounded
