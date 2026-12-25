/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B159fm-FM514): Thatte's
homomorphism-count bijection conjecture.

Source: B. D. Thatte, Subgraph posets and graph reconstruction (arXiv:math/0609574), abstract and
Section 1 (Conjecture 6.2): "Let f be a bijection from the set of all unlabelled graphs to itself
such that for all unlabelled graphs G and H, hom(G,H) = hom(f(G), f(H)). We conjecture that f is an
identity map." Thatte shows (Proposition 6.4) that the conjecture follows from the edge
reconstruction conjecture, and (Lemma 6.3) that such an `f` preserves the numbers of vertices and
edges and fixes every graph with at most three edges.

What `Goal` states: for every map `f` on finite simple graphs that is well defined on isomorphism
classes, induces a bijection of isomorphism classes, and preserves all homomorphism counts
`hom(G,H) = hom(f G, f H)`, the graph `f G` is isomorphic to `G` for every `G`. This is exactly the
conjecture, with unlabelled graphs represented by graphs on `Fin n`.

Formalisation choices: a finite graph is a pair `⟨n, G⟩` with `G : SimpleGraph (Fin n)` (`n = 0`
gives the null graph, which the source includes). Instead of a quotient type, `f` acts on
representatives, and the hypotheses `RespectsIso`, `SurjOnClasses` and `InjOnClasses` say that it
induces a bijection of isomorphism classes; homomorphism counts are invariant under isomorphism, so
asking `hom(G,H) = hom(f G, f H)` for all representatives is the same as asking it for all classes.
`hom(G,H)` is `Nat.card (G →g H)`, the number of graph homomorphisms (a finite type here).
-/
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.SetTheory.Cardinal.Finite

namespace Boundless.Problems.Curated.ThatteHomCountBijection

/-- A finite simple graph, given by its number of vertices and a graph on `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Two finite graphs are isomorphic. -/
def Iso (G H : FinGraph) : Prop := Nonempty (G.2 ≃g H.2)

/-- The number of graph homomorphisms from `G` to `H`. -/
noncomputable def homCount (G H : FinGraph) : ℕ := Nat.card (G.2 →g H.2)

/-- `f` maps isomorphic graphs to isomorphic graphs. -/
def RespectsIso (f : FinGraph → FinGraph) : Prop := ∀ G H, Iso G H → Iso (f G) (f H)

/-- Every isomorphism class is hit by `f`. -/
def SurjOnClasses (f : FinGraph → FinGraph) : Prop := ∀ H, ∃ G, Iso (f G) H

/-- `f` maps non-isomorphic graphs to non-isomorphic graphs. -/
def InjOnClasses (f : FinGraph → FinGraph) : Prop := ∀ G H, Iso (f G) (f H) → Iso G H

/-- Thatte's conjecture: a bijection of unlabelled finite graphs that preserves all homomorphism
counts is the identity. -/
def Goal : Prop :=
  ∀ f : FinGraph → FinGraph,
    RespectsIso f → SurjOnClasses f → InjOnClasses f →
    (∀ G H, homCount G H = homCount (f G) (f H)) →
    ∀ G, Iso (f G) G

end Boundless.Problems.Curated.ThatteHomCountBijection
