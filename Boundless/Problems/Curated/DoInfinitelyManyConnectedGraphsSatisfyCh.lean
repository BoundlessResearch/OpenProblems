/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B142fm-FM480): the local
antimagic chromatic number of lexicographic product graphs.

Question (Gee-Choon Lau, Wai-Chee Shiu, K. Premalatha, Ruixue Zhang, M. Nalliah, "A note on local
antimagic chromatic number of lexicographic product graphs", arXiv:2208.14707, 31 Aug 2022),
Conjecture (i): there are infinitely many (connected) graphs `G` and `H` for which the local
antimagic chromatic number of the lexicographic product satisfies
`χ_la(G[H]) = χ_la(G)·χ_la(H) = χ(G)·χ(H)`.

What `Goal` states: Conjecture (i) only — for every size bound `N` there is a pair `(G, H)` with
`|V(G)| + |V(H)| ≥ N` meeting the double equality. The paper also states a Conjecture (ii)
(an exact characterisation involving the shortest odd cycle length of `G`); that part is NOT
formalised here.

Non-degeneracy (the fix over the originally supplied statement): `G` and `H` are required to be
CONNECTED and to have at least three vertices. Without connectivity the statement is vacuously
true, because edgeless `G, H` give `χ_la = 1`, `χ = 1` and an edgeless product `G[H]`, so all three
equalities hold trivially; and the one- and two-vertex connected graphs (`K_1`, `K_2`, which have no
proper local antimagic labelling) are the degenerate cases the conjecture excludes. Requiring
`G, H` connected with `≥ 3` vertices rules out exactly these witnesses, so `Goal` states the
conjecture non-vacuously.

Formalisation choices:
* `lexProdGraph G H` is the lexicographic (graph composition) product `G[H]` on `Fin n × Fin m`.
* `chromaticNum` is the proper chromatic number; `IsLocalAntimagicLabeling` is a bijective edge
  labelling by `1, …, |E|` whose induced vertex sums form a proper colouring; `localAntimagicChi`
  is the least number of distinct vertex sums over such labellings.
* `Goal` asserts arbitrarily large connected non-degenerate pairs meeting the double equality.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat

namespace Boundless.Problems.Curated.LocalAntimagicLexicographic

/-- Lexicographic product graph `G[H]` on `Fin n × Fin m`: `(u₁, v₁) ∼ (u₂, v₂)` iff
    `u₁ ∼_G u₂`, or (`u₁ = u₂` and `v₁ ∼_H v₂`). -/
def lexProdGraph {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm.symm := fun _ _ h => by
    rcases h with h1 | ⟨h2, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr ⟨h2.symm, h3.symm⟩
  loopless.irrefl := fun _ h => by
    rcases h with h1 | ⟨_, h3⟩
    · exact G.irrefl h1
    · exact H.irrefl h3

/-- Proper chromatic number `χ(G)` of a finite simple graph on `V`. -/
noncomputable def chromaticNum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ c : V → Fin k, ∀ u v, G.Adj u v → c u ≠ c v}

/-- Local antimagic edge labelling: a labelling of `E(G)` by `{1, …, |E(G)|}`, injective on edges,
    whose induced vertex-sum colouring `w(v) = ∑_{e ∋ v} f(e)` is a proper vertex colouring of `G`. -/
def IsLocalAntimagicLabeling {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeFinset, 1 ≤ f e ∧ f e ≤ G.edgeFinset.card) ∧
  (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, f e₁ = f e₂ → e₁ = e₂) ∧
  (∀ u v : V, G.Adj u v →
    (G.edgeFinset.filter (fun e => u ∈ e)).sum f ≠
    (G.edgeFinset.filter (fun e => v ∈ e)).sum f)

/-- Local antimagic chromatic number `χ_la(G)`: minimum number of distinct vertex sums over all
    local antimagic labellings of `G`. -/
noncomputable def localAntimagicChi {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → ℕ, IsLocalAntimagicLabeling G f ∧
    ((Finset.univ : Finset V).image (fun v => (G.edgeFinset.filter (fun e => v ∈ e)).sum f)).card = k}

/--
**Open Problem FM480**, Conjecture (i) (Lau, Shiu, Premalatha, Zhang, Nalliah, 2022,
arXiv:2208.14707): there exist infinitely many pairs of finite CONNECTED non-degenerate graphs
`(G, H)` (each with at least three vertices, so `≠ K_1, K_2`, and of arbitrarily large total order)
such that `χ_la(G[H]) = χ_la(G)·χ_la(H) = χ(G)·χ(H)`.
-/
def Goal : Prop :=
  ∀ N : ℕ, ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      N ≤ n + m ∧ 3 ≤ n ∧ 3 ≤ m ∧ G.Connected ∧ H.Connected ∧
      letI : DecidableRel (lexProdGraph G H).Adj := fun x y => by
        unfold lexProdGraph; infer_instance
      localAntimagicChi (lexProdGraph G H) = localAntimagicChi G * localAntimagicChi H ∧
      localAntimagicChi G * localAntimagicChi H = chromaticNum G * chromaticNum H

end Boundless.Problems.Curated.LocalAntimagicLexicographic
