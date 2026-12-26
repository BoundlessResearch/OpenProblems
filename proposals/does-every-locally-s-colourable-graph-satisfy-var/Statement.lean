/-
Chromatic discrepancy lower bound `φ(G) ≥ χ(G) − s` for locally `s`-colourable graphs (Corsini,
Picasarri-Arrieta, Pierron, Pirot & Robinson, "Chromatic discrepancy of locally s-colourable
graphs", arXiv:2508.02985, Aug 2025). The chromatic discrepancy `φ(G)` measures how much a proper
colouring of `G` must "over-colour" some induced subgraph: `φ(G) = min_c max_S (#colours c uses on S
− χ(G[S]))`. A graph is locally `s`-colourable if every closed neighbourhood is properly
`s`-colourable (`s = 2` is exactly triangle-free). The authors prove `φ(G) ≥ χ(G) − 2` for
triangle-free graphs and conjecture verbatim: "every locally `s`-colourable graph `G` satisfies
`φ(G) ≥ χ(G) − s`", showing this "would be almost best possible". They prove it only for
`χ(G) ≤ 11s/6` (plus a weaker general bound `φ(G) ≥ χ(G) − s·ln χ(G)`); the general conjecture is
open.

`Goal`: for every `s ≥ 2`, every locally `s`-colourable graph `G` with `χ(G) = chi`, and every
proper colouring `col` of `G`, there is an induced subgraph `G[S]` with chromatic number `chiS` such
that `(#colours col uses on S) + s ≥ chiS + chi`, i.e. `#colours − chiS ≥ chi − s`. Universally over
colourings this says `φ(G) ≥ χ(G) − s`.

Modelling choices:
* `FinGraph n`: a finite simple undirected loopless graph on `Fin n`.
* `IsProperSubgraphColoring G S c col`: `col : Fin n → Fin c` is proper on the induced subgraph
  `G[S]`. `IsSubgraphChi G S chi`: `chi = χ(G[S])` (a proper `chi`-colouring exists, and none with
  fewer colours). The whole graph is `G[Finset.univ]`, so `χ(G) = χ(G[univ])`.
* `IsLocallySColorable G s`: every closed neighbourhood `N[v]` is properly `s`-colourable.
* `numColorsOn col S`: the number of distinct colours `col` uses on `S`.
`Goal` ranges over all graphs, all `s ≥ 2`, the chromatic number `chi`, and all proper colourings.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.ChromaticDiscrepancyLocallySColourable

/-- A finite simple undirected loopless graph on `Fin n` (`n ≥ 1`). -/
structure FinGraph (n : Nat) where
  n_pos : n ≥ 1
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- `col : Fin n → Fin c` is a proper colouring of the induced subgraph `G[S]`. -/
def IsProperSubgraphColoring {n : Nat} (G : FinGraph n) (S : Finset (Fin n))
    (c : Nat) (col : Fin n → Fin c) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = true → col u ≠ col v

/-- `chi = χ(G[S])`: `G[S]` has a proper `chi`-colouring but none with fewer colours. -/
def IsSubgraphChi {n : Nat} (G : FinGraph n) (S : Finset (Fin n)) (chi : Nat) : Prop :=
  (∃ col : Fin n → Fin chi, IsProperSubgraphColoring G S chi col) ∧
  (∀ c < chi, ¬ ∃ col : Fin n → Fin c, IsProperSubgraphColoring G S c col)

/-- `G` is **locally `s`-colourable**: every closed neighbourhood `N[v] = {v} ∪ {u : adj v u}` is
properly `s`-colourable. -/
def IsLocallySColorable {n : Nat} (G : FinGraph n) (s : Nat) : Prop :=
  ∀ v : Fin n,
    let closedNbhd : Finset (Fin n) :=
      Finset.univ.filter (fun u => u = v ∨ G.adj v u = true)
    ∃ col : Fin n → Fin s, IsProperSubgraphColoring G closedNbhd s col

/-- Number of distinct colours `col : Fin n → Fin c` uses on the subset `S`. -/
def numColorsOn {n c : Nat} (col : Fin n → Fin c) (S : Finset (Fin n)) : Nat :=
  ((List.finRange c).filter (fun clr =>
    (List.finRange n).any (fun v => decide (v ∈ S) && decide (col v = clr)))).length

/-- **Open problem (Corsini, Picasarri-Arrieta, Pierron, Pirot & Robinson, arXiv:2508.02985).**
Every locally `s`-colourable graph `G` (`s ≥ 2`) satisfies `φ(G) ≥ χ(G) − s`: every proper colouring
of `G` admits an induced subgraph whose spanned colour count exceeds its chromatic number by at
least `χ(G) − s`. -/
def Goal : Prop :=
  ∀ (n s chi : Nat) (G : FinGraph n),
    s ≥ 2 →
    IsLocallySColorable G s →
    IsSubgraphChi G Finset.univ chi →
    ∀ (c : Nat) (col : Fin n → Fin c),
      IsProperSubgraphColoring G Finset.univ c col →
      ∃ (S : Finset (Fin n)) (chiS : Nat),
        IsSubgraphChi G S chiS ∧
        numColorsOn col S + s ≥ chiS + chi

end Boundless.Problems.Curated.ChromaticDiscrepancyLocallySColourable
