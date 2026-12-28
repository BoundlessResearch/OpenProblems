/-
Linear lower bound `f_oe(G) ≥ f_o(G)/2` for large induced subgraphs with prescribed degree parity
(Ai, Guo, Gutin, Hao & Yeo, "Large induced subgraphs with prescribed degree parity",
arXiv:2509.01428, Sep 2025). For a vertex labelling `ℓ : V → {even, odd}`, `h_ℓ(G)` is the maximum
order of an induced subgraph in which every vertex's degree has the parity prescribed by `ℓ`; write
`f_oe(G) = min_ℓ h_ℓ(G)` for the worst-case labelling and `f_o(G) = h_{all-odd}(G)` (the maximum
induced subgraph with all degrees odd, the Caro / Ferber–Krivelevich parameter). The authors prove
sharp bounds for minor-closed classes and verbatim: "Finally, we conjecture that `f_oe(G) ≥
f_o(G)/2` for all graphs `G`", confirming it for trees and complete multipartite graphs. The general
ratio is open: 2026 follow-ups (arXiv:2607.16424, 2608.02339, 2511.15489) only improve absolute
linear lower bounds on `f_oe`, not the `f_o/2` ratio.

`Goal`: for every finite simple graph `G` with `f_o(G) = fo` and `f_oe(G) = foe`, `2 * foe ≥ fo`
(the integer form of `foe ≥ fo/2`).

Modelling choices:
* `FinGraph n`: a finite simple undirected loopless graph on `Fin n` (`n ≥ 1`) with Boolean
  adjacency.
* `inducedDeg G S v`: the degree of `v` inside the induced subgraph `G[S]` (neighbours of `v` lying
  in `S`).
* `SatisfiesParityLabeling G ℓ S`: every `v ∈ S` has `inducedDeg` parity matching `ℓ v` (`true` =
  odd). `IsMaxParitySubgraphOrder G ℓ k`: `k` is the maximum order of such an `S`.
* `IsOddSubgraphParam G fo`: `fo = f_o(G)` is the maximum order with the all-`true` (all-odd)
  labelling. `IsWorstParityParam G foe`: `foe = f_oe(G)` is the minimum over labellings of
  `h_ℓ(G)` (every labelling admits an `S` of order `≥ foe`, and some labelling attains exactly
  `foe`).
`Goal` quantifies over all `n`, all graphs, and all witnessing `fo, foe`, asserting `2*foe ≥ fo`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.PrescribedDegreeParityHalfOddBound

/-- A finite simple undirected loopless graph on `Fin n` (`n ≥ 1`). -/
structure FinGraph (n : Nat) where
  n_pos : n ≥ 1
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Degree of `v` inside the induced subgraph `G[S]`. -/
def inducedDeg {n : Nat} (G : FinGraph n) (S : Finset (Fin n)) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => decide (u ∈ S) && G.adj v u)).length

/-- `G[S]` satisfies parity labelling `lab` (`false` = even degree, `true` = odd degree): every
`v ∈ S` has `inducedDeg G S v` odd iff `lab v = true`. -/
def SatisfiesParityLabeling {n : Nat} (G : FinGraph n) (lab : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, (inducedDeg G S v % 2 == 1) = lab v

/-- `k` is the maximum order `h_lab(G)` of an induced subgraph satisfying labelling `lab`. -/
def IsMaxParitySubgraphOrder {n : Nat} (G : FinGraph n) (lab : Fin n → Bool) (k : Nat) : Prop :=
  (∃ S : Finset (Fin n), S.card = k ∧ SatisfiesParityLabeling G lab S) ∧
  (∀ S : Finset (Fin n), SatisfiesParityLabeling G lab S → S.card ≤ k)

/-- `fo = f_o(G)`: the maximum order of an induced all-odd-degree subgraph (labelling `const true`). -/
def IsOddSubgraphParam {n : Nat} (G : FinGraph n) (fo : Nat) : Prop :=
  IsMaxParitySubgraphOrder G (fun _ => true) fo

/-- `foe = f_oe(G) = min_lab h_lab(G)`: every labelling admits a satisfying subgraph of order
`≥ foe`, and some labelling has maximum order exactly `foe`. -/
def IsWorstParityParam {n : Nat} (G : FinGraph n) (foe : Nat) : Prop :=
  (∀ lab : Fin n → Bool, ∃ S : Finset (Fin n), S.card ≥ foe ∧ SatisfiesParityLabeling G lab S) ∧
  (∃ lab : Fin n → Bool, IsMaxParitySubgraphOrder G lab foe)

/-- **Open problem (Ai, Guo, Gutin, Hao & Yeo, arXiv:2509.01428).** Every finite simple graph `G`
satisfies `f_oe(G) ≥ f_o(G)/2`, i.e. `2 * f_oe(G) ≥ f_o(G)`. -/
def Goal : Prop :=
  ∀ (n fo foe : Nat) (G : FinGraph n),
    IsOddSubgraphParam G fo →
    IsWorstParityParam G foe →
    2 * foe ≥ fo

end Boundless.Problems.Curated.PrescribedDegreeParityHalfOddBound
