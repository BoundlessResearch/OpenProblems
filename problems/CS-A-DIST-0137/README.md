# Polylogarithmic Deterministic LOCAL (Delta+1)-Coloring under Bounded Neighborhood Independence

## Question

Let $G = (V, E)$ be an $n$-vertex simple graph with maximum degree $\Delta \ge 0$ and **neighborhood independence** at most $\theta \ge 1$ (meaning every vertex's open neighborhood $N_G(v)$ has independence number $\alpha(G[N_G(v)]) \le \theta$), equipped with injective $O(\log n)$-bit node identifiers $\mathrm{uid} : V \to \{0, \dots, n^{c_{\mathrm{id}}} + 1\}$ for a fixed constant $c_{\mathrm{id}} \ge 1$.

For any fixed constant $\theta \ge 1$ (graphs of bounded neighborhood independence, $\theta = O(1)$), does there exist a deterministic algorithm in the synchronous distributed $\mathrm{LOCAL}$ model that computes a proper $(\Delta + 1)$-vertex coloring in
$$\operatorname{poly}(\log \Delta) + O(\log^* n)$$
rounds?

## Known

In *Distributed $(\Delta+1)$-Coloring in Graphs of Bounded Neighborhood Independence* (`arXiv:2510.21549v3 [cs.DC]`, published October 2025, v3 September 2026; *OPODIS 2025*), **Marc Fuchs and Fabian Kuhn** studied deterministic $\mathrm{LOCAL}$ $(\Delta+1)$-coloring parametrized by $\theta$:

- **Quasipolynomial-in-$\log\Delta$ upper bound (Theorem 1.1):** They give a deterministic $\mathrm{LOCAL}$ algorithm computing a $(\Delta + 1)$-coloring in
  $$\min\Bigl\{ (\theta \log \Delta)^{O\!\left(\frac{\log\log\Delta}{\max\{1,\,\log\log\log\Delta - \log\log\theta\}}\right)},\; O\bigl(\theta^2 \Delta^{1/4} \log^7 \Delta\bigr) \Bigr\} + O(\log^* n)$$
  rounds. For constant $\theta = O(1)$ (and even $\theta = \operatorname{poly}(\log \Delta)$), this achieves $(\log \Delta)^{O(\log\log\Delta / \log\log\log\Delta)} + O(\log^* n)$ rounds, improving upon the earlier $2^{O(\sqrt{\log\Delta})} + O(\log^* n)$ bound of Kuhn (2020) and $2^{O(\sqrt{\log\theta \log\Delta})} + O(\log^* n)$ bounds, while also yielding $O(\sqrt{\Delta \log \Delta} + \log^* n)$ rounds on general graphs (since $\theta \le \Delta$).
- **Hypergraph defective-coloring lower bound (Theorem 1.2):** For $d$-regular $r$-uniform hypergraphs with $d, r \ge 3$, computing an $(r(d-1)-d)$-defective $2$-edge-coloring requires $\Omega(\log n)$ rounds in deterministic $\mathrm{LOCAL}$, demonstrating that the $2$-partition defective-coloring reduction yielding $O(\log^{12}\Delta + \log^* n)$ rounds for $(2\Delta - 1)$-edge-coloring ($r = 2$, Balliu et al.) breaks down already for $3$-uniform hypergraphs ($r = 3$, covering line graphs of bounded neighborhood independence $\theta = 3$).
- **Subsequent progress (`arXiv:2608.02386` and `arXiv:2610.16575`):** In *Greedy-Like Defective Coloring: Distributed Algorithms and Applications* (`arXiv:2608.02386`, August 2026; *OPODIS 2026*) and *Distributed $(\Delta+1)$-Coloring in $O(\sqrt{\Delta} + \log^* n)$ Rounds* (`arXiv:2610.16575`, October 2026), **Marc Fuchs and Fabian Kuhn** refined defective-coloring and general-graph $(\Delta+1)$-coloring bounds (removing the $\sqrt{\log \Delta}$ factor on general graphs to obtain $O(\sqrt{\Delta} + \log^* n)$), while the bounded-neighborhood-independence question of achieving $\operatorname{poly}(\log \Delta) + O(\log^* n)$ rounds for $\theta = O(1)$ remains open (Section 6, Open Question 1 of `arXiv:2510.21549v3`):
  > *"One natural open question is whether we can improve the complexity for graphs with $\theta=O(1)$ or $\theta=\operatorname{poly}\log\Delta$ from quasipolynomial in $\log\Delta$ to $\operatorname{poly}\log\Delta$. It is known that this is possible for the special case of $(2\Delta-1)$-edge coloring [3]. Our lower bound however shows that the approach of [3] already fails for edge coloring $3$-uniform hypergraphs with $3\Delta-2$ colors."*

Note on catalogue scope: `AR997` formalizes strictly Section 6 Open Question 1 of `arXiv:2510.21549v3` (bounded neighborhood independence $\theta = O(1)$ in $\operatorname{poly}(\log \Delta) + O(\log^* n)$ deterministic $\mathrm{LOCAL}$ rounds); Section 6 Open Question 2 (general graphs in $o(\sqrt{\Delta}) + O(\log^* n)$ rounds) is tracked separately under `CS-A-DIST-0046`.

## Lean statement

Formalized cleanly in [`AR997.lean`](../../Boundless/Problems/Curated/AR997.lean) as [`DriveCurated.Batch142.AR997.BoundedNeighborhoodIndependencePolylogColoring`](../../Boundless/Problems/Curated/AR997.lean) against Lean `v4.36.0` / Mathlib `v4.36.0` using `SimpleGraph (Fin n)` and `SimpleGraph.edist`. Defines `vertexDegree`, `HasBoundedDegree`, `HasBoundedNbhdIndep`, polynomial-range injective node identifiers `ValidIDs`, proper $k$-colorings `IsProperColoring`, the iterated logarithm `logStar` (proved terminating via `Nat.log_lt_self`), and genuine deterministic `LOCAL` algorithms `LocalColoringAlg` satisfying rooted labeled radius-`r` closed-ball isomorphism invariance (`IsRootedBallIso` on `{u : Fin n // G.edist v u ≤ (r : ℕ∞)}`). Includes proved sanity theorems checking `logStar` values (`logStar_zero`, `logStar_one`, `logStar_two`, `logStar_four`, `logStar_sixteen`), complete graphs (`top_hasBoundedNbhdIndep` at $\theta = 1$), path graphs (`pathGraph_hasBoundedNbhdIndep` at $\theta = 2$), `0`-round coloring when $\Delta = 0$ (`zeroRoundColoringAlg_proper`), and a concrete $1$-round local-minimum independent-set `LOCAL` algorithm (`localMinIDAlg` and `localMinIDAlg_zero_indep`).

## Sources

- [Distributed $(\Delta+1)$-Coloring in Graphs of Bounded Neighborhood Independence (Fuchs and Kuhn, OPODIS 2025 / arXiv v3 2026)](https://arxiv.org/abs/2510.21549)
- [Greedy-Like Defective Coloring: Distributed Algorithms and Applications (Fuchs and Kuhn, OPODIS 2026)](https://arxiv.org/abs/2608.02386)
- [Distributed $(\Delta+1)$-Coloring in $O(\sqrt{\Delta} + \log^* n)$ Rounds (Fuchs and Kuhn, 2026)](https://arxiv.org/abs/2610.16575)
