# Tightness of the O(ε^(-2) log^2 n) LOCAL Round Complexity for (1+ε)-Approximating Local Density

## Question

Let $G = (V, E)$ be an $n$-vertex undirected (unit-weight) graph, and let $\rho^*(v)$ denote the **Danisch--Chan--Sozio local density** of vertex $v \in V$ (defined via a diminishing-dense quotient decomposition, and proved by Christiansen, van der Hoog, and Rotenberg to equal the unique **local out-degree** $g^*(v)$ of $v$ across all locally fair fractional orientations $\vec{G}$ in which every directed edge $(u, v)$ satisfies $g(u) \le g(v)$). Given $\varepsilon > 0$ (e.g., $\varepsilon^{-1} = O(\mathrm{poly}\, n)$), consider the distributed problem in the $\mathrm{LOCAL}$ model where each vertex $v \in V$ must output a $(1+\varepsilon)$-approximation $\rho_v \in [(1+\varepsilon)^{-1}\rho^*(v), (1+\varepsilon)\rho^*(v)]$.

Can the $O(\varepsilon^{-2} \log^2 n)$ $\mathrm{LOCAL}$ round complexity achieved by Christiansen, van der Hoog, and Rotenberg (STACS 2025) be improved to $o(\varepsilon^{-2} \log^2 n)$ rounds, or is $\Theta(\varepsilon^{-2} \log^2 n)$ tight?

## Known

From the source abstract (arXiv:2411.12694):

> "The densest subgraph problem is a classic problem in combinatorial optimisation."


- **Local density--out-degree duality and $O(\varepsilon^{-2} \log^2 n)$ LOCAL algorithm (Christiansen, van der Hoog, and Rotenberg, STACS 2025, Theorems 9 and 14, Corollary 15; `arXiv:2411.12694v2`):** For any weighted graph $G$, $\rho^*(v) = g^*(v)$ holds identically for every $v \in V$. On unit-weight graphs, the local density $\rho^*_k(v)$ computed within the $k$-hop neighborhood $H_k(v)$ already satisfies $\rho^*_k(v) \in [(1+\varepsilon)^{-1}\rho^*(v), (1+\varepsilon)\rho^*(v)]$ for $k \in \Theta(\varepsilon^{-2}\log^2 n)$, yielding a deterministic $O(\varepsilon^{-2} \log^2 n)$-round $\mathrm{LOCAL}$ algorithm (for $\varepsilon^{-1} = O(\mathrm{poly}\, n)$).
- **Evidence for an $\Omega(\varepsilon^{-2}\log^2 n)$ barrier and CONGEST bound:** A dense subgraph at hop distance $\Theta(\varepsilon^{-2}\log^2 n)$ can influence $\rho^*(v)$, though it remains open whether such remote dense regions can alter $\rho^*(v)$ enough to enforce an $\Omega(\varepsilon^{-2}\log^2 n)$ lower bound on $(1+\varepsilon)$-approximation. Existing dynamic $\eta$-fair orientation algorithms (e.g., Chekuri et al. 2024; Sawlani and Wang 2020) also exhibit an analogous worst-case recourse barrier of $\Omega(\varepsilon^{-2}\log^2 n)$. In $\mathrm{CONGEST}$, Christiansen et al. give a deterministic algorithm running in $\mathrm{poly}(\log n, \varepsilon^{-1}) \cdot 2^{O(\sqrt{\log n})}$ rounds.
- **Relation to existing OpenProblems entries:** Distinct from `CS-C-PRIV-0074` (differential privacy sensitivity of local density $\rho^*(v)$, which cites STACS 2025 only as the non-private baseline).
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`tc1358_local_density_local_tight_open`) restricts to unweighted graphs, replaces Danisch--Chan--Sozio local density $\rho^*(v) = g^*(v)$ with $\max_{S \ni v} |E(S)|/|S|$ (which differs even on a degree-1 pendant attached to $K_{100}$, giving $\rho^*(v) = 1$ vs. $\approx 49$), and swaps the quantifier order in $o(\varepsilon^{-2}\log^2 n)$.

## Sources

- Aleksander Bjørn Christiansen, Ivor van der Hoog, and Eva Rotenberg, *Local Density and Its Distributed Approximation*, 42nd International Symposium on Theoretical Aspects of Computer Science (STACS 2025), LIPIcs Vol. 327, Article 25, pp. 25:1--25:20, DOI [`10.4230/LIPIcs.STACS.2025.25`](https://doi.org/10.4230/LIPIcs.STACS.2025.25), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/LIPIcs.STACS.2025.25/LIPIcs.STACS.2025.25.pdf), [`arXiv:2411.12694v2`](https://arxiv.org/abs/2411.12694).
- Maximilien Danisch, T.-H. Hubert Chan, and Mauro Sozio, *Large Scale Density-Friendly Graph Decomposition via Convex Programming*, *WWW 2017*, pp. 233--242.
