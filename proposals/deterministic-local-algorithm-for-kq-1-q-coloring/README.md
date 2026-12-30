# Deterministic LOCAL Algorithm for (kq + 1 : q)-Coloring of High-Girth Bounded-Average-Degree Graphs

## Question

An $(a : b)$-fractional coloring of an undirected graph $G = (V, E)$ assigns to each vertex $v \in V$ a subset of $b$ colors from $\{1, \dots, a\}$ such that adjacent vertices receive disjoint color sets. A graph has **maximum average degree** $\mathrm{mad}(G) \le \alpha$ if every nonempty induced subgraph $G[S]$ satisfies $2|E(G[S])| / |S| \le \alpha$.

Conjecture of Bousquet, Esperet, and Pirot (`arXiv:2012.01752v2`, Section 1): Do there exist universal constants $c_1, c_2 > 0$ such that for all integers $k \ge 2$ and $q \ge 1$, every $n$-vertex simple graph of girth $\Omega(q)$ (at least $c_1 q$) and maximum average degree at most $k + 1/(c_2 q)$ admits a $(kq + 1 : q)$-coloring computable by an efficient deterministic algorithm in the $\mathsf{LOCAL}$ model (e.g., running in $O_{k,q}(\mathrm{polylog}\,n)$ rounds)?

## Known

- **Non-constructive existence**: As noted by Bousquet, Esperet, and Pirot (`arXiv:2012.01752v2`, Section 1), the existence of a $(kq+1:q)$-coloring for graphs of girth $\Omega(q)$ and maximum average degree $k + O(1/q)$ follows from flow-based arguments (Dvořák–Postle / Nešetřil–Šámal style constructions), which do not seem directly implementable efficiently in $\mathsf{LOCAL}$.
- **Bounded-output distributed fractional coloring**: Bousquet, Esperet, and Pirot (SIROCCO 2021 / `arXiv:2012.01752v2`) gave deterministic $\mathsf{LOCAL}$ algorithms producing $(a:b)$-colorings of bounded palette size in several regimes: total weight $\Delta + \varepsilon$ in $O(\log^* n)$ rounds for $K_{\Delta+1}$-free graphs of maximum degree $\Delta$, total weight $2 + \varepsilon$ in $O(\log^* n)$ rounds on fixed-dimensional grids, and total weight $2 + \varepsilon$ in $O(\log n)$ rounds on large-girth graphs from any proper minor-closed family (the $k = 2$ sparse regime with $O(q \log n + q^2)$ rounds).
- **Related distributed fractional coloring progress**: Balliu, Kuhn, and Olivetti (`arXiv:2112.04405v2`, December 2021) improved distributed fractional coloring complexity in bounded-degree graphs, and Davies, Dhawan, Methuku, Nguyen, and Seo (`arXiv:2611.04297v1`, November 2026) studied fractional colorings with local demands in $K_r$-free graphs; however, the general deterministic $\mathsf{LOCAL}$ conjecture for girth $\Omega(q)$ and $\mathrm{mad}(G) \le k + O(1/q)$ across all integers $k \ge 2$ remains open through December 2026.

In the primary source ([arXiv:2012.01752](https://arxiv.org/abs/2012.01752)), the authors state verbatim: "In this paper we study fractional coloring from the angle of distributed computing."

## Sources

- Nicolas Bousquet, Louis Esperet, and François Pirot, *Distributed algorithms for fractional coloring*, SIROCCO 2021 / [`arXiv:2012.01752v2`](https://arxiv.org/abs/2012.01752) (March 2021; Section 1).
- Alkida Balliu, Fabian Kuhn, and Dennis Olivetti, *Improved Distributed Fractional Coloring Algorithms*, [`arXiv:2112.04405v2`](https://arxiv.org/abs/2112.04405) (December 2021).
- Ewan Davies, Abhishek Dhawan, Abhishek Methuku, Huy Nguyen, and Jaehyeon Seo, *Fractional colorings of $K_r$-free graphs with local demands*, [`arXiv:2611.04297v1`](https://arxiv.org/abs/2611.04297) (November 2026).
