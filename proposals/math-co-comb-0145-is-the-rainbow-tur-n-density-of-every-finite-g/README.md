# Is the rainbow Turán density of every finite graph an algebraic number?

## Question

For an integer $k \ge 1$, a graph system $\mathcal{G} = (G_1, \dots, G_k)$ on a common $n$-vertex set $V$ is a $k$-tuple of simple graphs on $V$. Given a finite graph $H$ with $|E(H)| \le k$, a copy of $H$ on $V$ is a rainbow subgraph of $\mathcal{G}$ if there is an injective map $\psi : E(H) \to [k]$ such that $e \in E(G_{\psi(e)})$ for every $e \in E(H)$. The $k$-rainbow Turán number $\mathrm{ex}^*_k(n, H)$ is the maximum of $\min_{i \in [k]} |E(G_i)|$ over all $n$-vertex graph systems $\mathcal{G} = (G_1, \dots, G_k)$ containing no rainbow subgraph isomorphic to $H$, and the $k$-rainbow Turán density of $H$ is $\pi^*_k(H) = \lim_{n\to\infty} \mathrm{ex}^*_k(n, H) / \binom{n}{2}$ (which exists for every $H$). Is $\pi^*_k(H)$ an algebraic number over $\mathbb{Q}$ for every finite graph $H$ and every $k \ge |E(H)|$?

## Known

Im, Kim, Lee and Seo (On rainbow Turán Densities of Trees, arXiv:2312.15956, December 2023; Random Structures & Algorithms 66(3), 2025) establish that the limit $\pi^*_k(H)$ exists for every finite graph $H$, prove that $\pi^*_k(T)$ is an algebraic number for every tree $T$ (by showing it is computed by finitely many polynomial optimization problems), and write: "While the classical Turán density $\pi(H)$ of a graph $H$ lies in the set $\{1 - 1/t : t \in \mathbb{N}\}$, the rainbow Turán density exhibits different behaviors as it can even be an irrational number. Nevertheless, we conjecture that the rainbow Turán density is always an algebraic number." In contrast to the proper edge-coloring rainbow Turán density of Keevash, Mubayi, Sudakov and Verstraëte (which coincides with the classical rational Turán density), the graph-system rainbow Turán density $\pi^*_k(H)$ can be irrational (for example, $(26 - 2\sqrt{7})/81$ for $K_3$ when $k=3$). The general conjecture remains open and is recorded in the survey of transversal structures in graph systems (arXiv:2412.01121, v2 April 2026). Searches of arXiv and the web in December 2026 found no proof or disproof for general graphs beyond trees.

## Sources

- [On rainbow Turán densities of trees](https://arxiv.org/abs/2312.15956)
- [Transversals and rainbow structures in graph systems (survey)](https://arxiv.org/abs/2412.01121)
