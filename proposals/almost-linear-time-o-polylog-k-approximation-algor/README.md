# Almost-Linear Time O(polylog k)-Approximation Algorithm for Small Set Expansion

## Question

Does there exist an almost-linear time ($m^{1 + o(1)}$ time) $O(\mathrm{polylog}\, k)$-approximation algorithm for Small Set Expansion ($\mathrm{SSE}$)?

Given an undirected graph $G = (V, E)$ with $n = |V|$ and $m = |E|$, a target sparsity $\phi > 0$, and a size bound $1 \le s \le n / 2$, let $k$ be the minimum cut size $|\delta_G(S)|$ among all nonempty subsets $S \subseteq V$ satisfying $|S| \le s$ and $|\delta_G(S)| \le \phi |S|$. An $(\alpha, \beta)$-bicriteria approximation (where $\alpha = O(\mathrm{polylog}\, k)$ and $\beta = O(1)$) runs in $m^{1 + o(1)}$ time and either outputs a proper nonempty vertex set $S' \subsetneq V$ satisfying $|S'| \le \beta s$ and $|\delta_G(S')| \le \alpha \phi |S'|$, or certifies that no such $(\phi, s)$-sparse small set exists.

## Known

From the source abstract (arXiv:2403.08983):

> "We study polynomial-time approximation algorithms for (edge/vertex) Sparsest Cut and Small Set Expansion in terms of $k$, the number of edges or vertices cut in the optimal solution."


- Anand, Lee, Li, and Saranurak (STOC 2024 / arXiv:2403.08983v1, Theorem 1.2) obtain a **polynomial-time** $(O(\log k), O(1))$-approximation for Small Set Expansion using sparse-cut sample sets and LP rounding.
- For standard (unbounded-size) Sparsest Cut ($s = n / 2$), Theorem 1.3 gives an **almost-linear time** ($m^{1 + o(1)}$) $O(\log^2 k)$-approximation via a local cut-matching game for small-set expanders combined with almost-linear-time max-flow.
- For Small Set Expansion in almost-linear time, however, the authors note that even in terms of $n$, the best known approximation ratio remains $O(\log^4 n)$ (via dynamic programming on tree cut-sparsifiers), and no almost-linear time $O(\mathrm{polylog}\, k)$-approximation (nor even $O(\mathrm{polylog}\, n)$ matching Theorem 1.2's $O(\log k)$ bound) is known.

## Sources

- **Primary source:** Aditya Anand, Euiwoong Lee, Jason Li, and Thatchaphol Saranurak, *Approximating Small Sparse Cuts*, STOC 2024 / arXiv:2403.08983v1, Sections 1.1 and 9 ([arXiv:2403.08983](https://arxiv.org/abs/2403.08983)).
