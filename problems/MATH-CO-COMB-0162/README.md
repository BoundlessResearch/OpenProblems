# Exact Asymptotic Bipartite Independence Number for Graphs with Maximum Degree Three

## Question

Given an $n \times n$ balanced bipartite graph $G = (A \cup B, E)$, a *bi-hole* of size $k$ is a pair $(X, Y)$ with $X \subseteq A$, $Y \subseteq B$, $|X| = |Y| = k$, and no edges between $X$ and $Y$. Let $f(n, \Delta)$ be the largest integer $k$ such that every $n \times n$ bipartite graph $G = (A \cup B, E)$ satisfying $\deg(a) \le \Delta$ for all $a \in A$ contains a bi-hole of size $k$ (and let $f^*(n, \Delta)$ be the symmetric version requiring $\Delta(G) \le \Delta$).

What is the precise value of $f(n, 3)$ for $n$ sufficiently large?

## Known

- Axenovich, Sereni, Snyder, and Weber (`arXiv:2002.10930v1`; *SIAM J. Discrete Math.* 35(2):1136–1148, 2021) proved that $f(n, \Delta) = \Theta((\log \Delta / \Delta) n)$ for large fixed $\Delta$ and sufficiently large $n$, determined $f(n, 2) = \lceil n/2 \rceil - 1$ exactly for all $n \ge 1$ (Theorem 1.3), and proved that for sufficiently large $n$,
  $$0.3411 n < f(n, 3) \le f^*(n, 3) < 0.4591 n$$
  (with Table 1 listing the lower bound $0.34116 n$). In Section 6 (`Concluding remarks`, Problem 6.1), they explicitly ask: *"Determine the value of $f(n, 3)$ for $n$ sufficiently large."*
- Ehard, Mohr, and Rautenbach (`arXiv:2004.03245v2`, Theorem 4) tightened the lower bound to $f(n, 3) \ge (0.34917 - \epsilon)n$ for every $\epsilon \ge 0$ and sufficiently large $n$.
- Kogan (`arXiv:2008.03730v3`) proved a general degree-sum Caro–Wei bound $\beta(G) \ge \lfloor \frac{1}{2} \sum_{v \in V(G)} \frac{1}{d(v)+1} \rfloor$ for $n \times n$ bipartite graphs, leaving the gap $(0.34917 n, 0.4591 n)$ for $f(n, 3)$ unresolved.

## Sources

- Maria Axenovich, Jean-Sébastien Sereni, Richard Snyder, and Lea Weber (2020/2021), *Bipartite independence number in graphs with bounded maximum degree* ([arXiv:2002.10930v1](https://arxiv.org/abs/2002.10930); [doi:10.1137/20M1321760](https://doi.org/10.1137/20M1321760)), Abstract, Section 1 (Theorem 1.3), and Section 6 (Problem 6.1).
- Stefan Ehard, Elena Mohr, and Dieter Rautenbach (2020), *Biholes in balanced bipartite graphs* ([arXiv:2004.03245v2](https://arxiv.org/abs/2004.03245)), Theorem 4.
- Shimon Kogan (2020/2021), *A note on a Caro-Wei bound for the bipartite independence number in graphs* ([arXiv:2008.03730v3](https://arxiv.org/abs/2008.03730)).
