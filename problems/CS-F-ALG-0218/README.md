# Randomized Linear Cut-Query Complexity of Weighted Global Minimum Cut

## Question

Consider an unknown undirected graph $G = (V, E, w)$ on $n \ge 2$ vertices with nonnegative edge weights $w(e) \ge 0$, accessed solely through cut queries: given a subset $S \subseteq V$, the oracle returns the weight of edges crossing $(S, V \setminus S)$, namely $c_G(S) = \sum_{u \in S,\, v \notin S} w(u, v)$. The goal is to find a nontrivial global minimum cut $(S^*, V \setminus S^*)$ ($\emptyset \subsetneq S^* \subsetneq V$) minimizing $c_G(S^*)$.

**Open Problem (`arXiv:2607.01216v1`, Section 1):** Does there exist a randomized algorithm making $O(n)$ cut queries (removing the logarithmic factor from $\tilde{O}(n)$) that finds a global minimum cut of an arbitrary $n$-vertex weighted graph?

## Known

From the source (arXiv:2607.01216v1, Section 1.1):

> "We investigate the power of CUT queries to reveal the structure of unknown hypergraphs."


- Mukhopadhyay and Nanongkai (`MN20`) gave a randomized $\tilde{O}(n)$-cut-query algorithm for global minimum cut in weighted graphs.
- Apers, Efron, Gawrychowski, Lee, Mukhopadhyay, and Nanongkai (`AEGLMN22`) removed the $\log n$ factor for unweighted simple graphs, achieving $O(n)$ randomized cut queries via random contraction ideas, and Chakrabarty and Liao (`arXiv:2607.01216v1`, Section 1.1) note that removing this $\log n$ factor in the weighted setting remains open.
- Troy Lee (`arXiv:2611.03107`, Nov 2026) established an $O(n \log^2 n)$ cut-query certificate and a deterministic $\tilde{O}(n^{3/2})$ algorithm for weighted global min-cut, leaving randomized $O(n)$ cut-query complexity open.
- For $s,t$-minimum cut in unweighted graphs, query bounds have progressed to deterministic $\tilde{O}(n^{5/3})$ (`AnandSW25`) and randomized $\tilde{O}(n^{8/5})$ (`JiangNS26`).

## Sources

- Deeparnab Chakrabarty and Hang Liao, "Query Complexity of Hypergraph Connectivity and Learnability using CUT Oracles", [arXiv:2607.01216v1](https://arxiv.org/abs/2607.01216), Jul 2026.

