# Does computing a minimum $s,t$-cut of an undirected graph need $\tilde\Omega(n^{3/2})$ cut queries?

## Question

An unknown simple undirected unweighted graph $G$ on vertex set $V$, $|V|=n$, is accessible only through cut queries: given $S\subseteq V$, the oracle returns the number of edges with exactly one endpoint in $S$. Given distinct $s,t\in V$, an algorithm must output the minimum $s,t$-cut value of $G$ with probability at least $2/3$. Conjecture (Kenneth-Mordoch and Krauthgamer): every such randomized algorithm needs $\tilde\Omega(n^{3/2})$ cut queries. A randomized algorithm using $n^{3/2}/(\log n)^{\omega(1)}$ queries (for example $O(n^{3/2-\varepsilon})$) would refute it.

## Known

Kenneth-Mordoch and Krauthgamer ("Faster All-Pairs Minimum Cut: Bypassing Exact Max-Flow", `arXiv:2511.10036v2`, April 2026; STOC 2026, `10.1145/3798129.3800836`) give a randomized all-pairs minimum cut algorithm for unweighted graphs using $\tilde O(n^{3/2})$ cut queries, improving on previous single-pair bounds of $\tilde O(n^{5/3})$ (Rubinstein, Schramm, and Weinberg, ITCS 2018; deterministically by Anand, Saranurak, and Wang, `arXiv:2410.18704`, SODA 2025) and $\tilde O(n^{8/5})$ (Jiang, Nanongkai, and Sawettamalya, `arXiv:2510.18274`, SODA 2026). They also show that recovering all edges of a maximum $s,t$-flow needs $\Omega(n^{3/2}/\log n)$ cut queries, while the only known lower bound for the cut value is $\Omega(n)$. In their Future Work section they write: *"We conjecture that this is not possible and that every algorithm for minimum s,t-cut in the cut-query model requires $\tilde\Omega(n^{3/2})$ queries."*

Their Theorem 1.4 bounds the query complexity of all-pairs minimum cut by $\operatorname{polylog}(n)$ times that of *symmetric* submodular function minimization (SFM). Observation (ours, not stated in the source): for fixed $s,t$, the function $X\mapsto|E(X\cup\{s\},V\setminus(X\cup\{s\}))|$ on $X\subseteq V\setminus\{s,t\}$ is submodular and each of its values costs one cut query, so an SFM algorithm with $Q$ value queries yields an $s,t$-cut algorithm with $Q+1$ cut queries; the conjecture would therefore imply a randomized (hence also deterministic) $\tilde\Omega(n^{3/2})$ value-query lower bound for general SFM, far beyond both the known $\Omega(n)$ randomized and $\Omega(n\log n)$ deterministic SFM lower bounds and the $n^{1+c}$ deterministic bound asked for in `CS-F-OPT-0021`. A December 2026 arXiv and web search found no algorithm for $s,t$-cut below $n^{3/2}$ and no improved lower bound. Related site entries: `CS-F-OPT-0021` (query complexity of SFM), `CS-F-ALG-0075` (directed reachability with cut queries).

## Sources

- [Faster All-Pairs Minimum Cut: Bypassing Exact Max-Flow (arXiv:2511.10036)](https://arxiv.org/abs/2511.10036)
- [Faster All-Pairs Minimum Cut: Bypassing Exact Max-Flow (STOC 2026)](https://doi.org/10.1145/3798129.3800836)
