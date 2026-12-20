# Can 2-approximate all-pairs shortest paths in unweighted undirected graphs be computed deterministically in $n^{2+o(1)}$ time?

## Question

Given an unweighted undirected graph on $n$ vertices, compute for every pair $u,v$ an estimate $\hat d(u,v)$ with $d(u,v)\le\hat d(u,v)\le2\,d(u,v)$ (and $\hat d(u,v)=\infty$ when $u,v$ are disconnected). Is there a deterministic algorithm running in $n^{2+o(1)}$ time on a word RAM with $O(\log n)$-bit words?

## Known

Jin, Kirkpatrick, Stawarz and Vassilevska Williams (Improved Additive Approximation Algorithms for APSP, arXiv:2511.04775, Section 1.2) write that the fastest 2-multiplicative APSP algorithm runs in $O(n^{2.0319})$ time (Dory, Forster, Kirkpatrick, Nazari, Vassilevska Williams and de Vos, Fast 2-Approximate All-Pairs Shortest Paths, SODA 2024, arXiv:2307.09258; Saha and Ye, SODA 2024), improving Roditty's $\tilde O(n^{2.25})$, and that "The main open question in this line of research is to achieve O(n^{2+o(1)}) time for 2-multiplicative approximate APSP." Dor, Halperin and Zwick gave $\tilde O(n^2)$ time for pairs at distance $\Omega(\log n)$, and Gupta (Improved 2-Approximate Shortest Paths for close vertex pairs, FOCS 2025, arXiv:2507.19859) for distance $\Omega(\log\log n)$. Nearly resolved: Gupta and Shandilya (Õptimal Algorithm for 2-Approximate All Pair Shortest Paths -- almost, arXiv:2607.18714, July 2026) give a randomized $\tilde O(n^2)$ algorithm that, with high probability, 2-approximates all pairs at distance at least a constant $c$; pairs at shorter distance, and a deterministic algorithm, remain open. Exact APSP is a separate entry (CS-F-CPLX-0018). arXiv searches (titles with "2-approximate" and abstracts with "shortest paths"; abstracts with "2-approximate APSP") and a web search in December 2026 found no complete resolution.

## Sources

- [Improved Additive Approximation Algorithms for APSP](https://arxiv.org/abs/2511.04775)
- [Fast 2-Approximate All-Pairs Shortest Paths](https://arxiv.org/abs/2307.09258)
- [Improved 2-Approximate Shortest Paths for close vertex pairs](https://arxiv.org/abs/2507.19859)
- [$\tilde{O}$ptimal Algorithm for 2-Approximate All Pair Shortest Paths -- almost](https://arxiv.org/abs/2607.18714)
