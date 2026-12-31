# Polynomial-in-k Upper Bound on the Largest Width of a k-Chain Configuration

## Question

Let $X$ be a $k$-chain configuration (`arXiv:2611.34013v1`, Section 5, Definition 5.3): a finite set of vertices each assigned potentials $\pi(v) = (\pi_1(v), \dots, \pi_k(v)) \in \mathbb{R}^k$ and partitioned into $k$ chains $X_1, \dots, X_k$ such that each $X_l$ is strictly increasing in the pair order $\preceq_l$ (comparing pair coordinates $\pi_{lj} = \pi_l - \pi_j$ for $j \ne l$, breaking ties by $\pi_1$) with no two vertices on $X_l$ tied. Under a vertex-sweep order $v_1, \dots, v_N$, a processed vertex $v \in Q$ is *held* if either a chain neighbour of $v$ is not in $Q$, or some other chain $X_l$ encloses $v$ with bounds $p^*, q^*$ and $Q$ fails to contain either $p^* = q^*$ or two consecutive vertices of $[p^*, q^*]$. Is the maximum width of any $k$-chain configuration (the minimum over all linear orders of $\max_r |\mathrm{held}(\{v_1, \dots, v_r\})|$) bounded by a polynomial in $k$?

## Known

From the source abstract (arXiv:2611.34013):

> "The $k$-Disjoint Shortest Paths problem asks for pairwise vertex-disjoint shortest paths connecting $k$ prescribed terminal pairs in a graph with positive edge weights."


- In *Directed $k$-Disjoint Shortest Paths in Polynomial Time* (`arXiv:2611.34013v1`, Section 5, Theorem 5.8), Yang Cao, Haoran Qi, and Hanzhi Wang prove that every $k$-chain configuration with $k \ge 2$ chains has width at most $g(k) = 4k + 1000(k+1)^5 2^k k^{(k+1)2^{k-1}}$.
- The doubly exponential factor comes from recursive cuts bounded in depth by a Ramsey/packing number (`Lemma 6.7`), even though each recursive level only holds polynomially many vertices (`11_open_problems.tex` L16). By `Lemma 6.6` and `Theorem 4.1`, a $\mathrm{poly}(k)$ upper bound on configuration width would also yield an $n^{k^{O(1)}}$ width-based sweep algorithm for Directed $k$-DSP.
- Follow-up papers by Amiri (`arXiv:2611.36595v1`) and Lochet–Ramanujan–Saurabh (`arXiv:2611.36548v1`) achieved $n^{O(k^2)}$-time algorithms for Directed $k$-DSP via guillotine cuts without bounding the width of Cao–Qi–Wang configurations, so Question 11.2 (`11_open_problems.tex` L13) remains open.

## Sources

- Yang Cao, Haoran Qi, and Hanzhi Wang (2026), *Directed $k$-Disjoint Shortest Paths in Polynomial Time* ([arXiv:2611.34013v1](https://arxiv.org/abs/2611.34013)), Section 5 (Definitions 5.1, 5.3, 5.5; Theorem 5.8) and Section 11 (Question 11.2).
