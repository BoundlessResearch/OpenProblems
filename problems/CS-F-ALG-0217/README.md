# Constant-Factor Local Approximation for Bipartite Densest Subgraph with Quadratic Output

## Question

Let $G = (L \mathbin{\dot{\cup}} R, E)$ be a simple bipartite graph accessed via adjacency-list neighbor queries (fixed neighbor ordering and degree probes). For nonempty vertex subsets $S \subseteq L$ and $T \subseteq R$, the bipartite density is $d(S, T) = \frac{e(S, T)}{\sqrt{|S||T|}}$. A target pair $(S, T)$ with $|S|, |T| \le k$ is *cohesive* if $e(u, T) \ge e(S, T)/(2|S|)$ for every $u \in S$ and $e(S, w) \ge e(S, T)/(2|T|)$ for every $w \in T$. Starting from a seed vertex $v \in S$ and parameter $k$, a local algorithm may make a number of neighbor queries depending only on $k$ (independent of $|L|$, $|R|$, and the maximum degree $\Delta$).

**Open Problem (`arXiv:2610.24114v1`, Section 5):** Can a deterministic local algorithm making only $q(k)$ neighbor queries (independent of $|V|$ and $\Delta$) return vertex subsets $(X, Y)$ with output size $|X| + |Y| = O(k^2)$ that achieve a constant-factor approximation $d(X, Y) = \Omega(d(S, T))$ to the bipartite density of the cohesive target?

## Known

From the source abstract (arXiv:2610.24114):

> "Given a vertex $v$ in a large bipartite graph $G$, can one quickly find a small densely connected region near $v$?"


- Kapralov, Łącki, Lattanzi, and Weissenberg (`arXiv:2610.24114v1`, Oct 2026) gave a local algorithm (via alternating weak-$\ell_p$ power iteration and vertex peeling) that achieves a constant-factor approximation $O(1/\varepsilon)$ to $d(S, T)$ with output size $O(k^{2+\varepsilon})$ using $k^{O(1/\varepsilon)}$ neighbor queries, as well as output size $O(k^2)$ with an $O(\log k)$ approximation ratio using $O(k^4)$ queries, independent of graph size and $\Delta$.
- They also proved matching impossibility bounds showing that *sub-quadratic* output size $o(k^2)$ is impossible in their local query model, leaving open whether an $O(1)$-approximation is simultaneously achievable with quadratic $O(k^2)$ output size (and whether output sets can be guaranteed to overlap the target $(S, T)$).

## Sources

- Michael Kapralov, Jakub Łącki, Silvio Lattanzi, and Guy Weissenberg, "Constant-Factor Local Approximation for Bipartite Densest Subgraph", [arXiv:2610.24114v1](https://arxiv.org/abs/2610.24114), Oct 2026, Section 2 and Section 5.
