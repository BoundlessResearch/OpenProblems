# What is the exact extremal edge count of $n$-vertex ordered graphs avoiding a nonnested $k$-edge matching?

## Question

An ordered graph is a simple graph on the linearly ordered vertex set $\{0,1,\dots,n-1\}$. Two edges $\{a,b\}$ and $\{c,d\}$ with $a<b$ and $c<d$ are nested if one lies strictly inside the other ($a<c$ and $d<b$, or $c<a$ and $b<d$). A nonnested $k$-edge matching is a set of $k$ pairwise vertex-disjoint edges no two of which are nested. Let $\mathrm{ex}_<(n, M_k^{nn})$ be the maximum number of edges of an $n$-vertex ordered graph that contains no nonnested $k$-edge matching. Determine $\mathrm{ex}_<(n, M_k^{nn})$ exactly. Equivalently, since for $n\ge 3k$ the excess $\mathrm{ex}_<(n, M_k^{nn})-(k-1)n$ is known to be of order $\Theta(k^2)$, does the normalised excess $\bigl(\mathrm{ex}_<(n, M_k^{nn})-(k-1)n\bigr)/k^2$ converge to a definite constant as $k\to\infty$ (uniformly over $n\ge 3k$), and if so what is that constant?

## Known

Barát, Freschi and Tóth ("Matchings avoiding ordered patterns", arXiv:2512.15461, Dec 2025) studied ordered graphs avoiding ordered matchings and, for the nonnested pattern, placed $\mathrm{ex}_<(n, M_k^{nn})$ between $(k-1)n$ and $(k-1)n+\binom{k-1}{2}$, conjecturing the lower value $(k-1)n$ to be tight. Pedro M. M. de Castro ("Minimum blockers and extremal graphs for nonnested matchings", arXiv:2609.14484, v1 13 Sep 2026, v2 8 Oct 2026) refutes this: for every $k\ge 5$ and $n\ge 2k+1$ there are ordered graphs with more than $(k-1)n$ edges and no nonnested $k$-edge matching, built by coordinated edge deletions at the two ends of the vertex order, and for $n\ge 3k$ the excess over $(k-1)n$ is proportional to $k^2$, matching the order of the known upper bound on that excess. The paper also classifies the $2^k+k-2$ minimum edge-deletion sets that destroy every nonnested perfect matching of the complete ordered graph on $2k$ vertices. Its abstract states that "The exact extremal value remains open in general", so the exact coefficient of the $k^2$ excess term is undetermined. The nearest site entry, CS-E-DB-0047, is unrelated. arXiv searches (title "nonnested" with "matching", all-fields "nonnested matching", paced, December 2026) and a web search found no determination of the exact value.

## Sources

- [Minimum blockers and extremal graphs for nonnested matchings](https://arxiv.org/abs/2609.14484)
- [Matchings avoiding ordered patterns](https://arxiv.org/abs/2512.15461)
