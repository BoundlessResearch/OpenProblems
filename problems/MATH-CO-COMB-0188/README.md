# The Alghafri-Dossou-Olory 2-Connected Block Connected-Induced-Subgraph Lower Bound Conjecture

## Question

For a finite simple graph $B$ and a subset $S \subseteq V(B)$, let $N(B)_S$ denote the number of nonempty vertex subsets $U \subseteq V(B)$ containing $S$ such that the induced subgraph $B[U]$ is connected. For integers $\ell \ge 1$ and $m \ge 0$, define the balanced triangular-number minimum
$$\mu_\ell(m) = \min\left\{\sum_{i=1}^{\ell} T(g_i) : g_i \ge 0,\; \sum_{i=1}^{\ell} g_i = m\right\} = (\ell - r)\,T(q) + r\,T(q + 1),$$
where $T(g) = \binom{g+1}{2} = \frac{g(g+1)}{2}$, $q = \lfloor m / \ell \rfloor$, and $r = m \bmod \ell$.

Does every $2$-connected simple graph $B$ of order $k$ and every subset $S \subseteq V(B)$ of size $|S| = \ell \ge 1$ satisfy
$$N(B)_S \ge 1 + \mu_\ell(k - \ell)\,?$$

## Known

From the source abstract (arXiv:2612.00029):

> "For a graph $G$, let $N(G)$ be the number of nonempty vertex sets that induce a connected subgraph."


- In *Graphs with a given number of cut vertices and the fewest connected induced subgraphs* (`arXiv:2612.00029v1`, November 2026), Ahmed Alghafri and Audace A. V. Dossou-Olory resolve the extremal problem of minimizing the total number $N(G)$ of nonempty connected induced subgraphs among order-$n$ connected graphs with $c$ cut vertices for $c \in \{1, 2, 3, 4\}$ and $c \ge n - 4$, leaving $5 \le c \le n - 5$ open.
- **Conjecture 51** (`arXiv:2612.00029v1`, Section 8.3 and Section 8.4 Open Problem 3) captures the missing block-level inequality for blocks containing $\ge 3$ cut vertices: on a cycle $C_k$, spreading $\ell$ root vertices evenly around $C_k$ achieves $\min_{|S|=\ell} N(C_k)_S = 1 + \mu_\ell(k - \ell)$ (for $\ell = 1$ this equals $\binom{k}{2} + 1$, and for $\ell = 2$ it equals $\lfloor (k-1)^2/4 \rfloor + 1$).
- **Lemma 52** of `arXiv:2612.00029v1` establishes Conjecture 51 in three regimes: (a) when $\ell \ge k/2$ (giving $N(B)_S \ge k - \ell + 1$); (b) whenever $S$ lies on a common cycle of $B$ (covering all $\ell \le 2$ via Whitney's theorem, as well as $\ell = 3$ in $3$-connected graphs by Dirac's theorem); and (c) for all $k \le 9$ by exhaustive computation. Equality can also hold outside cycles when $\ell \ge 3$ (for example, $K_{2,m}$ with $S$ equal to its $m$ degree-$2$ vertices gives $N(K_{2,m})_S = 3 = 1 + \mu_m(2)$). The general case remains open for $k \ge 10$ and $3 \le \ell < k/2$.

## Sources

- Ahmed Alghafri and Audace A. V. Dossou-Olory (2026), *Graphs with a given number of cut vertices and the fewest connected induced subgraphs* ([arXiv:2612.00029v1](https://arxiv.org/abs/2612.00029)), Section 8.3 (Conjecture 51, Lemma 52) and Section 8.4 (Open Problem 3).
- Ahmed Alghafri and Audace A. V. Dossou-Olory (2026), *Extremal cacti for the number of connected sets* ([arXiv:2612.02504v1](https://arxiv.org/abs/2612.02504)).
