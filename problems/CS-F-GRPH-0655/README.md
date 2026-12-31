# Main Degree-(k+1) Lower Bound Conjecture for Minimal k-Extendable Bipartite Graphs

## Question

A connected graph $G$ with at least $2k+2$ vertices is *$k$-extendable* if it has a matching of size $k$ and every matching of size $k$ extends to a perfect matching of $G$. It is *minimal $k$-extendable* if deleting any edge of $G$ destroys $k$-extendability. Let $n = |V(G)|$, $m = |E(G)|$, and let $V_d(G)$ denote the set of vertices of degree $d$ in $G$.

Conjecture 8.9 (Main Conjecture) of Mallik, Diwan, and Kothari (`arXiv:2404.06445v3`, Section 8):
In every minimal $k$-extendable bipartite graph $G$ ($k \ge 1$), does the number of vertices of degree $k+1$ satisfy
$$|V_{k+1}(G)| \ge \frac{2}{2k-1}(m - n + 2k) \, ?$$
Equivalently, written without division, $2m + 4k \le (2k - 1)|V_{k+1}(G)| + 2n$.

## Known

From the source abstract (arXiv:2404.06445):

> "A connected graph, on four or more vertices, is matching covered (aka 1-extendable) if every edge is present in some perfect matching."


- **The $k = 1$ base case**: For $k = 1$, $1$-extendable connected graphs are precisely matching-covered graphs; the classical $1$-extendable bipartite bounds match Conjecture 8.9 at $k = 1$ ($|V_2| \ge 2(m - n + 2)$).
- **Weaker bounds proved by Mallik, Diwan, and Kothari**: In `arXiv:2404.06445v3` (*Journal of Combinatorics* 17(4), 2026, 559–606), the authors proved weaker lower bounds on $|V_{k+1}|$ and showed that assuming Conjecture 8.9 implies both Conjecture 8.10 (lower bound on $|V_{k+1}|$ in terms of $n$ alone) and Conjecture 8.11 (upper bound on $m = |E(G)|$).
- **November 2026 resolution of Conjecture 8.11**: Xiaoling He (`arXiv:2611.29504v1`, November 22, 2026) proved Conjecture 8.11 directly, showing that every minimal $k$-extendable bipartite graph on $n \ge 6k$ vertices has at most $\frac{(2k+1)(n-2k)}{2}$ edges, and exhibiting tight families $H_{k,n}$ for $2k+2 \le n \le 6k-2$. Separately, Gan and Huang (`arXiv:2611.22690v1`, November 17, 2026) studied minimum degrees of minimally $k$-extendable graphs for small $k$.
- **Status of Conjecture 8.9 through December 2026**: While Conjecture 8.11 is now settled, the stronger Main Conjecture (Conjecture 8.9) relating $|V_{k+1}|$ to $m - n + 2k$ for all $k \ge 2$ remains open.

## Sources

- Amit Kumar Mallik, Ajit A. Diwan, and Nishad Kothari, *Extremal minimal bipartite matching covered graphs*, [`arXiv:2404.06445v3`](https://arxiv.org/abs/2404.06445) (*Journal of Combinatorics* 17(4), 2026, 559–606; Section 1 and Section 8, Conjecture 8.9).
- Xiaoling He, *The maximum number of edges in minimal $k$-extendable bipartite graphs*, [`arXiv:2611.29504v1`](https://arxiv.org/abs/2611.29504) (November 2026).
- Zhiyong Gan and Yi Huang, *The minimum degree of minimally $k$-extendable graphs for some $k$*, [`arXiv:2611.22690v1`](https://arxiv.org/abs/2611.22690) (November 2026).
