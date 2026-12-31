# Non-Existence of Minimally t-Tough Chordal Graphs for t > 1/2

## Question

For a finite simple undirected graph $G = (V, E)$, let $\omega(G - S)$ denote the number of connected components of the graph obtained by deleting a vertex subset $S \subseteq V$. A noncomplete graph $G$ is *$t$-tough* (for a real number $t > 0$) if $|S| \ge t \cdot \omega(G - S)$ for every vertex cut $S \subseteq V$ with $\omega(G - S) \ge 2$. The *toughness* $\tau(G)$ is the largest $t$ for which $G$ is $t$-tough (with $\tau(K_n) = \infty$, and noting that $\tau(G) \in \mathbb{Q}_{>0}$ for every connected noncomplete graph $G$). A graph $G$ is *minimally $t$-tough* if $\tau(G) = t$ and $\tau(G - e) < t$ for every edge $e \in E(G)$. A graph is *chordal* if it contains no induced cycle of length at least $4$.

Does **Conjecture 1.2** of Clément Dallard, Blas Fernández, Gyula Y. Katona, Martin Milanič, and Kitti Varga (`arXiv:2210.00383v4`, Section 1) hold: for every rational number $t > 1/2$, does there exist **no** minimally $t$-tough chordal graph?

## Known

From the source abstract (arXiv:2210.00383):

> "Katona and Varga showed that for any rational number $t \in (1/2,1]$, no chordal graph is minimally $t$-tough, while Katona and Khan characterized all minimally $t$-tough, chordal graphs with $t \le 1/2$."


- **Solved range $t \le 1$:** Katona and Khan (`arXiv:2209.00376v1`) characterized all minimally $t$-tough chordal graphs for $t \le 1/2$, and Katona and Varga (*European J. Combin.* / `arXiv:1802.00055v5`, Theorem 1.1) proved that no chordal graph is minimally $t$-tough for any rational $t \in (1/2, 1]$. Thus Conjecture 1.2 reduces equivalently to $t > 1$.
- **Chordal subclasses (`arXiv:2210.00383v4`, July 2025):** Dallard, Fernández, Katona, Milanič, and Varga prove Conjecture 1.2 for strongly chordal graphs, split graphs, and chordal graphs having a universal vertex (for all $t > 1/2$), and show that any noncomplete minimally $t$-tough graph with $t > 1$ must contain an induced cycle $C_4$, an induced $C_5$, or a $2K_2$ (as well as a hole or an induced $k$-sun for $k \ge 3$).
- **2026 confirmation of open status:** Gollin, Milanič, and Ogrin (`arXiv:2603.05100v1`, March 2026) investigate minimal toughness in subclasses of weakly chordal graphs and explicitly note that it remains an open question whether there exists a minimally tough noncomplete chordal graph with toughness exceeding $1$.

## Lean statement

Formalized in [FM578.lean](../../Boundless/Problems/Curated/FM578.lean) via:

- [`IsChordal`](../../Boundless/Problems/Curated/FM578.lean#L51-L53) forbidding any induced `SimpleGraph.cycleGraph k` with `k ≥ 4`;
- [`compCount`](../../Boundless/Problems/Curated/FM578.lean#L56-L57) (`ω(G - S)`), [`IsTTough`](../../Boundless/Problems/Curated/FM578.lean#L61-L62), [`HasToughness`](../../Boundless/Problems/Curated/FM578.lean#L66-L69) (`τ(G) = t` for noncomplete `G`), and [`IsMinimallyTTough`](../../Boundless/Problems/Curated/FM578.lean#L73-L74) (requiring edge-deletion to drop below `t` via `SimpleGraph.deleteEdges`);
- [`NoMinimallyToughChordalGraph`](../../Boundless/Problems/Curated/FM578.lean#L80-L82) formalizing Conjecture 1.2 for all rational `t > 1/2`.
- Sanity theorems prove [`completeGraph_isChordal`](../../Boundless/Problems/Curated/FM578.lean#L87-L108) and [`completeGraph_not_hasToughness`](../../Boundless/Problems/Curated/FM578.lean#L111-L128).

## Sources

- Clément Dallard, Blas Fernández, Gyula Y. Katona, Martin Milanič, and Kitti Varga, *On minimally tough chordal graphs*, [arXiv:2210.00383](https://arxiv.org/abs/2210.00383) (v4, July 2025, Abstract & Conjecture 1.2).
- J. Pascal Gollin, Martin Milanič, and Laura Ogrin, *Minimal toughness in subclasses of weakly chordal graphs*, [arXiv:2603.05100](https://arxiv.org/abs/2603.05100) (v1, March 2026).
- Gyula Y. Katona and Kitti Varga, *Minimal toughness in special graph classes*, [arXiv:1802.00055](https://arxiv.org/abs/1802.00055) (v5, November 2023).
- Gyula Y. Katona and Humara Khan, *Minimally tough chordal graphs with toughness at most $1/2$*, [arXiv:2209.00376](https://arxiv.org/abs/2209.00376) (v1, September 2022).
