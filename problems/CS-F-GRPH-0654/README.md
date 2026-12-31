# Zero-Sum Cycles in Abelian-Group-Weighted Graphs of Minimum Degree k + 1

## Question

Let $\Gamma$ be a finite abelian group of order $k \ge 2$, and let $G$ be a finite simple undirected graph equipped with arbitrary vertex weights $w_v : V(G) \to \Gamma$ and edge weights $w_e : E(G) \to \Gamma$. The weight of a simple cycle $C$ in $G$ is the sum in $\Gamma$ of the weights of all vertices and edges belonging to $C$. If $G$ has minimum degree $\delta(G) \ge k + 1$, must $G$ necessarily contain a simple cycle of weight $0 \in \Gamma$?

## Known

From the source abstract (arXiv:2407.01198):

> "A weighted (directed) graph is a (directed) graph with integer weights assigned to its vertices and edges."


- Diwan (`arXiv:2407.01198v1`, July 2024, Abstract, Section 1, and Section 4, Question 2) proved that minimum degree $\delta(G) \ge 2k - 1$ always guarantees a zero-sum cycle over $\Gamma$ (in particular, a cycle of weight divisible by $k$ for $\Gamma = \mathbb{Z}_k$) and constructed weighted graphs with $\delta(G) = k$ admitting no zero-sum cycle, showing that the conjectured threshold $\delta(G) \ge k + 1$ would be best possible.
- Sivashankar (`arXiv:2608.14515v1`, August 2026, Section 1) confirms that closing the gap between $\delta(G) \ge k + 1$ and $2k - 1$ remains open.

## Sources

- Ajit A. Diwan, *Cycles of weight divisible by $k$*, [`arXiv:2407.01198v1`](https://arxiv.org/abs/2407.01198), July 2024 (Abstract, Section 1, and Section 4, Question 2).
- Varun Sivashankar, *Zero-Sum Cycles in Regular Digraphs*, [`arXiv:2608.14515v1`](https://arxiv.org/abs/2608.14515), August 2026 (Section 1).
