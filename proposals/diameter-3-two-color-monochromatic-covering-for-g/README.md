# Diameter-3 Two-Color Monochromatic Covering for Graphs with Independence Number Two

## Question

For a finite simple graph $G = (V, E)$, let $\alpha(G)$ denote its independence number. In a $2$-edge coloring $c : E(G) \to \{\text{red}, \text{blue}\}$, a $(p, q)$-**cover** of $G$ is a pair of vertex subsets $S_1, S_2 \subseteq V(G)$ with $S_1 \cup S_2 = V(G)$ together with colors $c_1, c_2 \in \{\text{red}, \text{blue}\}$ such that the monochromatic induced subgraph $G_{c_1}[S_1]$ has diameter at most $p$ and $G_{c_2}[S_2]$ has diameter at most $q$ (with single-vertex graphs having diameter $0$).

**Open Problem (`arXiv:2505.02564v1`, Abstract & Section 5):** Does every $2$-edge-colored nonempty simple graph $G$ with $\alpha(G) = 2$ (equivalently $\alpha(G) \le 2$) admit a $(3, 3)$-cover—that is, can $V(G)$ always be covered by the vertices of two monochromatic subgraphs each of diameter at most $3$?

## Known

- By a folklore result (`arXiv:2505.02564v1`, Proposition 1.2), every $2$-edge-colored complete graph ($\alpha(G) = 1$) has a spanning monochromatic subgraph of diameter at most $3$.
- In bounded-diameter variants of Ryser's conjecture (initiated by Milićević and investigated by DeBiasio et al.), DeBiasio, Kamel, McCourt, and Sheats showed that every $2$-edge-colored graph with $\alpha(G) = 2$ admits a $(6, 6)$-cover, improving Milićević's $(8, 8)$-cover bound.
- Gyárfás and Sárközy (`arXiv:2505.02564v1`, Theorem 2.1) improved this to prove that every $2$-edge-colored graph with $\alpha(G) = 2$ admits a $(4, 4)$-cover, and established $(3, 3)$-covers for graphs whose complement is bipartite as well as for odd antiholes and slightly generalized clique-pair graphs (Theorem 2.2).
- Diameter $2$ cannot be guaranteed even for $\alpha(G) = 2$: the $7$-vertex antihole (with edges partitioned into a red and a blue $7$-cycle) has no $(2, 2)$-cover since any diameter-$2$ subgraph has at most $3$ vertices (`arXiv:2505.02564v1`, Section 2.1 & Remark 2.4). Whether $(4, 4)$ can be strengthened to $(3, 4)$ or $(3, 3)$ in general remains open; subsequent bounded-diameter results by Pokrovskiy (`arXiv:2507.05842`, Jan 2026, covering $4$-colored $K_n$ with diameter $\le 80$) and DeBiasio, Gyárfás, and Sárközy (`arXiv:2608.25081v1`, Aug 2026, diameter-$3$ covering for $2$-colored complete bipartite graphs) leave the general $\alpha(G) = 2$ diameter-$3$ case unresolved.

In the primary source ([arXiv:2505.02564](https://arxiv.org/abs/2505.02564)), the authors state verbatim: "It remains open whether diameter $4$ can be strengthened to diameter $3$, we could do this only for certain graphs, including odd antiholes."

## Sources

- András Gyárfás and Gábor N. Sárközy, "Bounded diameter variations of Ryser's conjecture", *Journal of Combinatorics* / [arXiv:2505.02564v1](https://arxiv.org/abs/2505.02564), May 5, 2025, Abstract, Theorem 2.1, and Section 5.
- Louis DeBiasio, András Gyárfás, and Gábor N. Sárközy, "Bounded diameter covering of 2-colored complete bipartite graphs", [arXiv:2608.25081v1](https://arxiv.org/abs/2608.25081), Aug 25, 2026.
