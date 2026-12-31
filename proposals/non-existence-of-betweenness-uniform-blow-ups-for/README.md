# Non-Existence of Betweenness-Uniform Blow-Ups for Diameter-≥3 Graphs with a Cut-Vertex

## Question

For a finite connected simple graph $K = (V, E)$, the (unnormalized) *betweenness centrality* of a vertex $x \in V$ is
$$B(x) = \sum_{\{u, v\} \subseteq V \setminus \{x\}} \frac{\sigma_{u,v}(x)}{\sigma_{u,v}},$$
where $\sigma_{u,v}$ is the number of shortest $u$–$v$ paths in $K$ and $\sigma_{u,v}(x)$ is the number of those shortest paths having $x$ as an internal vertex. A graph $K$ is *betweenness-uniform* (a BUG) if $B(u) = B(v)$ for all $u, v \in V$.

Given a finite connected graph $G$ on $n$ vertices and nonempty finite graphs $H_1, \dots, H_n$, the *blow-up* $G[H_1, \dots, H_n]$ replaces each vertex $i$ of $G$ by a copy of $H_i$ and adds all edges between $V(H_i)$ and $V(H_j)$ whenever $\{i, j\} \in E(G)$.

Does **Conjecture 12** of David Hartman and Aneta Pokorná (`arXiv:2105.06777v1`, Section 3) hold: for every finite connected graph $G$ of order $n$ with diameter $\operatorname{diam}(G) \ge 3$ having a vertex cut of size one (a cut-vertex), do there exist **no** nonempty finite graphs $H_1, \dots, H_n$ such that $G[H_1, \dots, H_n]$ is betweenness-uniform?

## Known

From the source abstract (arXiv:2105.06777):

> "Betweenness centrality is a measure of the importance of a vertex x inside a network based on the fraction of shortest paths passing through x."


- Hartman and Pokorná (`arXiv:2105.06777v1`, May 2021) study the blow-up construction $G[H_1, \dots, H_n]$ (earlier conjectured to turn every graph into a betweenness-uniform graph). On the positive side, they construct betweenness-uniform blow-ups from $P_3$ and stars $S_k$.
- On the negative side, they refute the universality conjecture by proving (**Proposition 9 / Theorem 10**) that for every path $P_k$ with $k \ge 4$ and every tree $T$ of diameter at least $3$, no blow-up $T[H_1, \dots, H_n]$ is betweenness-uniform.
- Motivated by trees of diameter $\ge 3$ all having a cut-vertex, they pose the characterization problem (Problem 11) and specifically **Conjecture 12**: no graph $G$ of diameter $\ge 3$ with a cut-vertex can yield a betweenness-uniform blow-up $G[H_1, \dots, H_n]$.
- Note that related papers on betweenness-uniform graphs address **distinct** open problems and are not duplicates:
  - `arXiv:2109.10594` (Hartman, Pokorná, and Valtr, *On the Connectivity and the Diameter of Betweenness-Uniform Graphs*, 2021 / v2 2023) proves that every connected BUG is either a cycle or $3$-connected (which does not by itself forbid blow-ups of diameter-$\ge 3$ cut-vertex graphs from being $3$-connected) and studies diameter/connectivity bounds for BUGs.
  - `arXiv:2401.00347` (Ghanbari, Hartman, Jelínek, Pokorná, Šámal, and Valtr; site entry `a related open problem`) proves that every BUG with betweenness $\alpha \le 9/10$ has $\alpha = \ell/(\ell+1)$ and conjectures the same for all BUGs with $\alpha < 1$.

## Lean statement

Formalized in [TC1152.lean](../../Boundless/Problems/Curated/TC1152.lean) via:

- [`NonemptyFinGraph`](../../Boundless/Problems/Curated/TC1152.lean#L59-L62), [`BlowUpVertex`](../../Boundless/Problems/Curated/TC1152.lean#L68-L69), [`blowUpAdj`](../../Boundless/Problems/Curated/TC1152.lean#L73-L76), and [`blowUpGraph`](../../Boundless/Problems/Curated/TC1152.lean#L79-L94) defining general finite nonempty blow-ups $G[H_1, \dots, H_n]$ preserving internal edges of each $H_i$ and adding complete bipartite joins along edges of $G$;
- [`HasCutVertex`](../../Boundless/Problems/Curated/TC1152.lean#L99-L100) (`∃ c, ¬ (G.induce {v | v ≠ c}).Connected`) and [`HasDiamAtLeastThree`](../../Boundless/Problems/Curated/TC1152.lean#L103-L104) (`∃ u v, 3 ≤ G.dist u v`);
- [`numGeodesics`](../../Boundless/Problems/Curated/TC1152.lean#L111-L113), [`numGeodesicsThrough`](../../Boundless/Problems/Curated/TC1152.lean#L116-L119), [`betweenness`](../../Boundless/Problems/Curated/TC1152.lean#L124-L129), and [`IsBetweennessUniform`](../../Boundless/Problems/Curated/TC1152.lean#L132-L134) computing exact unnormalized shortest-path betweenness centrality over $\mathbb{Q}$;
- [`NoBetweennessUniformCutVertexDiam3BlowUp`](../../Boundless/Problems/Curated/TC1152.lean#L139-L144) formalizing Section 3 Conjecture 12 of `arXiv:2105.06777v1`.
- Sanity theorems prove [`blowUpGraph_adj_same`](../../Boundless/Problems/Curated/TC1152.lean#L151-L160), [`blowUpGraph_adj_ne`](../../Boundless/Problems/Curated/TC1152.lean#L163-L171), [`path3_hasCutVertex`](../../Boundless/Problems/Curated/TC1152.lean#L192-L198), [`path4_hasCutVertex`](../../Boundless/Problems/Curated/TC1152.lean#L213-L219), [`path4_preconnected`](../../Boundless/Problems/Curated/TC1152.lean#L241-L242), and [`path4_connected`](../../Boundless/Problems/Curated/TC1152.lean#L245-L246).

## Sources

- David Hartman and Aneta Pokorná, *Constructions of betweenness-uniform graphs from trees*, [arXiv:2105.06777](https://arxiv.org/abs/2105.06777) (v1, May 2021, Sections 2–3, Conjecture 12).
- David Hartman, Aneta Pokorná, and Pavel Valtr, *On the Connectivity and the Diameter of Betweenness-Uniform Graphs*, [arXiv:2109.10594](https://arxiv.org/abs/2109.10594) (v2, September 2023).
