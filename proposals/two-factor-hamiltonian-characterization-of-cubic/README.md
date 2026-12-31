# Two-Factor Hamiltonian Characterization of Cubic Bipartite Graphs via Star Products

## Question

A *$2$-factor* of a finite simple graph $G$ is a spanning $2$-regular subgraph of $G$ (a collection of vertex-disjoint cycles partitioning $V(G)$). A graph $G$ is *$2$-factor Hamiltonian* if every $2$-factor of $G$ is a single Hamiltonian cycle.

Given two cubic graphs $G_1$ and $G_2$, vertices $x \in V(G_1)$ with neighbors $x_1, x_2, x_3$ and $y \in V(G_2)$ with neighbors $y_1, y_2, y_3$, their *star product* $(G_1, x) * (G_2, y)$ is the cubic graph
$$(G_1 - x) \cup (G_2 - y) \cup \{x_1 y_1,\, x_2 y_2,\, x_3 y_3\}.$$
Note that $K_{3,3}$ and the $14$-vertex *Heawood graph* $H_0$ (the bipartite incidence graph of the Fano plane $\mathrm{PG}(2,2)$) are $2$-factor Hamiltonian cubic bipartite graphs.

Does **Conjecture 1.1** of Abreu, Goedgebeur, Jooken, Romaniello, and Van den Eede (`arXiv:2504.12095v2`, Section 1; originally Funk, Jackson, Labbate, and Sheehan, *J. Comb. Theory Ser. B* 87(1), 2003, Conjecture 3.2) hold: can every $2$-factor Hamiltonian cubic bipartite graph be constructed from copies of $K_{3,3}$ and the Heawood graph $H_0$ by repeated star products? (More generally, for $k$-regular $2$-factor Hamiltonian bipartite graphs, Funk et al. showed $k \ge 4$ is impossible and $k=2$ yields only cycles, leaving $k=3$ as the open conjecture.)

## Known

From the source abstract (arXiv:2504.12095):

> "A graph is pseudo 2-factor isomorphic if all of its 2-factors have the same parity of number of cycles."


- **Equivalence to cubic braces:** Deleting a non-trivial $3$-edge cut of a star product decomposes a graph into essentially $4$-edge-connected (equivalently cyclically $4$-edge-connected) constituents; by Star Product invariance (Funk et al. 2003), Conjecture 1.1 is equivalent to the statement that $H_0$ is the only cyclically $4$-edge-connected $2$-factor Hamiltonian cubic bipartite graph of girth at least $6$, and equivalently that $K_{3,3}$ and $H_0$ are the only $2$-factor Hamiltonian cubic braces (`arXiv:2504.12095v2`, Section 1; `arXiv:2408.08128v2`).
- **Pfaffian case solved:** Using the brace formulation, the Pfaffian case is known: the Heawood graph $H_0$ is the unique $2$-factor Hamiltonian Pfaffian cubic brace (`arXiv:2408.08128v2`), narrowing the open conjecture to non-Pfaffian cubic braces of order $\equiv 2 \pmod 4$ and girth $\ge 6$.
- **Contrast with pseudo $2$-factor isomorphic graphs:** Whereas Goedgebeur (2015, $30$-vertex graph $\mathcal{G}$) and Abreu, Goedgebeur, Jooken, Romaniello, and Van den Eede (`arXiv:2504.12095v2`, updated May 2026, showing the $54$-vertex Gray graph is pseudo $2$-factor isomorphic) refuted the weaker *pseudo $2$-factor isomorphic* conjecture, no counterexample exists for $2$-factor Hamiltonicity.
- **Computational verification (`arXiv:2504.12095v2`, May 2026):** Exhaustive computer searches confirm that Conjecture 1.1 holds for all cubic bipartite graphs on at most $42$ vertices (of any girth) and for all cubic bipartite graphs of girth at least $8$ on at most $52$ vertices, as well as among censuses of vertex-transitive ($\le 1280$ vertices), edge-transitive ($\le 10{,}000$ vertices), and Cayley ($\le 5{,}000$ vertices) cubic bipartite graphs.

## Lean statement

Formalized in [TC1153.lean](../../Boundless/Problems/Curated/TC1153.lean) via:

- [`IsCubic`](../../Boundless/Problems/Curated/TC1153.lean#L46-L47), [`IsTwoFactor`](../../Boundless/Problems/Curated/TC1153.lean#L50-L52), and [`IsTwoFactorHamiltonian`](../../Boundless/Problems/Curated/TC1153.lean#L55-L56) defining $2$-factor Hamiltonian cubic graphs using `SimpleGraph.IsHamiltonian`;
- [`IsStarProductOf`](../../Boundless/Problems/Curated/TC1153.lean#L62-L75) giving the exact bijective star product via an equivalence `Fin n ≃ {u : Fin n₁ // u ≠ x} ⊕ {v : Fin n₂ // v ≠ y}` and exact `iff` edge characterization (forbidding vertex collisions and extra cross-edges);
- [`K33Graph`](../../Boundless/Problems/Curated/TC1153.lean#L78-L81), [`HeawoodGraph`](../../Boundless/Problems/Curated/TC1153.lean#L94-L99), and the inductive closure [`InFunkClass`](../../Boundless/Problems/Curated/TC1153.lean#L108-L113);
- [`TwoFactorHamiltonianConjecture`](../../Boundless/Problems/Curated/TC1153.lean#L121-L124) formalizing Conjecture 1.1.
- Sanity theorems verify [`k33_isCubic`](../../Boundless/Problems/Curated/TC1153.lean#L129-L131), [`k33_isBipartite`](../../Boundless/Problems/Curated/TC1153.lean#L134-L138), [`heawood_isCubic`](../../Boundless/Problems/Curated/TC1153.lean#L141-L143), [`heawood_isBipartite`](../../Boundless/Problems/Curated/TC1153.lean#L146-L150), and [`isStarProductOf_card`](../../Boundless/Problems/Curated/TC1153.lean#L153-L166) (`n + 2 = n₁ + n₂`).

## Sources

- Marién Abreu, Jan Goedgebeur, Jorik Jooken, Federico Romaniello, and Tibo Van den Eede, *The Gray graph is pseudo 2-factor isomorphic*, [arXiv:2504.12095](https://arxiv.org/abs/2504.12095) (v2, May 2026, Abstract & Section 1, Conjecture 1.1; citing Funk, Jackson, Labbate, and Sheehan, *J. Comb. Theory Ser. B* 87(1), 2003, Conjecture 3.2).
- *A note on the 2-factor Hamiltonicity Conjecture*, [arXiv:2408.08128](https://arxiv.org/abs/2408.08128) (v2, August 2024).
- Federico Romaniello and Jean Paul Zerafa, *Betwixt and between 2-factor Hamiltonian and Perfect-Matching-Hamiltonian graphs*, [arXiv:2109.03060](https://arxiv.org/abs/2109.03060) (v2, March 2023).
