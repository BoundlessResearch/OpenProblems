# Can Every Bridgeless Cubic Graph Be Covered by Four Perfect Matchings After Expanding at Most |V(G)|/10 Vertices to Triangles?

## Question

For a finite loopless bridgeless cubic multigraph $G = (V, E)$, expanding a subset of vertices $U \subseteq V$ means replacing each $u \in U$ by a triangle $K_3$ and attaching the three edges of $G$ incident to $u$ to the three vertices of that triangle (yielding a bridgeless cubic multigraph $G_U$). Let $T(G)$ denote the minimum size $|U|$ such that the edge set $E(G_U)$ can be covered by four perfect matchings.

Must every finite loopless bridgeless cubic multigraph $G$ satisfy $T(G) \le |V(G)| / 10$ (equivalently $10\,|U| \le |V(G)|$)?

> "One may wonder what could be the best upper bound for $T(G)$. The following conjecture tries to answer this question. Conjecture 8. Let $G$ be a bridgeless cubic graph. Then $T(G) \le \frac{|V(G)|}{10}$. Note that the upper bound in Conjecture 8 is going to be tight: indeed, there exist infinitely many cubic graphs reaching such a bound (see for instance [17] for more details), the smallest of them is the Petersen graph (Figure 3), then $|V|=10$ and $T(G)=1$ since $P_{12}$ can be covered with four perfect matchings (Figure 5)."
> — Giuseppe Mazzuoccolo and Vahan Mkrtchyan, *Expanding vertices to triangles in cubic graphs* (`arXiv:2504.19201v1`, Section 3.2, Apr 2025).

The formalization in [TC1182.lean](../../Boundless/Problems/Curated/TC1182.lean) defines finite loopless cubic multigraphs [`CubicMultigraph`](../../Boundless/Problems/Curated/TC1182.lean#L32), bridgelessness [`IsBridgeless`](../../Boundless/Problems/Curated/TC1182.lean#L44), triangle expansion [`ExpIncident`](../../Boundless/Problems/Curated/TC1182.lean#L62), 4-perfect-matching edge covers [`HasFourPMCover`](../../Boundless/Problems/Curated/TC1182.lean#L86), Conjecture 8 [`TriangleExpansionFourPMConjecture`](../../Boundless/Problems/Curated/TC1182.lean#L97), and a verified check on the dipole $\Theta_2$ [`sanity_theta2_bridgeless_fourPM`](../../Boundless/Problems/Curated/TC1182.lean#L112).

## Known

From the source abstract (arXiv:2504.19201):

> "Contraction of triangles is a standard operation in the study of cubic graphs, as it reduces the order of the graph while typically preserving many of its properties."


- Mazzuoccolo and Mkrtchyan (`arXiv:2504.19201v1`) proved $T(G) = scc(G) - \frac{4}{3}|E(G)|$ modulo the shortest cycle cover parity relation, derived $T(G) \le \frac{2}{5}|V(G)|$ conditionally on the $5$-Cycle Double Cover (5-CDC) Conjecture, and proved that Conjecture 8 implies the $\frac{7}{5}|E|$ shortest cycle cover conjecture (Conjecture 4) for cubic graphs.
- Although the authors showed Conjecture 8 would follow from Jaeger's Petersen Coloring Conjecture (via Conjecture 10), Jaeger's Petersen Coloring Conjecture was subsequently **disproved** in August–September 2026 (`arXiv:2608.10012` Putman; `arXiv:2608.10028v4` Goedgebeur, Jooken, Máčajová, Mattiolo, Mazzuoccolo, and Ulyanov). However, all five known Petersen Coloring Conjecture counterexamples have perfect matching cover index $\le 4$ (so $T(G) = 0 \le |V(G)|/10$), leaving Conjecture 8 itself open.
- Tight extremal examples achieving $T(G) = |V(G)|/10$ include the Petersen graph ($|V| = 10, T(P_{10}) = 1$) and an infinite family of snarks constructed from it.

## Sources

- Giuseppe Mazzuoccolo and Vahan Mkrtchyan, *Expanding vertices to triangles in cubic graphs*, `arXiv:2504.19201v1` [math.CO], Apr 2025, https://arxiv.org/abs/2504.19201.
- Goedgebeur, Jooken, Máčajová, Mattiolo, Mazzuoccolo, and Ulyanov, `arXiv:2608.10028v4`, Sep 2026, https://arxiv.org/abs/2608.10028.
- Putman, `arXiv:2608.10012`, Aug 2026, https://arxiv.org/abs/2608.10012.
