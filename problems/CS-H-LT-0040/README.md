# Is the geometric 2-WL test complete for point clouds in $\mathbb R^4$?

## Question

For a finite set $S\subset\mathbb R^d$, run the folklore 2-dimensional Weisfeiler-Leman test on ordered pairs: the initial colour of $(x_1,x_2)$ is $\|x_1-x_2\|$, and each round replaces the colour of $(x_1,x_2)$ by the old colour together with the multiset of pairs of old colours of $(y,x_2)$ and $(x_1,y)$ over $y\in S$. Is 2-WL complete in $\mathbb R^4$, i.e. are any two finite point clouds in $\mathbb R^4$ whose colour multisets agree at every round isometric (i.e., related by a distance-preserving bijection, including reflections)? The companion question in $\mathbb R^5$ is also open (not covered by the formal target, which states the $d=4$ case only; completeness in $\mathbb R^5$ implies completeness in $\mathbb R^4$, so a counterexample in $\mathbb R^4$ settles both).

## Known

Delle Rose, Kozachinskiy, Rojas, Petrache and Barceló (arXiv:2303.12853v4, 2025) prove that $(d-1)$-WL is complete in $\mathbb R^d$ after three rounds, so 2-WL is complete in $\mathbb R^3$, and that 2-WL is not complete in $\mathbb R^6$ (via point clouds built from the line graph of $K_{4,4}$ and the Shrikhande graph), "leaving as an open question its completeness in $\mathbb R^d$ for $d = 4, 5$". Completeness in $\mathbb R^5$ implies completeness in $\mathbb R^4$, so a counterexample in $\mathbb R^4$ settles both dimensions. Related entries: WL dimension of planar graphs (CS-F-GRPH-0465) and complete invariants of point clouds (CS-F-CG-0086, CS-F-CG-0095). arXiv and web searches (2025-2026) found no resolution; the newest related work (arXiv:2611.26384) gives a different complete architecture, not 2-WL in $\mathbb R^4$.

## Sources

- [Three iterations of (d-1)-WL test distinguish non isometric clouds of d-dimensional points](https://arxiv.org/abs/2303.12853)
