# Near-Linear Time Girth Computation for Planar Line-Segment Intersection Graphs

## Question

Given $n$ closed line segments in the plane $\mathbb{R}^2$, let $G$ be their intersection graph (with vertices corresponding to segments and edges joining distinct intersecting segments). Can the girth of $G$—the length of a shortest simple cycle in $G$, or $\infty$ (encoded as $0$) when $G$ is acyclic—be computed in near-linear $\tilde{O}(n) = O(n \operatorname{polylog} n)$ time (deterministically or in expected/randomized time)?

## Known

- In *Finding Triangles and Other Small Subgraphs in Geometric Intersection Graphs* (SODA 2023, `arXiv:2211.05345`, Section 4), Timothy M. Chan gave an $\tilde{O}(n^{3/2})$-time algorithm for computing the girth of the intersection graph of $n$ line segments in the plane (alongside $O(n^{1.408})$ for monochromatic $C_3$ detection and $\tilde{O}(n)$ for $C_4$ detection), explicitly leaving open whether the running time can be improved to near-linear $\tilde{O}(n)$ in analogy with Chang and Lu's $O(n)$ planar-graph girth algorithm.
- Chan also noted (Section 2 of `arXiv:2211.05345`) that Hopcroft's $\Omega^*(n^{4/3})$ lower bound applies to *trichromatic* triangle detection rather than uncolored segment intersection graphs, so no super-linear lower bound above $n^{1+o(1)}$ is known for uncolored segment-intersection girth.
- In *Computing the Girth of a Segment Intersection Graph* (SoCG 2026, `arXiv:2603.21585v1`), Timothy M. Chan and Yuancheng Yu broke the $n^{3/2}$ barrier for the first time, obtaining an $O(n^{1.483})$ expected-time algorithm using subcubic bounded-difference min-plus matrix multiplication and a planar-graph separator variant (extending to constant-complexity connected algebraic curves and semialgebraic sets in 2D). In Section 4, they observe that their $O(n^{1.483})$ bound is unlikely to be optimal, leaving near-linear $\tilde{O}(n)$ time open.
- arXiv and web searches in December 2026 found no $\tilde{O}(n)$ algorithm or matching lower bound resolving Chan's SODA 2023 question.

In the primary source ([arXiv:2603.21585](https://arxiv.org/abs/2603.21585)), the authors state verbatim: "This is the first such algorithm with $O(n^{3/2-\varepsilon})$ running time for a positive constant $\varepsilon$, and makes progress towards an open question posed by Chan (SODA 2023)."

## Sources

- Timothy M. Chan and Yuancheng Yu (2026), *Computing the Girth of a Segment Intersection Graph*, SoCG 2026 ([arXiv:2603.21585v1](https://arxiv.org/abs/2603.21585)), Abstract, Section 1, and Section 4.
- Timothy M. Chan (2023), *Finding Triangles and Other Small Subgraphs in Geometric Intersection Graphs*, SODA 2023 ([arXiv:2211.05345](https://arxiv.org/abs/2211.05345)), Section 2 and Section 4.
