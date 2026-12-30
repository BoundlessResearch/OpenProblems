# Are Spherical Inner-Product Basis Expectations Always Non-Negative on Planar Graphs?

## Question

Let $x_1, \dots, x_k$ be independent random unit vectors drawn uniformly from the sphere $S^{n-1} \subset \mathbb{R}^n$ ($n \ge 1$). For a loopless multigraph $G$ on $[k]$, let $p_G(x_1, \dots, x_k)$ denote the spherical almost-orthogonal inner-product basis polynomial constructed by Jones and Potechin (`arXiv:2107.00216v2`). By Lemma 3.14 of their paper, $\mathbb{E}[p_G \cdot p_H] = 0$ unless $\deg_G(v) = \deg_H(v) =: d(v)$ for every vertex $v \in [k]$; when the degrees match, Lemma 3.17 expresses the expectation explicitly as
$$\mathbb{E}[p_G \cdot p_H] = \left(\prod_{v \in [k]} n^{\overline{\overline{-d(v)}}}\right) \sum_{M \in \mathcal{PM}(G \cup H)} n^{\mathrm{cycles}(M)} \prod_{v \in [k]} \frac{(-2)^{\underline{\underline{g_M(v)}}}}{(n + 2 d(v) - 4)^{\underline{\underline{g_M(v)}}}},$$
where $\mathcal{PM}(G \cup H)$ is the set of perfect matching collections pairing incident half-edges of $G \cup H$ at each vertex, $g_M(v)$ is the number of $G$–$G$ matched pairs at $v$, and $x^{\underline{\underline{r}}} = \prod_{i=0}^{r-1}(x - 2i)$.

Whenever the underlying union graph $G \cup H$ is **planar**, must $\mathbb{E}[p_G \cdot p_H] \ge 0$ hold for every ambient dimension $n \ge 1$?

> "In the Gaussian and Boolean cases, we show that this expected value is always non-negative. In the spherical case, we show that this expected value can be negative but we conjecture that if the underlying graph of inner products is planar then this expected value will always be non-negative."
> — Chris Jones and Aaron Potechin, *Almost-Orthogonal Bases for Inner Product Polynomials* (`arXiv:2107.00216v2`, Abstract and Section 3.1).

The formalization in [TC1175.lean](../../Boundless/Problems/Curated/TC1175.lean) defines loopless multigraphs [`LooplessMultigraph`](../../Boundless/Problems/Curated/TC1175.lean#L40) and their union simple graph [`unionSimpleGraph`](../../Boundless/Problems/Curated/TC1175.lean#L51), exact planarity via Fáry straight-line drawings in $\mathbb{Q}^2$ [`IsPlanar`](../../Boundless/Problems/Curated/TC1175.lean#L81), perfect matching collections [`PerfMatchColl`](../../Boundless/Problems/Curated/TC1175.lean#L118), cycle count [`numCycles`](../../Boundless/Problems/Curated/TC1175.lean#L134), $G$–$G$ pair counts [`gPairs`](../../Boundless/Problems/Curated/TC1175.lean#L138), double falling factorials [`fall2`](../../Boundless/Problems/Curated/TC1175.lean#L143), the exact Lemma 3.17 rational sum [`sphInnerProdSum`](../../Boundless/Problems/Curated/TC1175.lean#L150), the open conjecture [`SphericalPlanarInnerProductNonNeg`](../../Boundless/Problems/Curated/TC1175.lean#L162), and sanity lemmas [`sanity_empty_union_planar`](../../Boundless/Problems/Curated/TC1175.lean#L171) and [`sanity_fall2_deg2`](../../Boundless/Problems/Curated/TC1175.lean#L184).

## Known

- Jones and Potechin (`arXiv:2107.00216v2`) proved that $\mathbb{E}[p_G \cdot p_H] \ge 0$ holds unconditionally for **all** multigraphs $G, H$ in both the Gaussian and Boolean hypercube inner-product settings.
- In the spherical setting, decomposing the nonplanar graph $K_5$ into two edge-disjoint 5-cycles $G, H$ yields $\mathbb{E}[p_G \cdot p_H] = \frac{-8(n-1)(n-2)(n-4)}{n^8(n+2)^4} < 0$ for all $n \ge 5$ (Section 3.1 and Appendix C), and other $K_5$-minor graphs likewise give negative expectations.
- The paper also formulates stronger asymptotic (Conjecture 3.21) and combinatorial simple-matching dominance (Conjecture 3.36) conjectures for planar $G \cup H$; all three remain open.

From the abstract of arXiv:2107.00216: "In the spherical case, we show that this expected value can be negative but we conjecture that if the underlying graph of inner products is planar then this expected value will always be non-negative."

## Sources

- Chris Jones and Aaron Potechin, *Almost-Orthogonal Bases for Inner Product Polynomials*, `arXiv:2107.00216v2` [math.CO], Nov 2021, https://arxiv.org/abs/2107.00216.
