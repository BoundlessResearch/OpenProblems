# Is the minimum Holmes–Thompson volume of a Funk ball attained by a simplex (at its barycenter) and a Hanner polytope?

## Question

For a convex body $K\subset\mathbb{R}^n$ ($n\ge2$) with nonempty interior, the Funk metric of $K$ is the (generally non-symmetric) Finsler metric on $\operatorname{int}K$ whose forward unit ball at a point $x$ is $K-x$. Let $V_{\mathrm{HT}}(B_K(x,R))$ denote the Holmes–Thompson (symplectic Finsler) volume of the forward Funk ball of radius $R>0$ centered at $x\in\operatorname{int}K$. Is it true that, for each fixed radius $R$, the quantity $\min_{x}V_{\mathrm{HT}}(B_K(x,R))$ is minimized over all convex bodies $K$ precisely when $K$ is a simplex and $x$ is its barycenter, and minimized over all centrally symmetric convex bodies precisely when $K$ is a Hanner polytope?

## Known

Faifman, Vernicos and Walsh (arXiv:2306.09268, "Volume growth of Funk geometry and the flags of polytopes"; Geom. Topol. 29 (2025) 3773–3811) state the conjecture verbatim: "We conjecture that for a fixed radius, this volume is minimized when the domain is a simplex and the ball is centered at the barycenter, or in the centrally-symmetric case, when the domain is a Hanner polytope." They prove that the conjecture holds for unconditional convex bodies, and show the statement interpolates between Mahler's volume-product conjecture (the small-radius limit $R\to 0$) and Kalai's flag ($3^d$) conjecture for centrally symmetric polytopes (the large-radius limit $R\to\infty$); they also determine the asymptotics of Funk ball volumes for polytopes.

Recent 2026 developments affect both limiting endpoints and a restricted 3D small-radius family:
- **Endpoints ($R\to 0$ and $R\to\infty$):** The symmetric Mahler conjecture (`MATH-AN-AN-0007`, the $R\to 0$ limit) is currently marked `claimed` in this catalogue following OpenAI's October 6, 2026 announcement claiming a Lean-formalized proof and its equality cases (`https://github.com/openai/math/tree/main`, September 2026; pending independent community verification). Martin Winter (October 7, 2026, `https://arxiv.org/abs/2610.09990v1`, "A relation between Mahler volume and flag number for convex polytopes") proves $\operatorname{vol}(P)\operatorname{vol}(P^\circ) \le \frac{2^d}{(d!)^2}\mathcal{F}(P)$, showing that Mahler's conjecture implies Kalai's flag conjecture (`MATH-GE-DG-0016`, the $R\to\infty$ limit).
- **Partial 3D small-radius result:** Tomás Correia (December 8, 2026, `https://doi.org/10.5281/zenodo.24988660`, "A sharp computer-assisted pairing-moment bound and small-radius Funk comparisons for symmetric 3-polytopes with at most eight vertices or facets"; human specialist review pending) proves a pairing-moment bound and small-radius Funk volume comparisons for origin-symmetric 3-polytopes with at most eight vertices or eight facets.

Despite these 2026 developments on the limiting endpoints and that restricted 3D small-radius family, the **general finite-radius $R > 0$ Funk ball volume comparison** remains open for both arbitrary convex bodies and centrally symmetric convex bodies. Related site entries: `MATH-AN-AN-0007` (Mahler's volume-product conjecture) and `MATH-GE-DG-0016` (Kalai's $3^d$ conjecture for centrally symmetric polytopes).

## Sources

- [Volume growth of Funk geometry and the flags of polytopes](https://arxiv.org/abs/2306.09268)
- [A relation between Mahler volume and flag number for convex polytopes (Winter, Oct 2026)](https://arxiv.org/abs/2610.09990v1)
- [A sharp computer-assisted pairing-moment bound and small-radius Funk comparisons for symmetric 3-polytopes with at most eight vertices or facets (Correia, Dec 2026)](https://doi.org/10.5281/zenodo.24988660)
