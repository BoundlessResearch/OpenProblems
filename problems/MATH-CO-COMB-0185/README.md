# The Matchings-Jack conjecture (Goulden-Jackson): are the Jack connection coefficients polynomials in $b$ with non-negative integer coefficients?

## Question

Let $J^{(\alpha)}_{\lambda}$ be the Jack symmetric functions in a parameter $\alpha$, let $p_{\rho}$ be the power-sum symmetric functions, let $\langle\,\cdot\,,\cdot\,\rangle_{\alpha}$ be the $\alpha$-deformed Hall inner product (so that $\langle J^{(\alpha)}_{\lambda},J^{(\alpha)}_{\lambda}\rangle_{\alpha}$ is the product of the $\alpha$-deformed hook lengths of $\lambda$), and let $\mathcal{C}_{\lambda}$ be the conjugacy class of cycle type $\lambda$ in the symmetric group $S_{n}$. Writing $b=\alpha-1$, define rational functions $c^{\lambda}_{\mu,\nu}(b)$ by the generating-function identity
$$\sum_{n\ge 1} t^{n}\sum_{\mu,\nu,\lambda\vdash n}\frac{c^{\lambda}_{\mu,\nu}(\alpha-1)}{\alpha^{\ell(\lambda)}}\,\frac{|\mathcal{C}_{\lambda}|}{n!}\,p_{\mu}(x)\,p_{\nu}(y)\,p_{\lambda}(z)=\sum_{\lambda}\frac{J^{(\alpha)}_{\lambda}(x)\,J^{(\alpha)}_{\lambda}(y)\,J^{(\alpha)}_{\lambda}(z)}{\langle J^{(\alpha)}_{\lambda},J^{(\alpha)}_{\lambda}\rangle_{\alpha}}\,t^{|\lambda|},$$
where $\ell(\lambda)$ is the number of parts of $\lambda$. At $b=0$ (that is $\alpha=1$) the $c^{\lambda}_{\mu,\nu}(0)$ are exactly the connection coefficients of the class algebra of $S_{n}$. Matchings-Jack conjecture (Goulden-Jackson, 1996): for all partitions $\mu,\nu,\lambda\vdash n$ the function $c^{\lambda}_{\mu,\nu}(b)$ is a polynomial in $b$ with non-negative integer coefficients, i.e. $c^{\lambda}_{\mu,\nu}(b)\in\mathbb{N}[b]$; moreover there is a statistic $\mathrm{stat}_{\lambda}$ on certain matchings $\delta$ of $2n$ points such that $c^{\lambda}_{\mu,\nu}(b)=\sum_{\delta}b^{\mathrm{stat}_{\lambda}(\delta)}$.

## Known

From the source abstract (arXiv:2209.10075):

> "In this survey we discuss some of the significant contributions of Ian Goulden and David Jackson in the areas of classical enumeration, symmetric functions, factorizations of permutations, and algebraic foundations of quantum field theory."


The conjecture was posed by Goulden and Jackson (Connection coefficients, matchings, maps and combinatorial conjectures for Jack symmetric functions, Trans. Amer. Math. Soc. 348 (1996)), where it is a companion of the still-open $b$-conjecture on the matching-maps-measure. It is established in several partial regimes but remains open in full. Burchardt (arXiv:1803.09330, 2018) showed the top-degree coefficient is a positive integer. Kanunnikov and Vassilieva proved it for one family via an explicit recurrence (arXiv:1409.4356). Dolega and Feray proved the coefficients are polynomials with rational coefficients, and Chapuy and Dolega settled the single-variable specialisation $z=(z,z,\dots)$. Ben Dali (Integrality in the Matching-Jack conjecture and the Farahat-Higman algebra, arXiv:2203.14879) proved full integrality, $c^{\lambda}_{\mu,\nu}(b)\in\mathbb{Z}[b]$, and noted that the non-negativity half seems out of reach of that method. Mozgovoy (Refined $b$-conjecture, Hurwitz theory and Hilbert schemes, arXiv:2612.06115, December 2026) formulates two-parameter positivity conjectures that refine the Matching-Jack and $b$-conjectures and proves their integrality, but not their non-negativity. The full conjecture (non-negative integer coefficients) was still open per arXiv and web searches in December 2026; the survey of Foley, Morales, Rattan and Yeats (arXiv:2209.10075) lists it as open.

## Sources

- [Connection coefficients, matchings, maps and combinatorial conjectures for Jack symmetric functions](https://www.ams.org/tran/1996-348-03/S0002-9947-96-01503-6/)
- [Combinatorial and Algebraic Enumeration: a survey of the work of Ian P. Goulden and David M. Jackson](https://arxiv.org/abs/2209.10075)
- [Integrality in the Matching-Jack conjecture and the Farahat-Higman algebra](https://arxiv.org/abs/2203.14879)
- [Refined b-conjecture, Hurwitz theory and Hilbert schemes](https://arxiv.org/abs/2612.06115)
