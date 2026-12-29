# Decidability of Hilbert's Tenth Problem for Cubic Integer Diophantine Equations

## Question

Is Hilbert's Tenth Problem decidable when restricted to polynomial equations $P(x_1, \dots, x_\nu) = 0$ of total degree $\delta \le 3$ with integer coefficients and integer unknowns $x_1, \dots, x_\nu \in \mathbb{Z}$ (with no bound on the number of variables $\nu$)?

## Known

- By the Davis–Putnam–Robinson–Matiyasevich (DPRM) theorem, arbitrary integer Diophantine equations are algorithmically undecidable, leaving open the boundary of decidability in bounded degree $\delta$ and bounded number of integer unknowns $\nu$.
- As summarized in Jonas Bayer and Marco David (*A Formal Proof of Complexity Bounds on Diophantine Equations*, `arXiv:2505.16963v2`, Section 8 *Outlook*): Hilbert's Tenth Problem over $\mathbb{Z}$ is decidable for $\delta \le 2$ (quadratic equations, Siegel 1972) or alternatively for $\nu = 1$ (univariate equations), *"but remains largely open for $\delta = 3$ and for the whole range $2 \le \nu \le 10$."*
- For universal bounds in $(\nu, \delta)$ over $\mathbb{Z}$, Bayer and David (and companion work `arXiv:2506.20909v3` by Bayer, David, Haßler, Matiyasevich, and Schleicher) establish and formally verify universal pairs at $\nu = 11$ unknowns (specifically $(11, 1.68105 \cdot 10^{63})$ and $(11, 9.50818 \cdot 10^{53})$). Subsequently, `arXiv:2506.20909v3` (October 2026, Sections 0.7 and 6.3) notes that Zhi-Wei Sun (`arXiv:2609.01594`) improved the minimum known universal number of integer unknowns without degree bound to $\nu = 10$, while leaving $\nu \in [2, 9]$ and the cubic degree case $\delta = 3$ open.

## Lean statement

Formalized in [SE960.lean](../../Boundless/Problems/Curated/SE960.lean) via:

- [`TM`](../../Boundless/Problems/Curated/SE960.lean#L91-L97), [`Decides`](../../Boundless/Problems/Curated/SE960.lean#L116-L119), and [`IsDecidable`](../../Boundless/Problems/Curated/SE960.lean#L122-L123) for standalone deterministic one-tape halting Turing machines over binary strings;
- [`encodeNatPF`](../../Boundless/Problems/Curated/SE960.lean#L132-L135), [`encodeIntPF`](../../Boundless/Problems/Curated/SE960.lean#L175-L177), [`encodeListPF`](../../Boundless/Problems/Curated/SE960.lean#L200-L202), [`encodeCubicPoly`](../../Boundless/Problems/Curated/SE960.lean#L272-L273), and [`encodeCubicPoly_injective`](../../Boundless/Problems/Curated/SE960.lean#L289-L294) giving a self-delimiting binary encoding of cubic polynomials;
- [`CubicDiophantinePoly`](../../Boundless/Problems/Curated/SE960.lean#L254-L256), [`evalVarOrOne`](../../Boundless/Problems/Curated/SE960.lean#L259-L260), [`evalCubic`](../../Boundless/Problems/Curated/SE960.lean#L263-L265), and [`HasIntRoot`](../../Boundless/Problems/Curated/SE960.lean#L268-L269) representing integer polynomials of total degree $\le 3$ and existence of integer roots;
- [`CubicH10Lang`](../../Boundless/Problems/Curated/SE960.lean#L297-L298) and [`CubicIntegerH10Decidable`](../../Boundless/Problems/Curated/SE960.lean#L302-L303) formalizing Turing decidability of cubic integer Diophantine equations.
- Sanity theorems verify [`polyXCubeMinus8_hasIntRoot`](../../Boundless/Problems/Curated/SE960.lean#L318-L326), [`polyXSqPlus1_noIntRoot`](../../Boundless/Problems/Curated/SE960.lean#L329-L340), and [`encodeCubicPoly_distinguishes_examples`](../../Boundless/Problems/Curated/SE960.lean#L343-L348).

## Sources

- Jonas Bayer and Marco David, *A Formal Proof of Complexity Bounds on Diophantine Equations*, [arXiv:2505.16963](https://arxiv.org/abs/2505.16963) (v2, September 2025, Section 8 Outlook).
- Jonas Bayer, Marco David, Malte Haßler, Yuri Matiyasevich, and Dierk Schleicher, [arXiv:2506.20909](https://arxiv.org/abs/2506.20909) (v3, October 2026, Sections 0.7 and 6.3, citing Zhi-Wei Sun, `arXiv:2609.01594`).
