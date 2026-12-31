# Is the number of fixed points of a Boolean network bounded by a function of its positive-cycle packing number?

## Question

For a Boolean network $f:\{0,1\}^n\to\{0,1\}^n$ let $G(f)$ be its global signed interaction graph: there is a positive (negative) arc $j\to i$ if for some $x$, switching $x_j$ from $0$ to $1$ increases (decreases) $f_i(x)$. A cycle is positive if it has an even number of negative arcs; let $\nu^+(G(f))$ be the maximum number of pairwise vertex-disjoint positive cycles. Is there a function $s:\mathbb N\to\mathbb N$ such that every Boolean network $f$ (of any dimension $n$) has at most $2^{s(\nu^+(G(f)))}$ fixed points?

## Known

Posed by Richard (J. Theor. Biol. 463 (2019); arXiv:2201.08600, Question 2) as "a difficult open question". Aracena's theorem gives $|\mathrm{Fix}(f)|\le2^{\tau^+}$ with $\tau^+$ the minimum positive feedback vertex set, and the directed Erdős-Pósa theorem of Reed, Robertson, Seymour and Thomas gives a bound $2^{r(\nu)}$ in terms of the unsigned cycle packing number $\nu$; but positive cycles do not have the Erdős-Pósa property, so these do not answer the question. Aracena, Richard and Salinas (arXiv:1602.03109) treat only monotone networks. Related entries on Boolean networks: CS-F-CPLX-0289, CS-F-CPLX-0290. arXiv and web searches (2025-2026) found no answer.

## Sources

- [Positive and negative cycles in Boolean networks](https://arxiv.org/abs/2201.08600)
- [Number of fixed points and disjoint cycles in monotone Boolean networks](https://arxiv.org/abs/1602.03109)
