# Falconer's problem for dot products: does $\dim_H E>d/2$ force the dot product set $\Pi(E)$ to have positive measure?

## Question

Let $d\ge2$ and let $E\subset\mathbb R^d$ be compact with Hausdorff dimension $\dim_H E>d/2$. Let $\Pi(E)=\{x\cdot y:x,y\in E\}\subset\mathbb R$ be its dot product set, where $x\cdot y$ is the Euclidean inner product. Must $\Pi(E)$ have positive one-dimensional Lebesgue measure?

## Known

From the source abstract (arXiv:2611.14867):

> "OpenAI proved that a compact set $E\subset{\mathbb R}^d$ of Hausdorff dimension greater than $\frac{d}{2}$ determines a set of Euclidean distances of positive length."


Burstein, Iosevich and Yavicoli (Falconer's conjecture through descent and chaining, arXiv:2611.14867v1, Nov 2026), Section 1.8, write that whether $\dim_H E>d/2$ forces $\Pi(E)$ to have positive length remains open. The threshold $(d+1)/2$ is sufficient, following from general results of Iosevich, Taylor and Uriarte-Tuero; a thickened-lattice construction gives $|\Pi(E_{q,s})|\lesssim q^{2-d/s}$, so the threshold $d/2$ would be sharp. Iosevich and Senger built measures of finite $s$-energy, $0<s<(d+1)/2$, for which the uniform estimate $(\mu\times\mu)\{1\le x\cdot y\le1+\varepsilon\}\le C\varepsilon$ fails, so the $L^2$ method behind $(d+1)/2$ cannot go further; this does not settle the positive-measure question. Related results: Falconer-type estimates for dot products (arXiv:2006.09344), pinned dot product sets (Bright, Marshall and Senger, arXiv:2412.17985), and the case of subsets of paraboloids (Tseng, arXiv:2509.11710). For distances the corresponding question is now settled: the Euclidean Falconer distance conjecture (every compact $E\subset\mathbb R^d$, $d\ge2$, with $\dim_H E>d/2$ has a distance set of positive Lebesgue measure) was claimed resolved in all dimensions by an OpenAI preprint (The Falconer distance conjecture in all dimensions, dated September 23, 2026; result 073 of OpenAI's mathematics manuscript collection), and Burstein, Iosevich and Yavicoli give a complete proof following its architecture. That resolution does not cover dot products, which they list among the questions open at the lattice threshold. arXiv and web searches (December 2026) found no resolution of the dot product question.

## Sources

- [Falconer's conjecture through descent and chaining](https://arxiv.org/abs/2611.14867)
- [Falconer-type estimates for dot products](https://arxiv.org/abs/2006.09344)
- [Pinned Dot Product Set Estimates](https://arxiv.org/abs/2412.17985)
- [Falconer's problem for dot product on paraboloids](https://arxiv.org/abs/2509.11710)
