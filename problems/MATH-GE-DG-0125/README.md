# Is the asymptotic constant for the expected longest convex chain of $n$ uniform random points in a triangle equal to $3$?

## Question

Take $n$ independent, uniformly distributed random points in a triangle $T$, and for two fixed vertices of $T$ let $L_n$ be the maximal number of the points lying on a convex chain joining those vertices. Ambrus and Bárány proved that $\mathbb{E}[L_n]$ is asymptotically $\alpha\,n^{1/3}$ for a constant $\alpha$ with $1.5\le\alpha\le3.5$. Is $\alpha=3$; equivalently, is $\lim_{n\to\infty}\mathbb{E}[L_n]/n^{1/3}=3$?

## Known

Bárány and Ambrus ('Longest convex chains', arXiv:0906.5452, 2009) established the $n^{1/3}$ order of $\mathbb{E}[L_n]$ and strong concentration of $L_n$ about its mean, with a limit shape for the longest chains. Ambrus's thesis 'Analytic and Probabilistic Problems in Discrete Geometry' (arXiv:1907.05379, 2019) restates this, writing: "We prove that the expectation of $L_n$ is asymptotically $\alpha\,n^{1/3}$, where $\alpha$ is a constant between 1.5 and 3.5 -- we conjecture that the correct value is 3." Bates and Sen ('Longest convex chains with i.i.d. points', arXiv:2608.09105, August 2026) generalise the leading-order $cn^{1/3}$ asymptotics to general continuous densities and express $c$ by a variational formula, but do not determine the exact value $\alpha=3$ in the uniform-triangle case. arXiv and web searches in December 2026 found no proof of the exact constant.

## Sources

- [Analytic and Probabilistic Problems in Discrete Geometry](https://arxiv.org/abs/1907.05379)
- [Longest convex chains with i.i.d. points](https://arxiv.org/abs/2608.09105)
