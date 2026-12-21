# Is the diagonal-orthogonal parallel-line partition best possible for the expected $L_2$-discrepancy of stratified samples in $[0,1]^2$?

## Question

For an equi-volume partition $\Omega=(\Omega_1,\dots,\Omega_N)$ of $[0,1]^2$ a stratified sample draws one uniform point from each $\Omega_i$, and its expected squared $L_2$-discrepancy equals $\mathbb{E}\mathcal{L}_2^2(\mathcal{P}_\Omega)=\frac{1}{N^2}\sum_{i}\int_{[0,1]^2}q_i(x)\,(1-q_i(x))\,dx$ with $q_i(x)=N\,\mathrm{vol}(\Omega_i\cap[0,x))$. Pausinger proves (for even $N$) that the equi-volume partition by parallel lines orthogonal to the main diagonal achieves $\mathbb{E}\mathcal{L}_2^2=5/(72N)+O(N^{-3/2})$, a factor-$2$ improvement over the i.i.d. value $5/(36N)$. Is this best possible among all partitions generated from parallel lines, i.e. does every such family satisfy $\liminf_{N}N\,\mathbb{E}\mathcal{L}_2^2(\mathcal{P}_\Omega)\ge 5/72$?

## Known

Florian Pausinger ("On the expected $L_2$-discrepancy of stratified samples from parallel lines", arXiv:2310.13927v2, January 2024; accepted in *Uniform Distribution Theory* 2024) proves the factor-$2$ reduction for even $N$ (Theorem 1 and Corollary 2) and states the optimality claim both in the abstract ("We conjecture that this is best possible among all partitions generated from parallel lines") and as his open Problem 1. The expected-squared-discrepancy formula is his Proposition 1 (citing Kiderlen and Pausinger, arXiv:2106.01937, *J. Complexity* 70, 2022); the factor-$2$ optimality conjecture for $d=2$ appears as Conjecture 2 in Kiderlen and Pausinger (arXiv:2008.12026, *Monatsh. Math.* 195, 2021), while the general $d/(d-1)$ conjecture in dimension $d$ is N. Kirk, Conjecture 3.8 (PhD thesis, Queen's University Belfast, 2023). Clément, Kirk, and Pausinger (arXiv:2204.09340) study optimal partitions for a fixed number of strata. Note that a December 2025 preprint by Xu and Xian (arXiv:2512.23334) was withdrawn on 8 January 2026 and did not settle this conjecture. arXiv searches and a web search in December 2026 found no proof; the conjecture remains open.

## Sources

- [On the expected L2-discrepancy of stratified samples from parallel lines](https://arxiv.org/abs/2310.13927)
- [Kiderlen & Pausinger, Monatsh. Math. 195 (2021)](https://arxiv.org/abs/2008.12026)
- [Kiderlen & Pausinger, J. Complexity 70 (2022)](https://arxiv.org/abs/2106.01937)
