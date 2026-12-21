# Is the diagonal-orthogonal parallel-line partition best possible for the expected $L_2$-discrepancy of stratified samples in $[0,1]^2$?

## Question

For an equi-volume partition $\Omega=(\Omega_1,\dots,\Omega_N)$ of $[0,1]^2$ a stratified sample draws one uniform point from each $\Omega_i$, and its expected squared $L_2$-discrepancy equals $\mathbb{E}\mathcal{L}_2^2(\mathcal{P}_\Omega)=\frac{1}{N^2}\sum_{i}\int_{[0,1]^2}q_i(x)\,(1-q_i(x))\,dx$ with $q_i(x)=N\,\mathrm{vol}(\Omega_i\cap[0,x))$. Pausinger proves that the equi-volume partition by parallel lines orthogonal to the main diagonal achieves $\mathbb{E}\mathcal{L}_2^2=5/(72N)+O(N^{-3/2})$, a factor-$2$ improvement over the i.i.d. value $5/(36N)$. Is this best possible among all partitions generated from parallel lines, i.e. does every such family satisfy $\liminf_{N}N\,\mathbb{E}\mathcal{L}_2^2(\mathcal{P}_\Omega)\ge 5/72$?

## Known

Florian Pausinger (arXiv:2310.13927, "On the expected L2-discrepancy of stratified samples from parallel lines", Uniform Distribution Theory 18 (2023), no. 2, 101-114) proves the factor-$2$ reduction (Theorem 1 and Corollary 2) and states the optimality claim both in the abstract ("We conjecture that this is best possible among all partitions generated from parallel lines") and as his open Problem 1. The expected-squared-discrepancy formula is his Proposition 1 (after Kiderlen and Pausinger, arXiv:2106.01937, whose Conjecture 2 predicts the ratio $d/(d-1)$ in dimension $d$). Clement, Kirk and Pausinger (arXiv:2204.09340) study optimal partitions for a fixed number of strata. A December 2025 preprint (arXiv:2512.23334) builds an angle-parameterized family of convex equi-volume partitions but studies mainly the star discrepancy and does not settle this conjecture. arXiv searches (ti:"stratified" with "parallel lines"; all:"L2-discrepancy" "parallel") and a web search in December 2026 found no proof; the conjecture is open.

## Sources

- [On the expected L2-discrepancy of stratified samples from parallel lines](https://arxiv.org/abs/2310.13927)
