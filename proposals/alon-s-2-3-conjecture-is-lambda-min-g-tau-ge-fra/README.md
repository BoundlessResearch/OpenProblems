# Alon's $2/3$ conjecture: is $\lambda_{\min}(G,\tau)\ge\frac23\lambda_{\min}(G,\sigma)$ for interchange-process Laplacians on Specht modules whenever $[n]\ne\sigma\trianglerighteq\tau$?

## Question

For a weighted graph $G=([n],(w_{ij}))$ with $w_{ij}\ge0$ and a partition $\tau\vdash n$, let $\lambda_{\min}(G,\tau)$ be the smallest eigenvalue of $L(G,\tau)=\rho_\tau\big(\sum_{i<j}w_{ij}(\mathrm{id}-(i\,j))\big)$, where $\rho_\tau$ is the irreducible (Specht) representation of $S_n$ indexed by $\tau$. Is it true that for all $n\ge2$, all partitions $\sigma\ne[n]$ and $\tau$ of $n$ with $\sigma\trianglerighteq\tau$ in the dominance order, and all such $G$, $\lambda_{\min}(G,\tau)\ge\frac23\lambda_{\min}(G,\sigma)$?

## Known

Alon (arXiv:2610.22151, Conjecture 1.5) proved that a constant $C>0$ with $\lambda_{\min}(G,\tau)\ge C\lambda_{\min}(G,\sigma)$ for all $G$ exists if and only if $\sigma\trianglerighteq\tau$ (Theorem 1.3), that the optimal constant is at least $1/n^3$ (Theorem 1.4), and that $2/3$ cannot be improved (Theorem 4.5); the inequality holds for complete and quasi-complete graphs and for pairs related in the Aldous order of Alon–Kozma (arXiv:1003.1710), and simulations (all unweighted graphs with $n\le7$, random weighted graphs) found no counterexample. The case $\sigma=[n-1,1]$, with constant $1$, is the theorem of Caputo, Liggett and Richthammer. Alon proved that the conjecture implies Oliveira's conjecture $t_{\mathrm{mix}}(G)\le A\log n/\gamma$ for the interchange process (Theorem 1.8) and proved unconditionally $t_{\mathrm{mix}}(G)\le C(\log n)^2/\gamma$ and the $\log n/\gamma$ bound for exclusion processes. Related: MATH-AN-PR-0046 (Aldous' conjecture for hypergraphs), MATH-AN-PR-0026 (Tóth's conjecture). arXiv and web searches in December 2026 found no resolution.

From the abstract of arXiv:2610.22151: "We conjecture that the constant can always be taken to be 2/3."

## Sources

- [Spectral comparison on Specht modules and mixing of the interchange process (Alon)](https://arxiv.org/abs/2610.22151)
