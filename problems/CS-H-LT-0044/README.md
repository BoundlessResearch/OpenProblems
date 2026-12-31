# Is the $\Omega(\sqrt n)$ distortion lower bound for sorting-based permutation-invariant embeddings tight?

## Question

For $A=(a_1,\dots,a_D)\in\mathbb R^{d\times D}$ let $\beta_A:\mathbb R^{n\times d}/S_n\to\mathbb R^{n\times D}$ send $X$ to the matrix whose $k$-th column is the non-decreasing sort of $Xa_k$, and measure distances on $\mathbb R^{n\times d}/S_n$ by $\min_{\sigma\in S_n}\|X-\sigma Y\|_F$. For fixed $d\ge2$, is there a constant $K$ such that for every $n$ some $D$ and $A$ make $\beta_A$ bi-Lipschitz with distortion $C_2/C_1\le K\sqrt n$?

## Known

Dym, Wellershoff, Tsoukanis, Levy and Balan (arXiv:2510.22186v3, Theorem 18) prove that every $\beta_A$ has distortion $\Omega(\sqrt n)$, and their Theorems 14-15 construct $A$ with distortion $O(n^2)$, independent of $d$; at the end of Section 3.3 they ask whether $\tilde O(\sqrt n)$ or even $O(\sqrt n)$ is achievable (equivalently, a comparison of sliced and ordinary $W_2$ distances on $n$-point measures). Balan restated the gap as open in 2026 talks. Related entries: bi-Lipschitz max filter banks (MATH-AN-AN-0060) and bi-Lipschitz invariants for subgroups of $E(n)$ (CS-H-LT-0027). arXiv searches in December 2026 found no resolution.

In the primary source ([arXiv:2510.22186](https://arxiv.org/abs/2510.22186)), the authors state verbatim: "However, two gaps remain: firstly, the optimal size $D$ required for injectivity is not yet known, and secondly, no estimates of the bi-Lipschitz constants of the mapping are known."

## Sources

- [Quantitative Bounds for Sorting-Based Permutation-Invariant Embeddings](https://arxiv.org/abs/2510.22186)
