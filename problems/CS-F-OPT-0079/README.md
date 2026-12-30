# Does the Permutation-Invariant Quadratic Bound Extend to General Positive-Definite Quadratics under Random-Permutation Coordinate Descent?

## Question

Consider minimizing a positive-definite quadratic function $f(\mathbf{x}) = \frac{1}{2} \mathbf{x}^\top \mathbf{A} \mathbf{x}$ on $\mathbb{R}^n$ where $\mathbf{A} \in \mathbb{S}_+^n$ is unit-diagonal ($A_{ii} = 1$ for all $i$) and has minimum eigenvalue $\lambda_{\min}(\mathbf{A}) = \sigma \in (0, 1]$. Under Random-Permutation Coordinate Descent (RPCD), each epoch $k = 1, \dots, K$ samples a uniformly random permutation $p \in S_n$ and updates coordinates $p(1), \dots, p(n)$ sequentially using exact coordinate minimizations.

For every such matrix $\mathbf{A}$ and every nonzero initial point $\mathbf{x}_0 \in \mathbb{R}^n$, must the asymptotic expected squared-norm convergence factor of RPCD satisfy
$$\limsup_{K \to \infty} \left(\frac{\mathbb{E}[\|\mathbf{x}_K\|_2^2]}{\|\mathbf{x}_0\|_2^2}\right)^{1/K} \le \max\!\left\{\left(1 - \frac{1}{n}\right)^n,\; \left(1 - \frac{\sigma}{n}\right)^{2n}\right\}?$$

> "Conjecture 4.1. For an initial point $\mathbf{x}_0 \in \mathbb{R}^n$, let $\mathbf{x}_K$ be the output of RPCD after $K$ epochs. If $\sigma \in (0, 1]$, $\mathbf{A} \in \mathbb{S}_+^n$ with $\lambda_{\min}(\mathbf{A}) = \sigma$, and $\mathbf{x}_0 \neq 0$, then $\lim_{K \to \infty} (\mathbb{E}[\|\mathbf{x}_K\|^2] / \|\mathbf{x}_0\|^2)^{1/K} \le \max\{(1 - \frac{1}{n})^n, (1 - \frac{\sigma}{n})^{2n}\}$. ... Algorithmic Search finds the $\arg\max$ of $\rho(\mathcal{M}_{\mathbf{A}}^{\text{RPCD}})$, which is an upper bound of the convergence rates. The results suggest that $\mathbf{A} \in \mathcal{A}_\sigma$ are the worst cases concerning this upper bound, as all of our trials of Algorithmic Search converged to a problem instance $\mathbf{A} \in \mathcal{A}_\sigma$ with various sign flips."
> — Donghwa Kim, Jaewook Lee, and Chulhee Yun, *Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent* (`arXiv:2505.23152v1`, Section 4.1, May 2025).

The formalization in [DB980.lean](../../Boundless/Problems/Curated/DB980.lean) defines single coordinate updates [`coordStep`](../../Boundless/Problems/Curated/DB980.lean#L33), full permutation epochs [`rpcdEpoch`](../../Boundless/Problems/Curated/DB980.lean#L39), expected $K$-epoch squared norm [`expectedSqNorm`](../../Boundless/Problems/Curated/DB980.lean#L57), minimum eigenvalue [`IsMinEigenvalue`](../../Boundless/Problems/Curated/DB980.lean#L63), Conjecture 4.1 [`RPCDQuadraticWorstCaseConjecture`](../../Boundless/Problems/Curated/DB980.lean#L72) (using exact $K$-epoch exponential upper-bound form equivalent to the $\limsup^{1/K}$ asymptotic rate), and the 1D convergence sanity theorem [`sanity_rpcdEpoch_one`](../../Boundless/Problems/Curated/DB980.lean#L85).

## Known

- Kim, Lee, and Yun (ICML 2025, `arXiv:2505.23152v1`) proved this upper bound (Theorem 3.3) for permutation-invariant Hessians $\mathbf{A} = \sigma \mathbf{I} + (1 - \sigma) \mathbf{1}\mathbf{1}^\top \in \mathcal{A}_\sigma$ (with sign flips), establishing a strict separation over Uniform Randomized Coordinate Descent (RCD) whose lower bound matches this threshold.
- For general positive-definite Hessians without permutation invariance, the expectation operator $\mathcal{M}_{\mathbf{A}}^{\text{RPCD}}$ is not closed on a low-dimensional subspace; the previously best known general upper bound (Sun et al., 2020) scales as $(1 - \sigma/n)^n$ rather than $(1 - \sigma/n)^{2n}$.
- Numerical optimization across dimensions $n \in \{3, 4, 5, 6\}$ and $\sigma \in \{0.1, \dots, 0.9\}$ consistently converged to matrices in $\mathcal{A}_\sigma$, leaving Conjecture 4.1 open for arbitrary unit-diagonal positive-definite $\mathbf{A}$.

From the abstract of arXiv:2505.23152: "Despite abundant empirical evidence that RPCD outperforms RCD in various tasks, the theoretical gap between the two algorithms' performance has remained elusive."

## Sources

- Donghwa Kim, Jaewook Lee, and Chulhee Yun, *Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent*, ICML 2025 / `arXiv:2505.23152v1` [math.OC], May 2025, https://arxiv.org/abs/2505.23152.
